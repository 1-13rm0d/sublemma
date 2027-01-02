import os
from pathlib import Path
import shlex
import subprocess
import tempfile
import unittest


SCRIPT = Path(__file__).resolve().with_name("bootstrap_gpu_vm.sh")
ZONES = "us-central1-a,us-central1-b,us-central1-c"


class ProvisionTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        mock = self.root / "gcloud"
        mock.write_text("""#!/bin/bash
printf '%q ' "$@" >> calls
echo >> calls
if [[ $6 != "--zone=$SUCCESS" ]]; then
    printf '%s\\n' "$ERROR" >&2
    exit 17
fi
echo created
""")
        mock.chmod(0o700)

    def invoke(self, *flags, status=0, **env):
        calls = self.root / "calls"
        calls.write_text("")
        defaults = dict(PATH=f"{self.root}:{os.environ['PATH']}", GCP_PROJECT="project",
                        VM_NAME="gpu", ERROR="ZONE_RESOURCE_POOL_EXHAUSTED")
        result = subprocess.run([SCRIPT, "--provision", *flags], cwd=self.root,
                                capture_output=True, text=True, env=defaults | env, timeout=5)
        self.assertEqual(result.returncode, status, result)
        self.calls = [["gcloud", *shlex.split(line)] for line in calls.read_text().splitlines()]
        return result

    def test_bootstrap_transformers_floor(self):
        result = subprocess.run([SCRIPT, "--bootstrap", "--dry-run"], cwd=self.root,
                                capture_output=True, text=True, check=True, timeout=5)
        self.assertIn("transformers>=4.51.3", shlex.split(result.stdout))

    def test_bootstrap_disables_unattended_upgrades_before_update(self):
        subprocess.run(["bash", "-n", SCRIPT], cwd=self.root, check=True, timeout=5)
        result = subprocess.run([SCRIPT, "--bootstrap", "--dry-run"], cwd=self.root,
                                capture_output=True, text=True, check=True, timeout=5)
        # Replay the actual shell quoting, including multiline arguments and Bash %q.
        # No external command is available, and sudo never invokes its arguments.
        capture = r'''set -e
sudo() {
    if [[ $# == 2 && $1 == apt-get && $2 == update ]]; then
        exit 0
    fi
    if [[ $1 != sh || $2 != -c ]]; then
        exit 90
    fi
    printf '%s\0' "$@"
}
'''
        replay = subprocess.run(["/bin/bash", "--noprofile", "--norc", "-e"],
                                input=capture + result.stdout + "\nexit 91\n",
                                cwd=self.root, env={"PATH": "/nonexistent"},
                                capture_output=True, text=True, check=True, timeout=5)
        args = replay.stdout.split("\0")
        self.assertEqual(args[-1], "")
        args.pop()
        self.assertEqual(len(args), 6)
        self.assertEqual(args[:2], ["sh", "-c"])
        self.assertEqual(args[3:], ["_", 'APT::Periodic::Update-Package-Lists "0";',
                                    'APT::Periodic::Unattended-Upgrade "0";'])
        for arg in args:
            self.assertNotIn(r'\"', arg)
        snippet = args[2]
        self.assertIn("if command -v systemctl >/dev/null 2>&1; then", snippet)
        self.assertIn("[ -d /etc/apt/apt.conf.d ]", snippet)
        self.assertIn("[ -w /etc/apt/apt.conf.d ]", snippet)
        self.assertIn("[ ! -L /etc/apt/apt.conf.d/20auto-upgrades ]", snippet)
        self.assertIn("[ ! -d /etc/apt/apt.conf.d/20auto-upgrades ]", snippet)
        self.assertLess(snippet.index("systemctl stop"), snippet.index("systemctl disable"))
        self.assertLess(snippet.index("systemctl disable"), snippet.index("systemctl mask"))
        self.assertLess(snippet.index("systemctl mask"), snippet.index("mktemp"))
        self.assertLess(snippet.index("mktemp"), snippet.index("chmod 0644"))
        self.assertLess(snippet.index("chmod 0644"), snippet.index("mv -f"))

        # A failed sudo must terminate replay before apt-get, even under set -e.
        failed = subprocess.run(["/bin/bash", "--noprofile", "--norc", "-e"],
                                input='sudo() { if [[ $1 == sh ]]; then return 73; fi; exit 92; }\n'
                                      + result.stdout + "\nexit 93\n",
                                cwd=self.root, env={"PATH": "/nonexistent"},
                                capture_output=True, text=True, timeout=5)
        self.assertEqual(failed.returncode, 73)

        apt_conf = self.root / "apt.conf.d"
        apt_conf.mkdir()
        config = apt_conf / "20auto-upgrades"
        expected_config = ('APT::Periodic::Update-Package-Lists "0";\n'
                           'APT::Periodic::Unattended-Upgrade "0";\n')
        args[2] = snippet.replace("/etc/apt/apt.conf.d", shlex.quote(str(apt_conf)))
        self.assertNotIn("/etc/apt/apt.conf.d", args[2])
        stub_dir = self.root / "apt-stubs"
        stub_dir.mkdir()
        systemctl = stub_dir / "systemctl"
        systemctl.write_text('#!/bin/sh\necho "$@" >> systemctl.log\nexit 1\n')
        systemctl.chmod(0o700)
        log = self.root / "systemctl.log"
        expected_calls = []
        for action in ("stop", "disable", "mask"):
            units = ["apt-daily.timer", "apt-daily-upgrade.timer"]
            if action != "disable":
                units.extend(["apt-daily.service", "apt-daily-upgrade.service"])
            units.append("unattended-upgrades.service")
            expected_calls.extend(f"{action} {unit}" for unit in units)

        def execute_guard():
            log.write_text("")
            subprocess.run(["/bin/sh", *args[1:]], cwd=self.root,
                           env={"PATH": f"{stub_dir}:/usr/bin:/bin"},
                           capture_output=True, text=True, check=True, timeout=5)
            self.assertEqual(log.read_text().splitlines(), expected_calls)
            self.assertEqual(list(apt_conf.iterdir()), [config])

        execute_guard()
        self.assertEqual(config.read_text(), expected_config)
        self.assertEqual(config.stat().st_mode & 0o777, 0o644)

        # Replacement must be atomic rather than truncating the original inode.
        config.write_text("old configuration\n")
        config.chmod(0o600)
        with config.open() as original:
            execute_guard()
            self.assertEqual(original.read(), "old configuration\n")
        self.assertEqual(config.read_text(), expected_config)
        self.assertEqual(config.stat().st_mode & 0o777, 0o644)

        config.unlink()
        target = self.root / "protected-config"
        target.write_text("do not overwrite\n")
        config.symlink_to(target)
        execute_guard()
        self.assertTrue(config.is_symlink())
        self.assertEqual(config.readlink(), target)
        self.assertEqual(target.read_text(), "do not overwrite\n")

        target.unlink()
        execute_guard()
        self.assertTrue(config.is_symlink())
        self.assertFalse(target.exists())

        config.unlink()
        config.mkdir()
        execute_guard()
        self.assertTrue(config.is_dir())
        self.assertEqual(list(config.iterdir()), [])

    def test_dry_run_matches_live(self):
        for env in (dict(GCP_ZONE="us-central1-a"), dict(GCP_ZONE="us-central1-a", GCP_ZONES=""),
                    dict(GCP_ZONES=ZONES, GCP_ZONE="us-west1-a")):
            zones = (env.get("GCP_ZONES") or env["GCP_ZONE"]).split(",")
            preview = self.invoke("--dry-run", IMAGE_FAMILY="test family", **env)
            self.assertEqual(self.calls, [])
            live = self.invoke(SUCCESS=zones[-1], IMAGE_FAMILY="test family", **env)
            self.assertEqual(live.stdout, "created\n")
            self.assertEqual(live.stderr, "ZONE_RESOURCE_POOL_EXHAUSTED\n" * (len(zones) - 1))
            self.assertEqual(self.calls, [shlex.split(line) for line in preview.stdout.splitlines()])
            self.assertEqual([call[6] for call in self.calls], ["--zone=" + z for z in zones])
            for call in self.calls:
                self.assertEqual(call[:5], ["gcloud", "compute", "instances", "create", "gpu"])
                self.assertIn("--provisioning-model=STANDARD", call)
                self.assertIn("--image-family=test family", call)
                self.assertFalse(any(arg.startswith("--billing-project") for arg in call))

    def test_capacity_only(self):
        for error in ("RESOURCE_POOL_EXHAUSTED", "ZONE_RESOURCE_POOL_EXHAUSTED_WITH_DETAILS",
                      "Zone does not have enough resources available to fulfill the request"):
            self.invoke(GCP_ZONES=ZONES, ERROR=error, SUCCESS="us-central1-b")
            self.assertEqual(len(self.calls), 2)
        result = self.invoke(GCP_ZONES=ZONES, status=17)
        self.assertEqual(len(self.calls), 3)
        self.assertIn("capacity exhausted in all zones", result.stderr)

    def test_missing_g2_fallback_and_fatal_errors(self):
        missing = "Machine type with name 'g2-standard-4' does not exist in zone 'us-east4-b'"
        env = dict(SUCCESS="us-central1-b",
                   GCP_ZONES="us-east4-b,us-central1-b", BILLING_PROJECT="billing-proj")
        prefix = "Invalid value for field 'resource.machineType': "
        self.invoke(ERROR=prefix + "... " + missing, **env)
        self.assertIn("--zone=us-central1-b", self.calls[1])
        self.invoke(ERROR="ERROR: ... Could not fetch resource:\n - " + prefix +
                          "'https://...'. " + missing + ".", **env)
        self.assertIn("--zone=us-central1-b", self.calls[1])
        for call in self.calls:
            self.assertEqual(call[-1], "--billing-project=billing-proj")
        for error in ("Invalid value for field 'resource.machineType': bad", "Invalid project",
                      "quota: " + missing, "Permission denied: " + missing,
                      "ERROR: invalid boot disk; " + missing, missing + " (invalid billing)",
                      prefix + "... " + missing + "\nInvalid boot disk",
                      prefix + "... " + prefix + missing,
                      "boot disk invalid value for field 'resource.machineType': 'x'. " + missing + ".",
                      "ERROR: (gcloud.compute.instances.create) Could not fetch resource:\n - " +
                      prefix + "'https://...'. " + missing + ".\n - The resource "
                      "'projects/p/zones/us-east4-b/images/foo' was not found",
                      prefix + "'x'. " + missing + ".\n - Boot disk size must be at least 50GB",
                      "Machine type with name 'g2-standard-4\" does not exist in zone 'us-east4-b'",
                      missing.replace("g2-standard-4", "g2-standard-96"),
                      missing.replace("us-east4-b", "europe-west4-a"),
                      missing.replace("g2-standard", "n1-standard")):
            with self.subTest(error=error):
                self.invoke(ERROR=error, status=17, **env)
                self.assertEqual(len(self.calls), 1)
                self.assertIn("--zone=us-east4-b", self.calls[0])

    def test_other_errors(self):
        for error in ("authentication failed", "PERMISSION_DENIED", "quota exceeded",
                      "INVALID_ARGUMENT", "ALREADY_EXISTS", "RESOURCE_EXHAUSTED",
                      "unknown", "NOT_RESOURCE_POOL_EXHAUSTED", "quota: RESOURCE_POOL_EXHAUSTED"):
            with self.subTest(error=error):
                result = self.invoke(GCP_ZONES=ZONES, ERROR=error, status=17)
                self.assertEqual(len(self.calls), 1)
                self.assertEqual(result.stderr, error + "\n")

    def test_validation_before_create(self):
        cases = [dict(GCP_ZONES=ZONES, BILLING_PROJECT="bad_name"), {}, {"GCP_ZONES": ""}, {"GCP_ZONE": "bad", "GCP_ZONES": ZONES}]
        for bad in ("-x", "us-central1", "US-central1-a", "us-central1-a ", "us-central1-a\nx",
                    "," + ZONES, ZONES + ",", ZONES + ",,us-west1-a", ZONES + ", bad"):
            cases.extend([{"GCP_ZONE": bad}, {"GCP_ZONES": bad}])
        for key, value in (("PROVISIONING_MODEL", "SPOT"), ("GCP_PREEMPTIBLE", "true"),
                           ("USE_SPOT", "yes"), ("PROVISIONING_TYPE", "preemptible")):
            cases.append({"GCP_ZONES": ZONES, key: value})
        for env in cases:
            with self.subTest(env=env):
                self.invoke(status=2, **env)
                self.assertEqual(self.calls, [])
                self.assertEqual(self.invoke("--dry-run", status=2, **env).stdout, "")

    def test_prebaked_image_flags(self):
        cases = [
            (dict(GCP_ZONE="us-central1-a", PREBAKED_IMAGE="sublemma-l4-serve-v1"),
             ["--image-project=project", "--image=sublemma-l4-serve-v1"]),
            (dict(GCP_ZONE="us-central1-a", PREBAKED_IMAGE="sublemma-l4-serve-v1",
                  PREBAKED_IMAGE_PROJECT="img-proj"),
             ["--image-project=img-proj", "--image=sublemma-l4-serve-v1"]),
            (dict(GCP_ZONE="us-central1-a",
                  PREBAKED_IMAGE="projects/img-proj/global/images/sublemma-l4-serve-v1"),
             ["--image=projects/img-proj/global/images/sublemma-l4-serve-v1"]),
            (dict(GCP_ZONE="us-central1-a", PREBAKED_IMAGE_FAMILY="sublemma-l4-serve"),
             ["--image-project=project", "--image-family=sublemma-l4-serve"]),
            (dict(GCP_ZONE="us-central1-a", PREBAKED_IMAGE_FAMILY="sublemma-l4-serve",
                  PREBAKED_IMAGE_PROJECT="img-proj"),
             ["--image-project=img-proj", "--image-family=sublemma-l4-serve"]),
        ]
        for env, expected in cases:
            with self.subTest(env=env):
                preview = self.invoke("--dry-run", **env)
                argv = shlex.split(preview.stdout.strip())
                self.assertIn("--provisioning-model=STANDARD", argv)
                self.assertIn("--maintenance-policy=TERMINATE", argv)
                for flag in expected:
                    self.assertIn(flag, argv)
                self.assertNotIn("--image-family=pytorch-2-9-cu129-ubuntu-2404-nvidia-580", argv)
                if "PREBAKED_IMAGE" in env and env["PREBAKED_IMAGE"].startswith("projects/"):
                    self.assertFalse(any(a.startswith("--image-project=") for a in argv))

    def test_prebaked_image_validation(self):
        bad_cases = [
            dict(GCP_ZONE="us-central1-a", GCP_PROJECT="BAD_PROJECT"),
            dict(GCP_ZONE="us-central1-a", PREBAKED_IMAGE="img-a", PREBAKED_IMAGE_FAMILY="fam-a"),
            dict(GCP_ZONE="us-central1-a", PREBAKED_IMAGE_PROJECT="img-proj"),
            dict(GCP_ZONE="us-central1-a",
                 PREBAKED_IMAGE="projects/img-proj/global/images/img-a",
                 PREBAKED_IMAGE_PROJECT="img-proj"),
            dict(GCP_ZONE="us-central1-a", PREBAKED_IMAGE="BAD_NAME"),
            dict(GCP_ZONE="us-central1-a", PREBAKED_IMAGE="projects/bad/other/img-a"),
            dict(GCP_ZONE="us-central1-a", PREBAKED_IMAGE_FAMILY="BAD_FAMILY"),
            dict(GCP_ZONE="us-central1-a", PREBAKED_IMAGE="img-a", PREBAKED_IMAGE_PROJECT="-bad"),
        ]
        for env in bad_cases:
            with self.subTest(env=env):
                self.invoke("--dry-run", status=2, **env)
                self.assertEqual(self.calls, [])


class PullModelTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.local_dir = self.root / "model"
        self.gcs_log = self.root / "gcloud_calls"
        self.hf_log = self.root / "hf_calls"
        self.src_dir = self.root / "gcs_src"
        self.src_dir.mkdir()

        gcloud_mock = self.root / "gcloud"
        gcloud_mock.write_text("""#!/bin/bash
printf '%q ' "$@" >> "$GCLOUD_LOG"
echo >> "$GCLOUD_LOG"
if [[ "${GCLOUD_FAIL:-0}" == "1" ]]; then
    echo "ERROR: object not found" >&2
    exit 1
fi
if [[ "$1" == "storage" && "$2" == "rsync" && -d "${GCS_FIXTURE_DIR:-}" ]]; then
    cp -a "$GCS_FIXTURE_DIR/." "$5/"
fi
""")
        gcloud_mock.chmod(0o700)

        hf_mock = self.root / "huggingface-cli"
        hf_mock.write_text("""#!/bin/bash
printf '%q ' "$@" >> "$HF_LOG"
echo >> "$HF_LOG"
if [[ "${HF_FAIL:-0}" == "1" ]]; then
    echo "hf error" >&2
    exit 1
fi
""")
        hf_mock.chmod(0o700)

    def write_fixture(self, files, manifest=None):
        import hashlib
        for rel, data in files.items():
            target = self.src_dir / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
        if manifest is None:
            lines = [f"{hashlib.sha256(data).hexdigest()}  {rel}"
                     for rel, data in sorted(files.items())]
            (self.src_dir / "SHA256SUMS").write_text("\n".join(lines) + "\n")
        elif manifest != "OMIT":
            (self.src_dir / "SHA256SUMS").write_text(manifest)

    def invoke(self, *flags, status=0, **env):
        self.gcs_log.write_text("")
        self.hf_log.write_text("")
        defaults = dict(
            PATH=f"{self.root}:{os.environ['PATH']}",
            GCLOUD_LOG=str(self.gcs_log),
            HF_LOG=str(self.hf_log),
            GCS_FIXTURE_DIR=str(self.src_dir),
            MODEL_LOCAL_DIR=str(self.local_dir),
        )
        result = subprocess.run([SCRIPT, "--pull-model", *flags], cwd=self.root,
                                capture_output=True, text=True, env=defaults | env, timeout=10)
        self.assertEqual(result.returncode, status, result)
        self.gcs_calls = [shlex.split(line) for line in self.gcs_log.read_text().splitlines()]
        self.hf_calls = [shlex.split(line) for line in self.hf_log.read_text().splitlines()]
        return result

    def test_dry_run_gcs_and_bucket_normalization(self):
        res = self.invoke("--dry-run", SUBLEMMA_MODELS_BUCKET="gs://my-models-bucket/")
        self.assertEqual(self.gcs_calls, [])
        self.assertEqual(self.hf_calls, [])
        self.assertIn("gs://my-models-bucket/models/Goedel-Prover-V2-8B", res.stdout)
        self.assertIn("sha256sum -c --strict", res.stdout)
        self.assertNotIn("huggingface-cli", res.stdout)

        res2 = self.invoke("--dry-run", MODEL_GCS_URI="gs://my-models-bucket/custom/prefix/",
                           ALLOW_HF_FALLBACK="1", HF_REVISION="abc123")
        self.assertIn("gs://my-models-bucket/custom/prefix", res2.stdout)
        self.assertIn("huggingface-cli", res2.stdout)
        self.assertIn("abc123", res2.stdout)

    def test_pull_model_gcs_valid_sha256(self):
        self.write_fixture({
            "config.json": b'{"model_type": "qwen2"}\n',
            "nested/weights.bin": b"hello-weights",
        })
        res = self.invoke(SUBLEMMA_MODELS_BUCKET="my-models-bucket")
        self.assertEqual(len(self.gcs_calls), 1)
        self.assertEqual(self.gcs_calls[0][:3], ["storage", "rsync", "-r"])
        self.assertEqual(self.gcs_calls[0][3], "gs://my-models-bucket/models/Goedel-Prover-V2-8B")
        self.assertEqual(self.hf_calls, [])
        self.assertEqual(self.gcs_calls[0][-1], str(self.local_dir))
        self.assertIn("config.json: OK", res.stdout)
        self.assertIn("nested/weights.bin: OK", res.stdout)

    def test_parallel_verification_and_billing(self):
        files = {name: name.encode() for name in (
            "-dash.bin", "pct%name.bin", "dol$lar.bin", "quote'name.bin", "a file.bin", "nested/b.bin")}
        self.write_fixture(files)
        env = dict(SHA256_JOBS="16", BILLING_PROJECT="billing-proj", ALLOW_HF_FALLBACK="1",
                   SUBLEMMA_MODELS_BUCKET="my-models-bucket")
        preview = self.invoke("--dry-run", **env)
        self.assertIn("(jobs=16)", preview.stdout)
        result = self.invoke(**env)
        self.assertEqual(self.gcs_calls[0][-1], "--billing-project=billing-proj")
        ok_names = set()
        lines = result.stdout.splitlines()
        self.assertEqual(len(lines), len(files), result.stdout)
        for line in lines:
            self.assertTrue(line.endswith(": OK"), line)
            label = line[:-4]
            if label in files:
                ok_names.add(label)
            else:
                parsed = shlex.split(label)
                self.assertEqual(len(parsed), 1, line)
                ok_names.add(parsed[0])
        self.assertEqual(ok_names, set(files))
        (self.src_dir / "a file.bin").write_bytes(b"changed")
        self.invoke(status=2, **env)
        self.assertEqual(self.hf_calls, [])

    def test_invalid_jobs_and_billing_before_fallback(self):
        cases = [dict(SHA256_JOBS=v) for v in ("", "0", "-1", "17", "04", "abc", "4 ")]
        for env in cases + [dict(BILLING_PROJECT="bad_name")]:
            for flags in ((), ("--dry-run",)):
                with self.subTest(env=env, flags=flags):
                    result = self.invoke(*flags, ALLOW_HF_FALLBACK="1", status=2, **env)
                    self.assertIn(next(iter(env)), result.stderr)
                    self.assertEqual(self.hf_calls, [])
                    self.assertEqual(self.gcs_calls, [])

    def test_pull_model_sha256_fail_closed_no_hf_fallback(self):
        import hashlib
        import shutil
        good_hash = hashlib.sha256(b"good").hexdigest()
        bad_hash = "0" * 64
        cases = [
            ("missing", "OMIT"),
            ("empty", ""),
            ("mismatch", f"{bad_hash}  config.json\n"),
            ("missing_file", f"{good_hash}  nonexistent.bin\n"),
            ("malformed", "not-a-valid-line\n"),
            ("traversal", f"{good_hash}  ../escape\n"),
            ("dot_prefix", f"{good_hash}  ./config.json\n"),
            ("dot_self_ref", f"{good_hash}  ./SHA256SUMS\n"),
            ("crlf", f"{good_hash}  config.json\r\n"),
            ("absolute", f"{good_hash}  /etc/passwd\n"),
            ("self_ref", f"{good_hash}  SHA256SUMS\n"),
            ("duplicate", f"{good_hash}  config.json\n{good_hash}  config.json\n"),
            ("blank_line", f"{good_hash}  config.json\n\n"),
        ]
        for label, manifest in cases:
            with self.subTest(case=label):
                if self.local_dir.exists():
                    shutil.rmtree(self.local_dir)
                if (self.src_dir / "SHA256SUMS").exists():
                    (self.src_dir / "SHA256SUMS").unlink()
                self.write_fixture({"config.json": b"good"}, manifest=manifest)
                self.invoke(SUBLEMMA_MODELS_BUCKET="my-models-bucket",
                            ALLOW_HF_FALLBACK="1", status=2)
                self.assertEqual(len(self.gcs_calls), 1)
                self.assertEqual(self.hf_calls, [])

    def test_pull_model_symlink_rejected(self):
        import hashlib
        import shutil
        target = self.root / "real_sums"
        target.write_text("0" * 64 + "  config.json\n")
        self.write_fixture({"config.json": b"good"})
        (self.src_dir / "SHA256SUMS").unlink()
        (self.src_dir / "SHA256SUMS").symlink_to(target)
        self.invoke(SUBLEMMA_MODELS_BUCKET="my-models-bucket", ALLOW_HF_FALLBACK="1", status=2)
        self.assertEqual(self.hf_calls, [])

        # Symlinked model file
        shutil.rmtree(self.local_dir)
        shutil.rmtree(self.src_dir)
        self.src_dir.mkdir()
        real_file = self.root / "real_model.bin"
        real_file.write_bytes(b"real")
        (self.src_dir / "model.bin").symlink_to(real_file)
        (self.src_dir / "SHA256SUMS").write_text(f"{hashlib.sha256(b'real').hexdigest()}  model.bin\n")
        self.invoke(SUBLEMMA_MODELS_BUCKET="my-models-bucket", ALLOW_HF_FALLBACK="1", status=2)
        self.assertEqual(self.hf_calls, [])

        # Symlinked parent directory
        shutil.rmtree(self.local_dir)
        shutil.rmtree(self.src_dir)
        self.src_dir.mkdir()
        real_dir = self.root / "real_sub"
        real_dir.mkdir()
        (real_dir / "model.bin").write_bytes(b"real")
        (self.src_dir / "sub").symlink_to(real_dir)
        (self.src_dir / "SHA256SUMS").write_text(f"{hashlib.sha256(b'real').hexdigest()}  sub/model.bin\n")
        self.invoke(SUBLEMMA_MODELS_BUCKET="my-models-bucket", ALLOW_HF_FALLBACK="1", status=2)
        self.assertEqual(self.hf_calls, [])

    def test_pull_model_rejects_dot_segments(self):
        for env in (
            dict(SUBLEMMA_MODELS_BUCKET="my-models-bucket", MODEL_REPO="org/.."),
            dict(SUBLEMMA_MODELS_BUCKET="my-models-bucket", MODEL_REPO="./model"),
            dict(MODEL_GCS_URI="gs://my-models-bucket/a/../b"),
            dict(MODEL_GCS_URI="gs://my-models-bucket/a/./b"),
        ):
            with self.subTest(env=env):
                self.invoke("--dry-run", status=2, **env)
                self.assertEqual(self.gcs_calls, [])
                self.assertEqual(self.hf_calls, [])

    def test_pull_model_gcs_failure_fallback(self):
        self.invoke(SUBLEMMA_MODELS_BUCKET="my-models-bucket", GCLOUD_FAIL="1", status=2)
        self.assertEqual(len(self.gcs_calls), 1)
        self.assertEqual(self.hf_calls, [])

        res = self.invoke(SUBLEMMA_MODELS_BUCKET="my-models-bucket", GCLOUD_FAIL="1",
                          ALLOW_HF_FALLBACK="1", HF_REVISION="main")
        self.assertEqual(len(self.gcs_calls), 1)
        self.assertEqual(self.hf_calls, [[
            "download", "Goedel-LM/Goedel-Prover-V2-8B",
            "--local-dir", str(self.local_dir), "--revision", "main",
        ]])
        self.assertIn("falling back to HuggingFace", res.stderr)

    def test_pull_model_no_gcs_uri(self):
        self.invoke(status=2)
        self.assertEqual(self.gcs_calls, [])
        self.assertEqual(self.hf_calls, [])

        self.invoke(ALLOW_HF_FALLBACK="1", MODEL_REPO="Goedel-LM/Goedel-Prover-V2-8B")
        self.assertEqual(self.gcs_calls, [])
        self.assertEqual(self.hf_calls, [[
            "download", "Goedel-LM/Goedel-Prover-V2-8B", "--local-dir", str(self.local_dir),
        ]])

    def test_pull_model_rejects_spot(self):
        self.invoke("--dry-run", SUBLEMMA_MODELS_BUCKET="my-models-bucket",
                    USE_SPOT="1", status=2)
        self.assertEqual(self.gcs_calls, [])
        self.assertEqual(self.hf_calls, [])
