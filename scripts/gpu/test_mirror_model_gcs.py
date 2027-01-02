import hashlib
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile
import unittest


SCRIPT = Path(__file__).resolve().with_name("mirror_model_gcs.sh")
ZONES = "us-central1-a,us-central1-b"


class MirrorModelTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.staging = self.root / "staging"
        self.staging.mkdir()
        self.gcs_log = self.root / "gcloud_calls"
        self.hf_log = self.root / "hf_calls"

        gcloud_mock = self.root / "gcloud"
        gcloud_mock.write_text("""#!/bin/bash
printf '%q ' "$@" >> "$GCLOUD_LOG"
echo >> "$GCLOUD_LOG"
if [[ "${GCLOUD_FAIL:-0}" == "1" ]]; then
    echo "rsync failed" >&2
    exit 1
fi
""")
        gcloud_mock.chmod(0o700)

        hf_mock = self.root / "huggingface-cli"
        hf_mock.write_text("""#!/bin/bash
printf '%q ' "$@" >> "$HF_LOG"
echo >> "$HF_LOG"
""")
        hf_mock.chmod(0o700)

    def invoke(self, *flags, status=0, **env):
        self.gcs_log.write_text("")
        self.hf_log.write_text("")
        defaults = dict(
            PATH=f"{self.root}:{os.environ['PATH']}",
            GCLOUD_LOG=str(self.gcs_log),
            HF_LOG=str(self.hf_log),
            STAGING_DIR=str(self.staging),
        )
        result = subprocess.run([SCRIPT, "--mirror-model", *flags], cwd=self.root,
                                capture_output=True, text=True, env=defaults | env, timeout=10)
        self.assertEqual(result.returncode, status, result)
        self.gcs_calls = [shlex.split(line) for line in self.gcs_log.read_text().splitlines()]
        self.hf_calls = [shlex.split(line) for line in self.hf_log.read_text().splitlines()]
        return result

    def test_dry_run_mirror(self):
        res = self.invoke("--dry-run", SUBLEMMA_MODELS_BUCKET="my-models-bucket",
                          HF_REVISION="rev42")
        self.assertEqual(self.gcs_calls, [])
        self.assertEqual(self.hf_calls, [])
        self.assertIn("huggingface-cli", res.stdout)
        self.assertIn("rev42", res.stdout)
        self.assertIn("gs://my-models-bucket/models/Goedel-Prover-V2-8B", res.stdout)
        self.assertIn("SHA256SUMS", res.stdout)

        res_skip = self.invoke("--dry-run", MODEL_GCS_URI="gs://my-models-bucket/custom/",
                               SKIP_DOWNLOAD="1")
        self.assertNotIn("huggingface-cli", res_skip.stdout)
        self.assertIn("gs://my-models-bucket/custom", res_skip.stdout)

    def test_live_mirror_generates_deterministic_sha256sums(self):
        (self.staging / "z_weights.bin").write_bytes(b"weights")
        sub = self.staging / "sub"
        sub.mkdir()
        cfg_bytes = b"{}\n"
        (sub / "a_config.json").write_bytes(cfg_bytes)
        git_dir = self.staging / ".git"
        git_dir.mkdir()
        (git_dir / "HEAD").write_text("ref: refs/heads/main\n")
        cache_dir = self.staging / ".cache"
        cache_dir.mkdir()
        (cache_dir / "tmp").write_text("ignore\n")

        res = self.invoke(SUBLEMMA_MODELS_BUCKET="my-models-bucket", SKIP_DOWNLOAD="1")
        manifest = (self.staging / "SHA256SUMS").read_text().splitlines()
        expected = [
            f"{hashlib.sha256(cfg_bytes).hexdigest()}  sub/a_config.json",
            f"{hashlib.sha256(b'weights').hexdigest()}  z_weights.bin",
        ]
        self.assertEqual(manifest, expected)
        self.assertEqual(self.hf_calls, [])
        self.assertEqual(len(self.gcs_calls), 1)
        self.assertEqual(self.gcs_calls[0][:3], ["storage", "rsync", "-r"])
        self.assertEqual(self.gcs_calls[0][-1], "gs://my-models-bucket/models/Goedel-Prover-V2-8B")
        self.assertIn("mirrored and verified:", res.stdout)

    def test_mirror_billing_and_no_ssh_rejection(self):
        (self.staging / "weights.bin").write_bytes(b"weights")
        env = dict(SUBLEMMA_MODELS_BUCKET="my-models-bucket", SKIP_DOWNLOAD="1")
        self.invoke(BILLING_PROJECT="billing-proj", **env)
        self.assertEqual(self.gcs_calls[0][-1], "--billing-project=billing-proj")
        self.invoke("--dry-run", BILLING_PROJECT="bad_name", status=2, **env)
        self.invoke("--no-ssh", status=2, **env)
        self.assertEqual(self.gcs_calls, [])

    def test_mirror_rsync_failure_fails_closed(self):
        (self.staging / "weights.bin").write_bytes(b"weights")
        res = self.invoke(SUBLEMMA_MODELS_BUCKET="my-models-bucket", SKIP_DOWNLOAD="1",
                          GCLOUD_FAIL="1", status=1)
        self.assertNotIn("mirrored and verified:", res.stdout)

    def test_mirror_rejects_empty_and_symlink(self):
        self.invoke(SUBLEMMA_MODELS_BUCKET="my-models-bucket", SKIP_DOWNLOAD="1", status=2)
        self.assertEqual(self.gcs_calls, [])

        target = self.root / "real.bin"
        target.write_bytes(b"data")
        deep = self.staging / "a" / "b" / "c" / "d" / "e"
        deep.mkdir(parents=True)
        (deep / "link.bin").symlink_to(target)
        self.invoke(SUBLEMMA_MODELS_BUCKET="my-models-bucket", SKIP_DOWNLOAD="1", status=2)
        self.assertEqual(self.gcs_calls, [])

    def test_mirror_rejects_spot_and_missing_bucket(self):
        self.invoke("--dry-run", status=2)
        self.invoke("--dry-run", SUBLEMMA_MODELS_BUCKET="my-models-bucket",
                    PROVISIONING_MODEL="SPOT", status=2)
        self.invoke("--dry-run", SUBLEMMA_MODELS_BUCKET="my-models-bucket",
                    MODEL_REPO="org/..", status=2)
        self.invoke("--dry-run", MODEL_GCS_URI="gs://my-models-bucket/a/../b", status=2)
        self.assertEqual(self.gcs_calls, [])


class PrebakeImageTests(unittest.TestCase):
    def setUp(self):
        self.receipt = dict(status="ok", exit_code=0, vllm_version="1.2", run_id="CAPTURED",
                            image_name="sublemma-l4-serve-v20261231", image_version="20261231",
                            venv_root="/opt/sublemma-venvs")
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.gcloud_log = self.root / "gcloud_calls"

        gcloud_mock = self.root / "gcloud"
        gcloud_mock.write_text("""#!/bin/bash
printf '%q ' "$@" >> "$GCLOUD_LOG"
echo >> "$GCLOUD_LOG"
if [[ "$1 $2 $3" == "compute instances create" && "$6" != "--zone=$SUCCESS_ZONE" ]]; then
    echo "${ERROR:-ZONE_RESOURCE_POOL_EXHAUSTED}" >&2
    exit 17
fi
if [[ "$1 $2 $3" == "compute instances create" ]]; then
    for arg in "$@"; do
        if [[ $arg == --metadata-from-file=startup-script=* ]]; then
            cp "${arg#*=startup-script=}" startup.sh || exit 20
            bash -n startup.sh || exit 21
        fi
    done
elif [[ "$1 $2 $3" == "compute instances describe" ]]; then
    [[ $DESCRIBE_STATUS_FAIL != 1 ]] || exit 24
    if [[ $STATE == RUNNING || ($STATE == transition && ! -e polled) ]]; then
        touch polled
        echo RUNNING
    else
        echo TERMINATED
    fi
elif [[ "$1 $2" == "storage cp" ]]; then
    [[ -v RECEIPT ]] || exit 22
    if [[ $USE_CAPTURED_RUN_ID == 1 ]]; then
        run_id=$(sed -n 's/^run_id=//p' startup.sh)
        RECEIPT=${RECEIPT/CAPTURED/$run_id}
    fi
    printf '%s' "$RECEIPT" > "$4"
elif [[ "$1 $2 $3" == "compute instances delete" ]]; then
    exit "${DELETE_STATUS:-0}"
fi
if [[ "$1 $2" == "compute ssh" && "${SSH_FAIL:-0}" == "1" ]]; then
    echo "ssh failed" >&2
    exit 19
fi
""")
        gcloud_mock.chmod(0o700)

    def invoke(self, *flags, status=0, **env):
        self.gcloud_log.write_text("")
        temp = self.root / "tmp"
        temp.mkdir(exist_ok=True)
        defaults = dict(
            PATH=f"{self.root}:{os.environ['PATH']}",
            GCLOUD_LOG=str(self.gcloud_log),
            TMPDIR=str(temp),
            GCP_PROJECT="project",
            GCP_ZONES=ZONES,
            IMAGE_VERSION="20261231",
            SUCCESS_ZONE="us-central1-b",
        )
        result = subprocess.run([SCRIPT, "--prebake-image", *flags], cwd=self.root,
                                capture_output=True, text=True, env=defaults | env, timeout=10)
        self.assertEqual(result.returncode, status, result)
        self.assertEqual(list(temp.iterdir()), [])
        self.calls = [shlex.split(line) for line in self.gcloud_log.read_text().splitlines()]
        return result

    def test_missing_g2_fallback_and_fatal_errors(self):
        missing = "Machine type with name 'g2-standard-4' does not exist in zone 'us-east4-b'"
        env = dict(GCP_ZONES="us-east4-b,us-central1-b", BILLING_PROJECT="billing-proj")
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

    def test_no_ssh_preview(self):
        for flags, env, prefix in (
            (("--no-ssh",), {}, "gs://my-models-bucket/runs/prebake-20261231"),
            ((), dict(PREBAKE_NO_SSH="1", PREBAKE_RECEIPT_GCS_URI="gs://my-models-bucket/custom///"),
             "gs://my-models-bucket/custom"),
        ):
            result = self.invoke("--dry-run", *flags, SUBLEMMA_MODELS_BUCKET="gs://my-models-bucket/",
                                 TMPDIR=str(self.root / "missing"), BILLING_PROJECT="billing-proj", **env)
            self.assertEqual(self.calls, [])
            lines = [shlex.split(line) for line in result.stdout.splitlines() if line.startswith("gcloud")]
            self.assertEqual([line[3] for line in lines],
                             ["create", "create", "describe", prefix + "/receipt.json", "create", "delete"])
            for line in lines:
                self.assertEqual(line[-1], "--billing-project=billing-proj")
            for line in lines[:2]:
                self.assertIn("--metadata-from-file=startup-script=<startup-script>", line)
            self.assertIn("--format=value(status)", lines[2])
            self.assertIn("<receipt.json>", lines[3])
            self.assertEqual(lines[4][2], "images")
            for text in ("30", "900", "TERMINATED", 'status == "ok"', "exit_code == 0",
                         "vllm_version", "run_id", "image_name", "image_version", "venv_root"):
                self.assertIn(text, result.stdout)

    def test_no_ssh_live(self):
        self.invoke("--no-ssh", STATE="transition", PREBAKE_POLL_INTERVAL="1",
                    BILLING_PROJECT="billing-proj", VENV_ROOT="/opt/my env///",
                    SUBLEMMA_MODELS_BUCKET="my-models-bucket", USE_CAPTURED_RUN_ID="1",
                    RECEIPT=json.dumps(self.receipt | dict(venv_root="/opt/my env")))
        self.assertEqual([call[2] for call in self.calls], [
            "create", "create", "describe", "describe",
            "gs://my-models-bucket/runs/prebake-20261231/receipt.json", "create", "delete"])
        for call in self.calls:
            self.assertEqual(call[-1], "--billing-project=billing-proj")
        for call in self.calls[:2]:
            self.assertIn("--metadata=install-nvidia-driver=True", call)
            self.assertIn("--provisioning-model=STANDARD", call)
            self.assertIn("--maintenance-policy=TERMINATE", call)
            self.assertTrue(call[-2].startswith("--metadata-from-file=startup-script="))
        self.assertEqual(self.calls[-2][:2], ["compute", "images"])
        self.assertIn("--source-disk-zone=us-central1-b", self.calls[-2])
        script = (self.root / "startup.sh").read_text()
        self.assertRegex(script, r"(?m)^run_id=[0-9a-f]{32}$")
        self.assertNotIn('chmod -R a+rX "$venv_root"', script)
        self.assert_apt_upgrade_guard(script, "apt-get -o DPkg::Lock::Timeout=300 update")
        for text in (r"venv_root=/opt/my\ env", "receipt_uri=gs://my-models-bucket/runs/prebake-20261231",
                     "export DEBIAN_FRONTEND=noninteractive", "apt-get -o DPkg::Lock::Timeout=300 update",
                     "apt-get -o DPkg::Lock::Timeout=300 install -y python3.12-dev g++ python3.12-venv",
                     'chmod a+rX "$venv_root"', 'chmod -R a+rX "$venv_root/serve"',
                     "trap on_exit EXIT", "trap - EXIT", "poweroff", "vllm.__version__",
                     'gcloud storage cp "$receipt" "$receipt_uri/receipt.json"',
                     'gcloud storage cp "$log_file" "$receipt_uri/prebake.log"'):
            self.assertIn(text, script)

    @staticmethod
    def expected_systemctl_calls():
        timers = ["apt-daily.timer", "apt-daily-upgrade.timer"]
        services = ["apt-daily.service", "apt-daily-upgrade.service"]
        return [f"{action} {unit}"
                for action in ("stop", "disable", "mask")
                for unit in (timers + ([] if action == "disable" else services)
                             + ["unattended-upgrades.service"])]

    def assert_apt_upgrade_guard(self, script, update):
        before_update = script[:script.index(update)]
        previous = before_update.index("if command -v systemctl >/dev/null 2>&1; then")
        for action in ("stop", "disable", "mask"):
            units = [call.split()[1] for call in self.expected_systemctl_calls()
                     if call.startswith(action + " ")]
            loop = f"for unit in {' '.join(units)}; do"
            command = f'systemctl {action} "$unit" >/dev/null 2>&1 || true'
            loop_start = before_update.index(loop, previous)
            position = before_update.index(command)
            self.assertLess(previous, loop_start)
            self.assertLess(loop_start, position)
            self.assertLess(position, before_update.index("done", loop_start))
            previous = position
        for text in ("[ -d /etc/apt/apt.conf.d ]", "[ -w /etc/apt/apt.conf.d ]",
                     "[ ! -L /etc/apt/apt.conf.d/20auto-upgrades ]",
                     "[ ! -d /etc/apt/apt.conf.d/20auto-upgrades ]",
                     "mktemp /etc/apt/apt.conf.d/.20auto-upgrades.XXXXXX",
                     'chmod 0644 "$tmp"',
                     'mv -f -T "$tmp" /etc/apt/apt.conf.d/20auto-upgrades'):
            position = before_update.index(text)
            self.assertLess(previous, position)
            previous = position
        self.assertIn('APT::Periodic::Update-Package-Lists "0";', before_update)
        self.assertIn('APT::Periodic::Unattended-Upgrade "0";', before_update)
        self.assertNotIn("> /etc/apt/apt.conf.d/20auto-upgrades", script)

    def test_ssh_remote_setup_disables_unattended_upgrades_before_update(self):
        self.invoke(SUBLEMMA_MODELS_BUCKET="my-models-bucket")
        commands = [arg.removeprefix("--command=") for call in self.calls
                    if call[:2] == ["compute", "ssh"]
                    for arg in call if arg.startswith("--command=")]
        self.assertEqual(len(commands), 1)
        remote_setup = commands[0]
        self.assert_apt_upgrade_guard(remote_setup, "sudo apt-get update")
        self.assertIn("sudo sh -c", remote_setup)
        subprocess.run(["/bin/bash", "-n"], input=remote_setup, text=True,
                       check=True, timeout=5)

    def test_no_ssh_startup_script_runtime(self):
        self.invoke("--no-ssh", SUBLEMMA_MODELS_BUCKET="my-models-bucket",
                    USE_CAPTURED_RUN_ID="1", RECEIPT=json.dumps(self.receipt))
        script = (self.root / "startup.sh").read_text()
        run_id = next(line.split("=", 1)[1] for line in script.splitlines()
                      if line.startswith("run_id="))
        for mode in ("success", "install", "serialize"):
            with self.subTest(mode=mode):
                work = self.root / mode
                work.mkdir()
                root = work / "venvs"
                startup = script.replace("/var/log/sublemma-prebake.log", str(work / "log"))
                startup = startup.replace("/tmp/sublemma-prebake-receipt.json", str(work / "receipt"))
                # Never modify the host's APT configuration, even when tests run as root.
                apt_conf = work / "apt.conf.d"
                apt_conf.mkdir()
                startup = startup.replace("/etc/apt/apt.conf.d", shlex.quote(str(apt_conf)))
                self.assertNotIn("/etc/apt/apt.conf.d", startup)
                startup = startup.replace("venv_root=/opt/sublemma-venvs\n",
                                          f"venv_root={shlex.quote(str(root))}\n")
                self.assertIn(f"venv_root={shlex.quote(str(root))}\n", startup)

                def stub(name, body):
                    path = work / name
                    path.write_text("#!/bin/bash\n" + body + "\n")
                    path.chmod(0o700)

                # Every operation fails independently; all subsequent units must still run.
                stub("systemctl", 'echo "$@" >> systemctl.log\nexit 1')
                for name in ("apt-get", "shutdown", "sync"):
                    stub(name, "exit 0")
                stub("poweroff", "> powered-off")
                stub("gcloud", '[[ $1 == storage && $2 == cp ]] && cp "$3" "${4##*/}"')
                stub("python3.12", """mkdir -p "$3/bin"
cat > "$3/bin/python" <<'EOF'
#!/bin/bash
if [[ $1 == -c ]]; then echo 1.2; elif [[ $MODE == install ]]; then exit 7; fi
EOF
chmod +x "$3/bin/python" """)
                if mode == "serialize":
                    stub("python3", "exit 1")
                else:
                    (work / "python3").symlink_to(sys.executable)
                result = subprocess.run(["/bin/bash"], input=startup, cwd=work, text=True,
                                        env=dict(PATH=f"{work}:/usr/bin:/bin", MODE=mode), timeout=5)
                self.assertEqual(result.returncode, 7 if mode == "install" else 0)
                self.assertEqual((work / "systemctl.log").read_text().splitlines(),
                                 self.expected_systemctl_calls())
                self.assertEqual((apt_conf / "20auto-upgrades").read_text(),
                                 'APT::Periodic::Update-Package-Lists "0";\n'
                                 'APT::Periodic::Unattended-Upgrade "0";\n')
                self.assertEqual((apt_conf / "20auto-upgrades").stat().st_mode & 0o777, 0o644)
                self.assertEqual(list(apt_conf.iterdir()), [apt_conf / "20auto-upgrades"])
                self.assertTrue((work / "powered-off").exists())
                self.assertTrue((work / "prebake.log").is_file())
                uploaded = work / "receipt.json"
                if mode == "serialize":
                    self.assertFalse(uploaded.exists())
                    continue
                data = json.loads(uploaded.read_text())
                self.assertIs(type(data["exit_code"]), int)
                if mode == "install":
                    self.assertEqual(data["status"], "failed")
                    self.assertEqual(data["exit_code"], 7)
                else:
                    expected = self.receipt | dict(run_id=run_id, venv_root=str(root))
                    for key, value in expected.items():
                        self.assertEqual(data[key], value)

    def test_no_ssh_bad_receipts(self):
        prefix = "gs://my-models-bucket/custom"
        receipts = [None, "{", "[]", "{}"]
        for key in ("run_id", "exit_code", "vllm_version"):
            receipts.append(json.dumps({k: v for k, v in self.receipt.items() if k != key}))
        for key, values in (
            ("exit_code", (1, False, True)), ("status", ("failed",)),
            ("vllm_version", ("", "  ", 42)), ("run_id", ("wrong",)),
            ("image_name", ("other",)), ("image_version", ("20261230",)),
            ("venv_root", ("/opt/other",)),
        ):
            receipts.extend(json.dumps(self.receipt | {key: value}) for value in values)
        for receipt in receipts:
            with self.subTest(receipt=receipt):
                env = {} if receipt is None else dict(RECEIPT=receipt, USE_CAPTURED_RUN_ID="1")
                result = self.invoke("--no-ssh", status=2, PREBAKE_RECEIPT_GCS_URI=prefix, **env)
                self.assertIn(prefix + "/prebake.log", result.stderr)
                self.assertEqual(self.calls[-1][:3], ["compute", "instances", "delete"])
                self.assertFalse(any(c[:2] == ["compute", "images"] for c in self.calls))

    def test_no_ssh_describe_failure(self):
        self.invoke("--no-ssh", SUBLEMMA_MODELS_BUCKET="my-models-bucket",
                    DESCRIBE_STATUS_FAIL="1", status=24)
        self.assertEqual(self.calls[-1][:3], ["compute", "instances", "delete"])
        self.assertFalse(any(c[:2] == ["compute", "images"] for c in self.calls))

    def test_no_ssh_timeout_and_delete_failure(self):
        env = dict(PREBAKE_NO_SSH="1", SUBLEMMA_MODELS_BUCKET="my-models-bucket")
        result = self.invoke(STATE="RUNNING", PREBAKE_TIMEOUT="1", status=2, **env)
        self.assertIn("timed out", result.stderr)
        self.assertEqual(self.calls[-1][:3], ["compute", "instances", "delete"])
        self.assertFalse(any(c[:2] == ["compute", "images"] for c in self.calls))
        self.invoke(RECEIPT=json.dumps(self.receipt), USE_CAPTURED_RUN_ID="1",
                    DELETE_STATUS="23", status=23, **env)
        self.assertEqual(self.calls[-1][:3], ["compute", "instances", "delete"])

    def test_invalid_no_ssh_options(self):
        self.invoke("--dry-run", "--no-ssh", status=2)
        for env in (dict(PREBAKE_POLL_INTERVAL="0"), dict(PREBAKE_TIMEOUT="abc"),
                    dict(PREBAKE_TIMEOUT="9" * 20),
                    dict(PREBAKE_NO_SSH="maybe"), dict(USE_SPOT="1"),
                    dict(PREBAKE_RECEIPT_GCS_URI="bad"),
                    dict(PREBAKE_RECEIPT_GCS_URI="gs://my-models-bucket/a/../b"),
                    dict(PREBAKE_RECEIPT_GCS_URI="gs://my-models-bucket/.")):
            with self.subTest(env=env):
                self.invoke("--no-ssh", "--dry-run", SUBLEMMA_MODELS_BUCKET="my-models-bucket",
                            status=2, **env)
                self.assertEqual(self.calls, [])

    def test_dry_run_prebake_steps(self):
        res = self.invoke("--dry-run")
        self.assertEqual(self.calls, [])
        lines = [shlex.split(line) for line in res.stdout.splitlines()]
        # 2 candidate creates + ssh + stop + images create + delete = 6 lines
        self.assertEqual(len(lines), 6)
        self.assertNotIn("--billing-project", res.stdout)
        for line in lines[:2]:
            self.assertEqual(line[:4], ["gcloud", "compute", "instances", "create"])
            self.assertIn("--provisioning-model=STANDARD", line)
            self.assertIn("--maintenance-policy=TERMINATE", line)
        self.assertEqual(lines[2][:3], ["gcloud", "compute", "ssh"])
        self.assertEqual(lines[3][:4], ["gcloud", "compute", "instances", "stop"])
        self.assertEqual(lines[4][:4], ["gcloud", "compute", "images", "create"])
        self.assertIn("--family=sublemma-l4-serve", lines[4])
        self.assertEqual(lines[5][:4], ["gcloud", "compute", "instances", "delete"])

    def test_live_prebake_zone_fallback_and_cleanup(self):
        res = self.invoke()
        self.assertEqual(len(self.calls), 6)
        self.assertEqual(self.calls[0][5], "--zone=us-central1-a")
        self.assertEqual(self.calls[1][5], "--zone=us-central1-b")
        self.assertEqual(self.calls[2][:2], ["compute", "ssh"])
        self.assertIn("--zone=us-central1-b", self.calls[2])
        self.assertEqual(self.calls[3][:3], ["compute", "instances", "stop"])
        self.assertEqual(self.calls[4][:3], ["compute", "images", "create"])
        self.assertIn("sublemma-l4-serve-v20261231", self.calls[4])
        self.assertEqual(self.calls[5][:3], ["compute", "instances", "delete"])
        self.assertIn("--zone=us-central1-b", self.calls[5])
        self.assertIn("prebaked image created: sublemma-l4-serve-v20261231", res.stdout)

    def test_live_prebake_cleans_up_vm_on_ssh_failure(self):
        self.invoke(SSH_FAIL="1", status=19)
        self.assertEqual(self.calls[-1][:3], ["compute", "instances", "delete"])
        self.assertIn("--zone=us-central1-b", self.calls[-1])
        self.assertFalse(any(c[:3] == ["compute", "images", "create"] for c in self.calls))

    def test_prebake_rejects_spot_and_invalid_env(self):
        for env in (
            dict(BILLING_PROJECT="bad_name"),
            dict(USE_SPOT="true"),
            dict(GCP_PREEMPTIBLE="1"),
            dict(MACHINE_TYPE="n1-standard-4"),
            dict(VENV_ROOT="relative/path"),
            dict(VENV_ROOT='/opt/foo"bar'), dict(VENV_ROOT="/opt//bar"),
            dict(VENV_ROOT="//opt/bar"), dict(VENV_ROOT="/opt/foo\rbar"),
            dict(VENV_ROOT="/"), dict(VENV_ROOT="///"),
            dict(VENV_ROOT="/opt/.."), dict(VENV_ROOT="/opt/."),
            dict(PREBAKED_IMAGE_NAME="BAD_NAME"),
            dict(PREBAKED_IMAGE_FAMILY="BAD_FAMILY"),
            dict(BASE_IMAGE_PROJECT="BAD_PROJECT"),
            dict(BASE_IMAGE_FAMILY="BAD_FAMILY"),
        ):
            with self.subTest(env=env):
                self.invoke("--dry-run", status=2, **env)
                self.assertEqual(self.calls, [])
