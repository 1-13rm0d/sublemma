import hashlib
import os
from pathlib import Path
import shlex
import subprocess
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
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.gcloud_log = self.root / "gcloud_calls"

        gcloud_mock = self.root / "gcloud"
        gcloud_mock.write_text("""#!/bin/bash
printf '%q ' "$@" >> "$GCLOUD_LOG"
echo >> "$GCLOUD_LOG"
if [[ "$1 $2 $3" == "compute instances create" && "$6" != "--zone=$SUCCESS_ZONE" ]]; then
    echo "ZONE_RESOURCE_POOL_EXHAUSTED" >&2
    exit 17
fi
if [[ "$1 $2" == "compute ssh" && "${SSH_FAIL:-0}" == "1" ]]; then
    echo "ssh failed" >&2
    exit 19
fi
""")
        gcloud_mock.chmod(0o700)

    def invoke(self, *flags, status=0, **env):
        self.gcloud_log.write_text("")
        defaults = dict(
            PATH=f"{self.root}:{os.environ['PATH']}",
            GCLOUD_LOG=str(self.gcloud_log),
            GCP_PROJECT="project",
            GCP_ZONES=ZONES,
            IMAGE_VERSION="20261231",
            SUCCESS_ZONE="us-central1-b",
        )
        result = subprocess.run([SCRIPT, "--prebake-image", *flags], cwd=self.root,
                                capture_output=True, text=True, env=defaults | env, timeout=10)
        self.assertEqual(result.returncode, status, result)
        self.calls = [shlex.split(line) for line in self.gcloud_log.read_text().splitlines()]
        return result

    def test_dry_run_prebake_steps(self):
        res = self.invoke("--dry-run")
        self.assertEqual(self.calls, [])
        lines = [shlex.split(line) for line in res.stdout.splitlines()]
        # 2 candidate creates + ssh + stop + images create + delete = 6 lines
        self.assertEqual(len(lines), 6)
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
            dict(USE_SPOT="true"),
            dict(GCP_PREEMPTIBLE="1"),
            dict(MACHINE_TYPE="n1-standard-4"),
            dict(VENV_ROOT="relative/path"),
            dict(PREBAKED_IMAGE_NAME="BAD_NAME"),
            dict(PREBAKED_IMAGE_FAMILY="BAD_FAMILY"),
            dict(BASE_IMAGE_PROJECT="BAD_PROJECT"),
            dict(BASE_IMAGE_FAMILY="BAD_FAMILY"),
        ):
            with self.subTest(env=env):
                self.invoke("--dry-run", status=2, **env)
                self.assertEqual(self.calls, [])
