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

    def test_capacity_only(self):
        for error in ("RESOURCE_POOL_EXHAUSTED", "ZONE_RESOURCE_POOL_EXHAUSTED_WITH_DETAILS",
                      "Zone does not have enough resources available to fulfill the request"):
            self.invoke(GCP_ZONES=ZONES, ERROR=error, SUCCESS="us-central1-b")
            self.assertEqual(len(self.calls), 2)
        result = self.invoke(GCP_ZONES=ZONES, status=17)
        self.assertEqual(len(self.calls), 3)
        self.assertIn("capacity exhausted in all zones", result.stderr)

    def test_other_errors(self):
        for error in ("authentication failed", "PERMISSION_DENIED", "quota exceeded",
                      "INVALID_ARGUMENT", "ALREADY_EXISTS", "RESOURCE_EXHAUSTED",
                      "unknown", "NOT_RESOURCE_POOL_EXHAUSTED", "quota: RESOURCE_POOL_EXHAUSTED"):
            with self.subTest(error=error):
                result = self.invoke(GCP_ZONES=ZONES, ERROR=error, status=17)
                self.assertEqual(len(self.calls), 1)
                self.assertEqual(result.stderr, error + "\n")

    def test_validation_before_create(self):
        cases = [{}, {"GCP_ZONES": ""}, {"GCP_ZONE": "bad", "GCP_ZONES": ZONES}]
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
