"""Run the physical handoff harness self-tests without third-party packages."""
from pathlib import Path
import subprocess
import sys
import unittest


class RandomHandoffTests(unittest.TestCase):
    def test_stdlib(self):
        script = Path(__file__).resolve().parents[1] / "tools/ghidra-varint/chain/random_selftest.py"
        subprocess.run([sys.executable, "-B", "-S", str(script)], check=True, timeout=15)
