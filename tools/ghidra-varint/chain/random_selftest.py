"""Standard-library tests. No Lean, generators or external engines required."""
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import test_random as t


class Checks(unittest.TestCase):
    def test_selection(self):
        def draw(direction, i):
            return t.rng(123, direction, i).getrandbits(128)
        for direction in t.DIRECTIONS:
            all_cases = [draw(direction, i) for i in range(32)]
            self.assertEqual(all_cases[17], draw(direction, 17))
            self.assertEqual(all_cases[:8], [draw(direction, i) for i in range(8)])
        self.assertNotEqual(draw("pvp", 0), draw("vpv", 0))

    def test_generators(self):
        import random_pvp
        import random_vpv

        for direction, generator, faults in [
            ("pvp", random_pvp, {None, "bounds", "exhausted", "uninitialized"}),
            ("vpv", random_vpv, {None, "mem", "exhausted", "mismatch"}),
        ]:
            def sample(i):
                return generator.generate(t.rng(13295, direction, i), i)
            cases = [sample(i) for i in range(16)]
            self.assertEqual({family for family, _, _ in cases}, set(generator.FAMILIES))
            self.assertEqual({fault for _, _, fault in cases}, faults)
            for i in reversed(range(16)):
                self.assertEqual(cases[i], sample(i))

    def test_intent(self):
        err = {"error": {"vex": {"fault": {"mem": {"f": {"bounds": {}}}}}}}
        t.check("vpv", "bounds", err, err)
        for fault in (None, "missingPC"):
            with self.assertRaises(ValueError):
                t.check("vpv", fault, err, err)
        with self.assertRaises(ValueError):
            t.check("vpv", "bounds", {"ok": []}, {"ok": []})
        with self.assertRaises(ValueError):
            t.check("pvp", None, {}, {})

    def test_stripped(self):
        q = dict(regs={}, memory={}, layout={}, pc=0, fuel=5, program=[1], result=42)
        out = dict(entry=1, labels={}, irsbs={}, blocks=[1], result=42)
        art = t.strip("pvp", out, q)
        self.assertEqual(set(art), {"entry", "labels", "irsbs", "request"})
        self.assertEqual(set(art["request"]), set(q) - {"program", "result"})
        out = dict(program=[2], context=dict(blocks=[1], result=42, expected=[9]), result=42)
        self.assertEqual(t.strip("vpv", out, {}), dict(program=[2], context=dict(expected=[9])))

    def test_mismatch_canary(self):
        artifact = {"program": [2], "context": {}}
        def batch(direction, stage, inputs, timeout):
            if stage == "first":
                yield dict(first={"ok": {"events": [1, 2]}}, artifact=artifact)
            else:
                self.assertEqual(inputs, [artifact])
                yield dict(second={"ok": {"events": [2, 1]}})
        with tempfile.TemporaryDirectory() as tmp, patch.object(t, "batch", batch):
            args = t.options(["--direction", "vpv", "--index", "17", "--failures", tmp])
            with self.assertRaisesRegex(SystemExit, "complete results differ"):
                t.campaign(args, "vpv", lambda r, i: ("canary", {"blocks": [1]}, None))
            path, = Path(tmp).glob("*.json")
            record = json.loads(path.read_text())
            self.assertEqual(record["artifact"], artifact)
            self.assertNotEqual(record["first"], record["second"])
            self.assertIn("--index 17", record["replay"])


if __name__ == "__main__":
    unittest.main()
