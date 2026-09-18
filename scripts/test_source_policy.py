"""Regression cases for proof constructs that can escape an environment audit."""

import unittest
from pathlib import Path
import os
import shutil
import subprocess
import tempfile

from source_policy import violations


class SourcePolicyTests(unittest.TestCase):
    def rejected(self, source, token):
        self.assertIn(token, [v[1] for v in violations(source)])

    def test_native_spellings_and_direct_references(self):
        for declaration in ("example", "theorem checked"):
            for proof, token in (
                ("native_decide", "native_decide"),
                ("decide +native", "native"),
                ("decide + /- split spelling -/ native", "native"),
                ("exact Lean.ofReduceBool true true rfl", "ofReduceBool"),
                ("exact Lean.trustCompiler", "trustCompiler"),
                ("exact Lean.«trustCompiler»", "trustCompiler"),
            ):
                with self.subTest(declaration=declaration, proof=proof):
                    self.rejected(f"{declaration} : True := by {proof}", token)

    def test_anonymous_proofs_are_not_silently_dropped(self):
        self.rejected("example : True := by trivial", "example")
        self.assertEqual(list(violations("theorem checked : True := by trivial")), [])

    def test_comments_docstrings_and_literals_are_allowed(self):
        text = '''-- sorry axiom example native_decide
/- outer /- nested sorry -/ axiom -/
/-- No axiom is introduced; sorry is forbidden in code. -/
def text := "example \\\" sorry native_decide Lean.trustCompiler"
def raw := r##"axiom \" sorry"##
def character := '"'
theorem checked : 1 = 1 := rfl
'''
        self.assertEqual(list(violations(text)), [])

    def test_comments_do_not_hide_following_code(self):
        self.rejected("/- comment /- nested -/ -/ axiom hidden : False", "axiom")
        self.rejected('-- "string"\n theorem checked : True := by sorry', "sorry")

    def test_zero_hash_raw_strings_do_not_hide_following_code(self):
        # Unlike an ordinary string, a raw string's final backslash does not
        # escape its closing quote. Lean also permits zero hash delimiters.
        prefix = 'def trailingSlash := r"\\"\n'
        self.assertEqual(list(violations(prefix)), [])
        for declaration in ("example", "theorem checked"):
            self.rejected(prefix + f"{declaration} : True := by decide +native\n", "native")

    def test_runtime_implementation_overrides_are_rejected(self):
        self.rejected('@[extern "function"] opaque external : Nat', "extern")
        self.rejected("@[implemented_by other] def original := 1", "implemented_by")

    def test_verso_prose_is_allowed_but_checked_code_is_scanned(self):
        prefix = '#doc (Manual) "Introduction" =>\nAn `example` can use `sorry`.\n'
        self.assertEqual(list(violations(prefix)), [])
        self.rejected(prefix + "```lean\nexample : True := by trivial\n```\n", "example")
        self.rejected(prefix + "```lean\ntheorem bad : True := by decide +native\n```\n", "native")
        self.rejected(prefix + '{lean}`Lean.trustCompiler`\n', "trustCompiler")
        self.assertEqual(list(violations(prefix + "```leanOutput output\nexample sorry\n```\n")), [])

    def test_verso_must_retain_proofs(self):
        prefix = '#doc (Manual) "Introduction" =>\n'
        for flags in ("-keep", "+error"):
            self.rejected(prefix + f"```lean {flags}\ntheorem checked : True := by trivial\n```\n", "discarded_verso_proof")

    def test_verso_checked_terms_and_multiline_code(self):
        prefix = '#doc (Manual) "Introduction" =>\n'
        for body in (
            '```leanTerm (type := "True")\nby decide +native\n```\n',
            '{lean}`(show True from by\n  decide +native)`\n',
            '{lean}``(show True from by let _ := `Nat; decide +native)``\n',
            '{ lean }[`(show True from by decide +native)`]\n',
        ):
            with self.subTest(body=body):
                self.rejected(prefix + body, "native")

    def test_verso_role_spelling_in_literal_prose_is_allowed(self):
        prefix = '#doc (Manual) "Introduction" =>\n'
        for body in (
            'The literal syntax is ``{lean}`sorry` ``.\n',
            'Escaped braces: \\{lean\\}`sorry`.\n',
            '```leanOutput output\n{lean}`sorry`\n```\n',
        ):
            with self.subTest(body=body):
                self.assertEqual(list(violations(prefix + body)), [])

    def test_gate_rejects_before_invoking_lake(self):
        # Exercise the real shell gate, not just the lexer helper. The fake Lake
        # command records whether an invalid source reached build or audit.
        scripts = Path(__file__).resolve().parent
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / "scripts").mkdir()
            (root / "Tests").mkdir()
            (root / "bin").mkdir()
            for name in ("check.sh", "source_policy.py"):
                shutil.copyfile(scripts / name, root / "scripts" / name)
            (root / "Tests/All.lean").write_text("import Probe\n")
            marker = root / "lake-was-called"
            lake = root / "bin/lake"
            lake.write_text('#!/bin/sh\ntouch "$LAKE_MARKER"\n')
            lake.chmod(0o755)
            env = dict(os.environ, PATH=str(root / "bin") + os.pathsep + os.environ["PATH"], LAKE_MARKER=str(marker))
            for prefix in ("", 'def trailingSlash := r"\\"\n'):
                for declaration in ("example", "theorem checked"):
                    for proof in ("native_decide", "decide +native", "exact Lean.ofReduceBool true true rfl", "exact Lean.trustCompiler"):
                        with self.subTest(prefix=prefix, declaration=declaration, proof=proof):
                            (root / "Probe.lean").write_text(prefix + f"{declaration} : True := by {proof}\n")
                            result = subprocess.run(["bash", "scripts/check.sh"], cwd=root, env=env, capture_output=True, text=True)
                            self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
                            self.assertIn("forbidden", result.stderr)
                            self.assertFalse(marker.exists())


if __name__ == "__main__":
    unittest.main()
