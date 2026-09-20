#!/usr/bin/env python3
"""Require complete module coverage and reject unchecked first-party Bend code."""
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parent.parent
files = {
    (root / p).resolve()
    for p in subprocess.check_output(
        ["git", "ls-files", "--cached", "--others", "--exclude-standard", "--", "*.bend"],
        cwd=root, text=True,
    ).splitlines()
}
entry = root / "Tests/All.bend"
imports = {
    (entry.parent / p).resolve()
    for p in re.findall(r"^import\s+(\S+\.bend)\s+as\s+\w+\s*$", entry.read_text(), re.M)
}
errors = []
for p in sorted(files - {entry} - imports):
    errors.append(f"{p.relative_to(root)} must be imported directly in Tests/All.bend")
for p in sorted(imports - files):
    errors.append(f"Tests/All.bend imports a missing/untracked source: {p}")
for p in sorted(files):
    # Strings/comments cannot introduce declarations or proof holes.
    source = re.sub(r'"(?:\\.|[^"\\])*"|\x27(?:\\.|[^\x27\\])*\x27|#[^\n]*', "", p.read_text())
    for pattern, message in [
        (r"@unsafe\b", "termination-check bypass"),
        (r"\?\w*", "proof hole"),
        (r"^[ \t]+import\b", "foreign implementation"),
    ]:
        if re.search(pattern, source, re.M):
            errors.append(f"{p.relative_to(root)}: forbidden {message}")
if errors:
    sys.exit("\n".join(errors))
print(f"Source checks passed for {len(files)} Bend modules.")
