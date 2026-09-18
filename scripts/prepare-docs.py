"""Discard stale generated documentation while retaining routine build caches.

Verso does not remove old chapter pages, so its rendered output is always reset.
doc-gen4 keeps per-module HTML and declaration data, including data for deleted
modules. Reset those outputs when a source disappears or build configuration
changes. Ordinary source edits and additions retain the API cache: Lake already
rebuilds their affected modules. Compiled Lean files and tool binaries are kept.

Run after the documentation source check has fetched its pinned dependencies,
but before either documentation generator starts.
"""

import hashlib
import json
import os
from pathlib import Path
import shutil


ROOT = Path(__file__).resolve().parent.parent
BUILD = ROOT / ".lake" / "docbuild"
SNAPSHOT_NAME = "api-source-inventory.json"
SNAPSHOT = BUILD / SNAPSHOT_NAME
FORMAT = 1
CORE_COMPONENTS = ("Init", "Std", "Lake", "Lean")
CONFIGURATION_FILES = (
    "lean-toolchain",
    "lakefile.toml",
    "lakefile.lean",
    "lake-manifest.json",
    "docbuild/lean-toolchain",
    "docbuild/lakefile.toml",
    "docbuild/lakefile.lean",
    "docbuild/lake-manifest.json",
)


def source_paths(directory, *, first_party=False):
    """Read names, not contents; unchanged module inventories preserve the cache."""
    if not directory.is_dir():
        raise SystemExit(
            f"Missing dependency directory: {directory}; run just docs-test first."
        )
    for current, directories, files in os.walk(directory):
        directories[:] = [
            name for name in directories
            if name not in (".git", ".lake")
            and not (first_party and Path(current) == directory and name == "docbuild")
        ]
        for name in files:
            if name.endswith(".lean"):
                yield (Path(current) / name).relative_to(directory).as_posix()


def inventory(root=ROOT):
    """Return the current source/configuration inventory without changing files."""
    root = Path(root).resolve()
    docs = root / "docbuild"
    manifest = json.loads((docs / "lake-manifest.json").read_text(encoding="utf-8"))
    package_directory = docs / manifest["packagesDir"]
    sources = {f"project/{name}" for name in source_paths(root, first_party=True)}

    for package in manifest["packages"]:
        name = package["name"]
        # Lean's manifest quotes identifiers such as «doc-gen4».
        if name.startswith("«") and name.endswith("»"):
            name = name[1:-1]
        if package["type"] == "path":
            directory = (docs / package["dir"]).resolve()
            if directory == root:
                continue
        elif package["type"] == "git":
            directory = (package_directory / name).resolve()
        else:
            raise SystemExit(f"Unsupported dependency kind: {package['type']}")
        sources.update(f"package/{name}/{source}" for source in source_paths(directory))

    configuration = {}
    for name in CONFIGURATION_FILES:
        path = root / name
        configuration[name] = (
            hashlib.sha256(path.read_bytes()).hexdigest() if path.is_file() else None
        )
    return {
        "format": FORMAT,
        "configuration": configuration,
        "sources": sorted(sources),
    }


def previous_inventory(path):
    try:
        state = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None
    if not isinstance(state, dict) or state.get("format") != FORMAT:
        return None
    if not isinstance(state.get("configuration"), dict):
        return None
    sources = state.get("sources")
    if not isinstance(sources, list) or not all(isinstance(name, str) for name in sources):
        return None
    return state


def prepare(root=ROOT):
    root = Path(root).resolve()
    build = root / ".lake" / "docbuild"
    snapshot = build / SNAPSHOT_NAME
    # Do not traverse a redirected cache when removing generated directories.
    for path in (root / ".lake", build, snapshot):
        if path.is_symlink():
            raise SystemExit(f"Refusing to replace generated data through a symlink: {path}")

    current = inventory(root)
    previous = previous_inventory(snapshot)
    reason = None
    if previous is None:
        reason = "no trustworthy previous source inventory"
    elif previous["configuration"] != current["configuration"]:
        reason = "toolchain, dependencies, or Lake configuration changed"
    else:
        removed = set(previous["sources"]) - set(current["sources"])
        if removed:
            reason = f"{len(removed)} source path(s) removed or renamed"

    targets = [build / "tutorials"]
    if reason:
        targets.extend((build / "doc", build / "doc-data"))
        # doc-gen4's core cache is keyed by these manifests. Removing only the
        # HTML/data would leave the manifests pointing to files that no longer exist.
        targets.extend(
            build / f"{component}-manifest.json{suffix}"
            for component in CORE_COMPONENTS
            for suffix in ("", ".hash", ".trace")
        )
    for path in targets:
        if path.is_symlink():
            raise SystemExit(f"Refusing to replace a generated symlink: {path}")
    for path in targets:
        if path.is_dir():
            shutil.rmtree(path)
        elif path.exists():
            path.unlink()

    build.mkdir(parents=True, exist_ok=True)
    snapshot.write_text(json.dumps(current, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    if reason:
        print(f"Reset generated API output: {reason}.")
    else:
        print("Retained generated API cache; source inventory is compatible.")
    print("Prepared a clean tutorial output directory.")


if __name__ == "__main__":
    prepare()
