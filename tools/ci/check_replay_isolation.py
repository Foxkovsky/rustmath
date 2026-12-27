"""Build the current checker in a temporary workspace containing no other local crate."""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import tomllib

from check_layers import ROOT, trusted_closure


def identities(lock):
    keys, errors = trusted_closure(lock)
    if errors:
        raise ValueError("\n".join(errors))
    return {(p["name"], p["version"], p.get("checksum"))
            for p in lock["package"]
            if p["name"] in keys or p["name"] + " " + p["version"] in keys}


def check(directory):
    source = ROOT / "crates/math-cert"
    for path in source.rglob("*"):
        if path.is_symlink():
            raise ValueError(f"source link in checker {path}")
    shutil.copytree(source, directory / "crates/math-cert")
    manifest = (ROOT / "Cargo.toml").read_text()
    shared = manifest[manifest.index("[workspace.package]"):]
    (directory / "Cargo.toml").write_text(
        '[workspace]\nmembers = ["crates/math-cert"]\nresolver = "2"\n\n' + shared
    )
    lock = directory / "Cargo.lock"
    shutil.copyfile(ROOT / "Cargo.lock", lock)
    before = identities(tomllib.loads(lock.read_text()))
    env = dict(os.environ, CARGO_TARGET_DIR=str(directory / "target"), CARGO_NET_OFFLINE="true")
    # Cargo prunes unrelated workspace packages and disambiguation suffixes.
    # Require exactly the same package versions and registry checksums.
    subprocess.run(["cargo", "tree", "--offline", "--edges", "normal,build,dev"],
                   cwd=directory, env=env, check=True)
    after = identities(tomllib.loads(lock.read_text()))
    if before != after:
        raise ValueError(f"standalone package set changed {before ^ after}")
    subprocess.run(["cargo", "test", "--offline", "--locked", "--all-targets"],
                   cwd=directory, env=env, check=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="rustmath-replay-") as root:
        check(Path(root))
