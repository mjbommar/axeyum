"""Inventory Cargo build targets and selected solver dependency graphs."""
import hashlib
import json
from pathlib import Path
import subprocess
import tomllib


def command(*args):
    return subprocess.check_output(args, text=True)


def package_graph(package, target, *features):
    output = command(
        "cargo", "tree", "--locked", "--offline", "-p", package, "--target", target,
        "-e", "normal,build", "--prefix", "none", "--format", "{p}", *features,
    )
    return sorted({line.partition(" (")[0] for line in output.splitlines()})


def main():
    base = Path.cwd()
    metadata = json.loads(command("cargo", "metadata", "--locked", "--offline", "--no-deps",
                                  "--format-version", "1"))
    members = set(metadata["workspace_members"])
    packages = []
    for package in metadata["packages"]:
        if package["id"] not in members:
            continue
        targets = [
            {
                "name": target["name"],
                "path": str(Path(target["src_path"]).relative_to(base)),
                "kind": target["kind"],
                "required_features": target.get("required-features", []),
            }
            for target in package["targets"]
        ]
        packages.append({
            "name": package["name"],
            "manifest": str(Path(package["manifest_path"]).relative_to(base)),
            "features": package["features"],
            "targets": sorted(targets, key=lambda target: (target["path"], target["name"])),
        })
    if len(packages) != len(members):
        raise ValueError("incomplete workspace metadata")
    workspace_manifests = {package["manifest"] for package in packages}
    manifests = command(
        "git", "ls-files", "--cached", "--others", "--exclude-standard", "-z", "--", "*Cargo.toml"
    ).split("\0")[:-1]
    standalone = {}
    for name in sorted(set(manifests) - workspace_manifests - {"Cargo.toml"}):
        doc = tomllib.loads(Path(name).read_text())
        if not {"package", "workspace"} <= doc.keys():
            raise ValueError(f"unexpected manifest outside workspace: {name}")
        standalone[name] = doc["package"]["name"]
    native = "x86_64-unknown-linux-gnu"
    profiles = {
        "native_solver_default": package_graph("axeyum-solver", native),
        "native_solver_full": package_graph(
            "axeyum-solver", native, "--no-default-features", "--features", "full"
        ),
        "native_solver_all_features": package_graph("axeyum-solver", native, "--all-features"),
        "wasm_binding_default": package_graph("axeyum-wasm", "wasm32-unknown-unknown"),
        "python_binding_default": package_graph("axeyum-py", native),
    }
    print(json.dumps({
        "revision": command("git", "rev-parse", "HEAD").strip(),
        "cargo": command("cargo", "--version").strip(),
        "lock_sha256": hashlib.sha256(Path("Cargo.lock").read_bytes()).hexdigest(),
        "packages": sorted(packages, key=lambda package: package["name"]),
        "standalone": standalone,
        "profiles": profiles,
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
