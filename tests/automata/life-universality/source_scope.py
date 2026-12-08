"""Recognize Lake registrations that leave the cold Life build inputs intact."""

import json
import os
import re
import subprocess
import sys
import tomllib


def git(*args: str, input: bytes | None = None) -> bytes:
    return subprocess.run(["git", *args], input=input, capture_output=True, check=True).stdout


def only_adds_standalone_exes(before: str, after: str) -> bool:
    # Elide only literal, three-field additions. Check the parsed tables as well so
    # a similar-looking block inside a TOML string cannot affect the comparison.
    block = re.compile(
        r'^(?:#[^\n]*\n)?\[\[lean_exe\]\]\nname = "([a-z][a-z0-9-]*)"\n'
        r'root = "([A-Z][a-zA-Z0-9]*)"\nsrcDir = "(tools/[a-z][a-z0-9-]*)"\n\n',
        re.MULTILINE,
    )
    old_config = tomllib.loads(before)
    new_config = tomllib.loads(after)
    old_text = json.dumps(old_config, ensure_ascii=False)
    added: list[dict[str, str]] = []

    def remove_new_exe(match: re.Match[str]) -> str:
        name, root, src_dir = match.groups()
        if name in old_text or root in old_text:
            return match[0]
        added.append({"name": name, "root": root, "srcDir": src_dir})
        return ""

    if block.sub(remove_new_exe, after) != before or not added:
        return False
    new_exes = new_config.pop("lean_exe", [])
    old_exes = old_config.pop("lean_exe", [])
    return (
        new_config == old_config
        and [exe for exe in new_exes if exe not in added] == old_exes
        and [exe for exe in new_exes if exe in added] == added
    )


def added_library_globs(before: str, after: str) -> set[str]:
    old_config = tomllib.loads(before)
    new_config = tomllib.loads(after)
    old_libraries = old_config.get("lean_lib", [])
    new_libraries = new_config.get("lean_lib", [])
    # This lane covers the ordinary Silmaril library, whose build of a named
    # module has no library-wide facets or build hooks.
    if {"extraDepTargets", "precompileModules", "plugins", "dynlibs"} & old_config.keys():
        return set()
    if not old_libraries or old_libraries[0].get("name") != "Silmaril":
        return set()
    old_lib = old_libraries[0]
    if set(old_lib) != {"name", "roots", "globs"} or not new_libraries:
        return set()
    old_globs = old_lib.pop("globs")
    new_globs = new_libraries[0].pop("globs", None)
    if json.dumps(old_config, sort_keys=True) != json.dumps(new_config, sort_keys=True):
        return set()
    if not isinstance(old_globs, list) or not isinstance(new_globs, list):
        return set()
    if not all(isinstance(glob, str) for glob in old_globs + new_globs):
        return set()
    added = set(new_globs).difference(old_globs)
    if len(new_globs) != len(old_globs) + len(added):
        return set()
    if [glob for glob in new_globs if glob not in added] != old_globs:
        return set()
    if not all(re.fullmatch(r"Silmaril\.(?:Proofs\.)?[A-Z][a-zA-Z0-9]*\.\+", glob) for glob in added):
        return set()
    return {glob.removesuffix("+") for glob in added}


def life_imports(target: str) -> list[str]:
    result = subprocess.run(
        ["lake", "query", "--no-build", "--no-cache", "--wfail", "--json", f"{target}:transImports"],
        capture_output=True, check=True,
    )
    imports = json.loads(result.stdout)
    if (
        not isinstance(imports, list)
        or not all(isinstance(name, str) and name for name in imports)
        or "LeanTheory.Theory.Life.Computation" not in imports
    ):
        raise ValueError("unexpected Lake Life import graph")
    return imports


def proof_scope(base: str, target: str) -> str:
    # Compare the actual test merge to its base parent. Unknown input runs the cold check.
    if (
        not re.fullmatch(r"[0-9a-f]{40}", base)
        or git("rev-parse", "HEAD^1").strip().decode() != base
    ):
        return ""
    if os.path.lexists("lakefile.lean") or os.path.lexists("tools"):
        return ""
    if git("config", "--bool", "core.sparseCheckout").strip() != b"true":
        return ""

    changed = git("diff", "--name-only", "--no-renames", "-z", base, "HEAD", "--")
    if b".github/workflows/life-universality.yml" in changed.split(b"\0"):
        return ""
    in_checkout = set(git("sparse-checkout", "check-rules", "-z", input=changed).rstrip(b"\0").split(b"\0"))
    # The proof workflow invokes Lake and the audit directly. The Makefile and
    # the region layout rules are inputs to aggregate CI.
    ancillary = {b"Makefile", b"regions.toml"}
    if in_checkout - ancillary != {b"lakefile.toml"}:
        return ""

    before = git("show", f"{base}:lakefile.toml").decode()
    after = git("show", "HEAD:lakefile.toml").decode()
    if os.path.islink("lakefile.toml") or tomllib.loads(before).get("srcDir", ".") != ".":
        return ""
    if b"regions.toml" not in in_checkout and only_adds_standalone_exes(before, after):
        return "standalone_exes"

    added = added_library_globs(before, after)
    if added:
        # Lake resolves and parses the imports from source without elaborating
        # proofs. An additive glob can only change a module's resolution if it
        # matches that module's name. Include the explicit target as well.
        imports = [target.removeprefix("+"), *life_imports(target)]
        if not any(name.startswith(prefix) for name in imports for prefix in added):
            return "library_globs"
    return ""


if __name__ == "__main__":
    try:
        scope = proof_scope(sys.argv[1], sys.argv[2])
        if scope:
            print(scope)
        sys.exit(0 if scope else 1)
    except (OSError, ValueError, TypeError, AttributeError, IndexError, subprocess.CalledProcessError) as exc:
        print(f"Life source scope could not be determined ({exc}); running full check.", file=sys.stderr)
        sys.exit(1)
