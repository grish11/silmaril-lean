#!/usr/bin/env python3
"""Reject structural and provenance mutations of the pinned closure graph."""

from copy import deepcopy
from pathlib import Path
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools/acl2-x86isa"))
from check_closure_dependencies import FIXTURE, analyse, check, context, encode, read_graph
from check_dependencies import CORPUS, RUN_SOURCE
from check_frontier_dependencies import AUDIT, SOURCE


def reject(action, diagnostic):
    try:
        action()
    except ValueError as error:
        assert diagnostic in str(error), str(error)
    else:
        raise AssertionError(f"mutation accepted, expected {diagnostic}")


def check_repeated_reads(data):
    read_graph(data)["declarations"].clear()
    assert encode(read_graph(data)) == data

    # Keep the graph and paths unchanged while replacing each supporting input.
    read_bytes = Path.read_bytes
    for target, diagnostic in [
        (CORPUS / "manifest.json", "step manifest differs"),
        (CORPUS / "step-body.json", "step body differs"),
        (RUN_SOURCE, "X86-RUN evidence changed"),
        (AUDIT, "frontier audit differs"),
    ]:
        def changed(path):
            return read_bytes(path) + (b" " if path == target else b"")

        with patch.object(Path, "read_bytes", changed):
            reject(lambda: read_graph(data), diagnostic)
    with patch.object(Path, "read_text", return_value=SOURCE.read_text(encoding="utf-8") + " "):
        reject(lambda: read_graph(data), "canonical step source differs")


def main():
    evidence = context()
    data = FIXTURE.read_bytes()
    check_repeated_reads(data)
    original = read_graph(data)
    assert encode(original) == data
    indices = {tuple(row["id"][1:]): i for i, row in enumerate(original["declarations"])}
    table = original["declarations"]
    first_root = indices[tuple(original["roots"][0][0][1:])]
    constraint = indices["X86ISA", "CPUID-FLAG-FN"]
    owner = indices["X86ISA", "FEATURE-FLAG"]
    edge = next(i for i, (name, _) in enumerate(table[owner]["calls"]) if name == table[constraint]["id"])
    cases = [
        ("root package", ("roots", 0, 0, 1), "ACL2", "wrong closure roots"),
        ("root body hash", ("declarations", first_root, "body_sha256"), "0" * 64, "root metadata disagrees"),
        ("root edge loss", ("declarations", first_root, "calls"), [], "root metadata disagrees"),
        ("invented defining body", ("declarations", constraint, "world"), "definition", "wrong body metadata"),
        ("unresolved edge loss", ("summary", "unresolved_edges"), [], "incorrect closure summary"),
        ("SCC count", ("summary", "scc_counts", "self"), 0, "incorrect closure summary"),
    ]
    for label, path, value, diagnostic in cases:
        modified = deepcopy(original)
        parent = modified
        for part in path[:-1]:
            parent = parent[part]
        assert parent[path[-1]] != value, label
        parent[path[-1]] = value
        reject(lambda: check(modified, *evidence), diagnostic)
        reject(lambda: read_graph(encode(modified)), "differs from the pinned export")
        print(f"Rejected {label}")

    modified = deepcopy(original)
    modified["declarations"][owner]["calls"][edge][1] = 4
    unresolved = analyse(modified["declarations"], modified["roots"])["unresolved_edges"]
    assert {"from": table[owner]["id"], "to": table[constraint]["id"], "call_arity": 4, "world_arity": 5,
            "reasons": ["constrained", "arity-mismatch"]} in unresolved
    reject(lambda: check(modified, *evidence), "incorrect closure summary")
    reject(lambda: read_graph(encode(modified)), "differs from the pinned export")
    print("Detected arity mismatch on the constrained edge")

    modified = deepcopy(original)
    del modified["declarations"][constraint]
    reject(lambda: check(modified, *evidence), "missing declaration")
    reject(lambda: read_graph(encode(modified)), "differs from the pinned export")
    print("Rejected a missing deep target")


if __name__ == "__main__":
    main()
