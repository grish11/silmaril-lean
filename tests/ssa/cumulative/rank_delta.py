"""Recover the commands needing new owners from the two compiler DAGs."""

from collections import defaultdict
from hashlib import sha256
import json

from split_edition import require

CHILDREN = {
    "app": ("f", "x"), "pi": ("domain", "body"), "lam": ("domain", "body"),
    "proj": ("arg",), "letE": ("domain", "value", "body"),
    "const": (), "var": (), "sort": (), "lit": (),
}


def read(path, owner, bits):
    # Local node indices change across exports. Replace them by child digests.
    # A bit denotes a reference to a candidate owner in a type, value or rule.
    hashes, refs = [], []
    decls, uses = defaultdict(list), defaultdict(int)
    with path.open() as f:
        for line in f:
            item = json.loads(line)
            if "node" in item:
                tag, fields = next(iter(item["node"]["expr"].items()))
                name = fields.get("n")
                used = bits.get(owner.get(name, name), 0) if tag in ("const", "proj") else 0
                for key in CHILDREN[tag]:
                    i = fields[key]
                    used |= refs[i]
                    fields[key] = hashes[i]
                hashes.append(sha256(repr((tag, fields)).encode()).digest())
                refs.append(used)
            elif "decl" in item:
                d = item["decl"]["data"]
                n = d["name"]
                roots = [d["sig"], *d["reductions"]]
                if d["value"] is not None:
                    roots.append(d["value"])
                decls[n].append((d["kind"], d["levels"], [hashes[i] for i in roots]))
                for i in roots:
                    uses[owner.get(n, n)] |= refs[i]
    return decls, uses


def check(before, after, commands, generated, withdrawn):
    bits = {r[1]: 1 << i for i, r in enumerate(commands)}
    parents = {r[1] for r in commands if r[3] in ("inductive", "structure")}
    owner = {n: next(p for p in parents if n.startswith(p + ".")) for n, _ in generated}
    old, _ = read(before, owner, bits)
    new, uses = read(after, owner, bits)
    require(old.keys() - new.keys() == withdrawn, "Unexpected retired declarations")
    added = new.keys() - old.keys() - owner.keys()
    require(added == {r[1] for r in commands if r[-1] == "-"}, "Different new commands")
    direct = {owner.get(n, n) for n in new if new[n] != old.get(n)}
    require(len(direct) == 716, "Different direct changes")
    needed = direct
    while True:
        require(needed <= bits.keys(), "Missing owners for " + repr(sorted(needed - bits.keys())))
        mask = sum(bits[n] for n in needed)
        more = {n for n, refs in uses.items() if refs & mask} - needed
        if not more:
            break
        needed = needed | more
    require(needed == bits.keys(), "Extraneous new owners")
    print(f"{len(added)} additions, {len(direct - added)} direct changes, "
          f"{len(needed - direct)} dependent commands.")
