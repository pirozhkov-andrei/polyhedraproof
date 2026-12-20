#!/usr/bin/env python3
"""Generate the case-list certificate (paper thm:59; keys in K12/Cases/Oriented.lean).

Runs the C search `gen_cases.c` (compiled on the fly), reads its tree, computes the
isomorphism witness of every leaf against the 59 maps of `K12/Encode/Data59.lean`, cuts the
tree into shards and writes

  lean/K12/Compute/Cases/ShardNNN.lean   one `decide +kernel` theorem per shard
  lean/K12/Compute/Cases/Top.lean        the tree above the shards, and `shardOk`
  lean/K12/Compute/Cases/All.lean        imports every shard (for `lake build`)

The checker (`K12/Compute/Cases/Checker.lean`) recomputes all states, validity tests and
keys; the certificate only chooses the branching pairs and the pruning flags, and supplies the
witnesses.  Usage (from the repository root):

  python3 lean/scripts/gen_cases.py [--limit 2500] [--min 50] [--check]

With --check nothing is written: the files are generated in a temporary directory and compared
byte for byte with the committed ones (exit status 1 on a difference). The generator is not
trusted; the kernel checks whatever it produces.
"""

from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.dirname(HERE)
OUT = os.path.join(LEAN, "K12", "Compute", "Cases")
FUEL = 40
N = 12

sys.setrecursionlimit(10000)


# -- the search ---------------------------------------------------------------------------


def run_search() -> list[str]:
    with tempfile.TemporaryDirectory() as tmp:
        exe = os.path.join(tmp, "gen_cases")
        subprocess.run(["cc", "-O2", "-o", exe, os.path.join(HERE, "gen_cases.c")], check=True)
        res = subprocess.run([exe], check=True, capture_output=True, text=True)
    sys.stderr.write(res.stderr)
    return res.stdout.split()


class Node:
    __slots__ = ("f", "kids", "kind", "leaf", "p", "shard", "size", "state")

    def __init__(self, kind: str) -> None:
        self.kind = kind
        self.p = 0
        self.kids: list[tuple[int, Node]] = []
        self.f = 0
        self.size = 1
        self.state = 0
        self.leaf: tuple[int, list[int], list[int]] | None = None
        self.shard = -1


def parse(tokens: list[str]) -> Node:
    pos = 0

    def node() -> Node:
        nonlocal pos
        kind = tokens[pos]
        pos += 1
        nd = Node(kind)
        if kind == "B":
            nd.p = int(tokens[pos])
            m = int(tokens[pos + 1])
            pos += 2
            for _ in range(m):
                c = int(tokens[pos])
                pos += 1
                kid = node()
                nd.kids.append((c, kid))
                nd.size += kid.size
        elif kind == "P":
            nd.f = int(tokens[pos])
            pos += 1
        elif kind != "L":
            raise ValueError(kind)
        return nd

    root = node()
    assert pos == len(tokens)
    return root


# -- the packed table, exactly as in Checker.lean ------------------------------------------


def idx(d: int, v: int, x: int) -> int:
    return 144 * d + 12 * v + x


def get(t: int, i: int) -> int:
    return (t >> (4 * i)) & 15


def put(t: int, i: int, w: int) -> int:
    return t | (w << (4 * i))


def place1(t: int, v: int, p: int, q: int) -> int:
    return put(put(t, idx(0, v, p), q + 1), idx(1, v, q), p + 1)


def place(t: int, a: int, b: int, c: int) -> int:
    return place1(place1(place1(t, a, b, c), b, c, a), c, a, b)


def init_state() -> int:
    t = 0
    for k in range(9, -1, -1):
        t = place(t, 0, k + 1, k + 2)
    return place(t, 0, 11, 1)


# -- the 59 maps and the witnesses ----------------------------------------------------------


def read_maps59() -> list[set[frozenset[int]]]:
    with open(os.path.join(LEAN, "K12", "Encode", "Data59.lean"), encoding="utf-8") as fh:
        text = fh.read()
    maps = []
    for block in re.findall(r"triples :=\s*\[(.*?)\]", text, re.S):
        tris = re.findall(r"\((\d+), (\d+), (\d+)\)", block)
        maps.append({frozenset(int(x) - 1 for x in t) for t in tris})
    assert len(maps) == 59 and all(len(m) == 44 for m in maps)
    return maps


def link_cycle(m: set[frozenset[int]], v: int) -> list[int]:
    nb: dict[int, list[int]] = {u: [] for u in range(N) if u != v}
    for t in m:
        if v in t:
            a, b = sorted(t - {v})
            nb[a].append(b)
            nb[b].append(a)
    cyc = [min(nb), nb[min(nb)][0]]
    while len(cyc) < N - 1:
        cyc.append(next(x for x in nb[cyc[-1]] if x != cyc[-2]))
    return cyc


def framings(maps: list[set[frozenset[int]]]) -> dict[frozenset, tuple[int, list[int]]]:
    """frozenset of framed triples -> (k, rho) with rho(map k) = framed triples."""
    table: dict[frozenset, tuple[int, list[int]]] = {}
    for k, m in enumerate(maps):
        for v in range(N):
            cyc = link_cycle(m, v)
            for r in range(N - 1):
                for d in (1, -1):
                    rho = [0] * N
                    for off in range(N - 1):
                        rho[cyc[(r + d * off) % (N - 1)]] = off + 1
                    img = frozenset(frozenset(rho[x] for x in t) for t in m)
                    table.setdefault(img, (k, rho))
    return table


def leaf_triples(t: int) -> frozenset:
    out = set()
    for a in range(N):
        for b in range(N):
            if a != b:
                c = get(t, idx(0, a, b)) - 1
                assert c >= 0
                out.add(frozenset((a, b, c)))
    return frozenset(out)


# -- annotate, shard, emit ------------------------------------------------------------------


def annotate(root: Node, table: dict) -> None:
    stack = [(root, init_state())]
    while stack:
        nd, t = stack.pop()
        nd.state = t
        if nd.kind == "B":
            a, b = divmod(nd.p, 12)
            for c, kid in nd.kids:
                stack.append((kid, place(t, a, b, c)))
        elif nd.kind == "L":
            k, rho = table[leaf_triples(t)]
            # p : leaf label -> map label is rho^-1; pinv = rho
            p = [0] * N
            for x in range(N):
                p[rho[x]] = x
            nd.leaf = (k, p, rho)


def cut(root: Node, limit: int, minimum: int) -> list[Node]:
    shards: list[Node] = []

    def go(nd: Node) -> None:
        if nd.size <= limit:
            if nd.size >= minimum and nd is not root:
                nd.shard = len(shards)
                shards.append(nd)
            return
        for _, kid in nd.kids:
            go(kid)

    go(root)
    return shards


def render(nd: Node, top: bool) -> str:
    """The `Cert` term of a subtree; in the top tree, shard roots become `D j`."""
    if top and nd.shard >= 0:
        return f"(D {nd.shard})"
    if nd.kind == "B":
        return f"(B {nd.p} [" + ", ".join(render(k, top) for _, k in nd.kids) + "])"
    if nd.kind == "P":
        return f"(P {nd.f})"
    assert nd.leaf is not None
    k, p, pinv = nd.leaf
    return f"(L {k} {p} {pinv})"


HEADER = "-- Generated by lean/scripts/gen_cases.py; do not edit.\n"


def pack(shards: list[Node], limit: int) -> list[list[int]]:
    """Group consecutive shards into modules of at most `limit` nodes."""
    mods: list[list[int]] = []
    size = limit + 1
    for j, nd in enumerate(shards):
        if size + nd.size > limit:
            mods.append([])
            size = 0
        mods[-1].append(j)
        size += nd.size
    return mods


GENERATED = re.compile(r"Shard\d+\.lean|All\.lean|Top\.lean")


def generated(out: str) -> list[str]:
    return sorted(n for n in os.listdir(out) if GENERATED.fullmatch(n))


def same_bytes(a: str, b: str) -> bool:
    if not os.path.isfile(b):
        return False
    with open(a, "rb") as fa, open(b, "rb") as fb:
        return fa.read() == fb.read()


def emit(root: Node, shards: list[Node], limit: int, out: str = OUT) -> None:
    os.makedirs(out, exist_ok=True)
    for name in os.listdir(out):
        if re.fullmatch(r"Shard\d+\.lean", name):
            os.remove(os.path.join(out, name))
    mods = pack(shards, limit)
    for mi, js in enumerate(mods):
        with open(os.path.join(out, f"Shard{mi:03d}.lean"), "w", encoding="utf-8") as fh:
            fh.write(HEADER)
            fh.write("import K12.Compute.Cases.Checker\n\n")
            fh.write(
                f"/-! Shards {js[0]}–{js[-1]} of the case-list certificate "  # noqa: RUF001
                f"({sum(shards[j].size for j in js)} nodes). -/\n\n"
            )
            fh.write("namespace K12.Cases.Shards\n\nopen K12.Cases Cert\n\n")
            for j in js:
                nd = shards[j]
                fh.write(f"def st{j:03d} : Nat := {nd.state}\n\n")
                fh.write(f"def cert{j:03d} : Cert :=\n  {render(nd, False)}\n\n")
                fh.write(
                    f"theorem ok{j:03d} : check noShards {FUEL} st{j:03d} cert{j:03d} = true "
                    ":= by\n"
                    "  decide +kernel\n\n"
                )
            fh.write("end K12.Cases.Shards\n")
    ns = len(shards)
    with open(os.path.join(out, "All.lean"), "w", encoding="utf-8") as fh:
        fh.write(HEADER)
        for mi in range(len(mods)):
            fh.write(f"import K12.Compute.Cases.Shard{mi:03d}\n")
    top_size = sum(1 for _ in walk_top(root))
    with open(os.path.join(out, "Top.lean"), "w", encoding="utf-8") as fh:
        fh.write(HEADER)
        fh.write("import K12.Compute.Cases.All\n\n")
        fh.write(
            "/-!\n# The case-list certificate: the tree above the shards\n\n"
            f"{ns} shards (`ShardNNN.lean`), {root.size} nodes in all; the top tree has "
            f"{top_size} nodes.\n-/\n\n"
        )
        fh.write("namespace K12.Cases.Shards\n\nopen K12.Cases Cert\n\n")
        fh.write(f"def numShards : Nat := {ns}\n\n")
        fh.write("/-- The tables at the roots of the shards. -/\n")
        fh.write(
            "def shardStates : List Nat :=\n  ["
            + ",\n   ".join(f"st{j:03d}" for j in range(ns))
            + "]\n\n"
        )
        fh.write("/-- Delegation: shard `j` is responsible for the table `t`. -/\n")
        fh.write("def topSh (j t : Nat) : Bool := j < numShards && shardStates.getD j 0 == t\n\n")
        fh.write(f"def topCert : Cert :=\n  {render(root, True)}\n\n")
        fh.write(
            f"theorem topOk : check topSh {FUEL} init topCert = true := by\n  decide +kernel\n\n"
        )
        fh.write(
            "theorem shardOk : ∀ j, j < numShards →\n"
            f"    ∃ c, check noShards {FUEL} (shardStates.getD j 0) c = true\n"
        )
        for j in range(ns):
            fh.write(f"  | {j}, _ => ⟨cert{j:03d}, ok{j:03d}⟩\n")
        fh.write(f"  | _ + {ns}, h => absurd h (by unfold numShards; omega)\n\n")
        fh.write("end K12.Cases.Shards\n")


def walk_top(nd: Node):
    yield nd
    if nd.shard < 0 and nd.kind == "B":
        for _, kid in nd.kids:
            yield from walk_top(kid)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--limit", type=int, default=2500)
    ap.add_argument("--min", type=int, default=50)
    ap.add_argument("--stats", action="store_true", help="print the sharding only")
    ap.add_argument(
        "--check",
        action="store_true",
        help="compare with the committed files instead of writing them",
    )
    args = ap.parse_args()
    root = parse(run_search())
    shards = cut(root, args.limit, args.min)
    top = sum(1 for _ in walk_top(root))
    print(
        f"nodes {root.size}, shards {len(shards)}, "
        f"largest {max(s.size for s in shards)}, top tree {top}",
        file=sys.stderr,
    )
    if args.stats:
        return
    annotate(root, framings(read_maps59()))
    if not args.check:
        emit(root, shards, args.limit)
        return
    with tempfile.TemporaryDirectory() as tmp:
        emit(root, shards, args.limit, tmp)
        names = generated(tmp)
        differ = [n for n in names if not same_bytes(os.path.join(tmp, n), os.path.join(OUT, n))]
        extra = sorted(set(generated(OUT)) - set(names))
    if differ or extra:
        print(
            f"gen_cases --check: {len(differ)} files differ, {len(extra)} extra: "
            f"{(differ + extra)[:5]}",
            file=sys.stderr,
        )
        sys.exit(1)
    print(
        f"gen_cases --check: the {len(names)} generated files of K12/Compute/Cases are "
        "reproduced byte for byte",
        file=sys.stderr,
    )


if __name__ == "__main__":
    main()
