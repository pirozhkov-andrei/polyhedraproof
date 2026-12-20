# Lean formalization of Theorem A

This directory is a [Lean 4](https://lean-lang.org) proof of Theorem A of the article
[`paper/faces12-en.tex`](../paper/faces12-en.tex) from Proposition B. Lean's kernel checks the
reduction: a surface as in Theorem A would make one of 59 Boolean formulas satisfiable. This
includes a proof that the list of 59 maps is complete. That the formulas are unsatisfiable is
Proposition B, the result of the SAT computation. Lean does not check it, so it is an explicit
hypothesis of the theorem. A script checks that the formulas in this hypothesis have the SHA-256
hashes of the ones the computation refuted.

Some steps are proved differently from the article, or only in the form Theorem A needs. They are
listed [below](#deviations-from-the-article).

The blueprint [`BLUEPRINT.md`](BLUEPRINT.md) maps the main statements of the reduction to their
Lean names, files and status, and describes how Lean gets from the article's statement to the
intermediate one. This page says what is proved, what it rests on, and how to check it.

## What is proved

The final theorems (`K12/TheoremAArticle.lean`, `K12/TheoremA.lean`), with `PropB` defined in
`K12/Statement.lean`:

```lean
/-- **Proposition B**: the 59 formulas emitted by `Encode.formula` (gauge face 1) are
unsatisfiable. `lean/scripts/check_hashes.sh` checks that they are the formulas of release
v1.0.0. -/
def K12.PropB : Prop := ∀ k : Fin 59, ¬ (Encode.formula (Encode.maps59 k) 1).Satisfiable

theorem K12.theoremA_article (hB : PropB) : ¬ Nonempty PolyhedralSurface12
theorem K12.theoremA (hB : PropB) : ¬ Nonempty Surface12
```

`K12.theoremA_article` is Theorem A in the article's terms. A `PolyhedralSurface12`
(`K12/Defs/Polyhedron.lean`) is twelve closed simple polygonal disks in `ℝ³`, each in a plane and
bounded by a simple closed polygon of that plane with an arbitrary vertex list, such that

- the supporting planes are pairwise distinct (H3);
- the union of the disks is a surface: every point has an open neighbourhood in `ℝ³` whose
  intersection with the union is homeomorphic to `ℝ²` (compactness is then a lemma);
- the intersection of any two disks is a non-degenerate segment that lies on the boundaries of
  both, which is what "a single common edge of both" (H1) implies on either reading of "edge".

Maximality of faces, the regular cell decomposition of the article's Definition 2.1,
connectedness and orientability are not assumed. Every polyhedron as in Theorem A is such a
surface, so the Lean theorem covers all of them. It is not claimed that the Lean definition admits
any others.

`K12.theoremA` gives the corresponding result for `Surface12` (`K12/Defs/Surface.lean`), a form
closer to the article's proof. Vertex lists are minimal, any two closed regions meet in exactly
one common side, and every side is shared with another face. `PolyhedralSurface.toSurfaceN`
turns the first form into the second. As a sanity check of the general definition,
`K12.tetrahedron_polyhedralSurface` gives a `PolyhedralSurface 4`.

Both theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`: no
`sorry`, no other axiom, no `native_decide`. [`AXIOMS.txt`](AXIOMS.txt) records the output of
[`scripts/axioms.lean`](scripts/axioms.lean) for them and for 71 other declarations.

## What it rests on

- **Lean's kernel** (toolchain `leanprover/lean4:v4.37.0-rc2`, [`lean-toolchain`](lean-toolchain))
  and the three axioms above. The kernel includes built-in arithmetic on natural-number literals,
  which `decide +kernel` on the certificate relies on.
- **The definitions in the statement of `theoremA_article`.**
  [`K12/Statement.lean`](K12/Statement.lean) imports the modules that define them and defines
  `PropB`. A reader who checks the meaning of the result reads `K12/Defs/Polyhedron.lean` (or
  `K12/Defs/Surface.lean` for `theoremA`), `K12/Defs/Polygon.lean` and `K12/Defs/Space.lean`,
  with the definitions of [Mathlib](https://github.com/leanprover-community/mathlib4) and
  [Tau Ceti](https://github.com/TauCetiProject/TauCeti) they use (simple polygons, filled
  hulls). [`BLUEPRINT.md`](BLUEPRINT.md) lists them in *Definitions the final statement depends
  on*.
- **The definitions the hash link relies on**: `K12.PropB` (`K12/Statement.lean`), CNF
  satisfiability (`K12.Encode.Cnf`, `Cnf.Eval`, `Cnf.Satisfiable` in `K12/Encode/Cnf.lean`) and
  the DIMACS output (`Cnf.toDimacs`). The encoder (`K12/Encode/Formula.lean`) and the 59 maps
  (`K12/Encode/Data59.lean`) need not be compared with the article: the case list is proved for
  exactly `Encode.maps59` (`K12.caseList`), the necessity of each formula is proved for
  `Encode.formula` itself (`K12.satisfiable_of_weakRealization`), and the hash check identifies
  the formulas it prints with the refuted ones.
- **The dependencies, pinned**: Tau Ceti at the nightly-verified snapshot tag
  `main-2026-12-14` (commit `22551463…`), which pins Mathlib at commit `a7bad5ae…`
  ([`lakefile.toml`](lakefile.toml), [`lake-manifest.json`](lake-manifest.json)). Their theorems
  are checked by the same kernel when they are built; with the caches below, their compiled
  files come from the caches of the two projects, and their proofs are not re-checked locally
  (`--no-cache` in a checkout without `lean/.lake` builds them from source).
- **Generated files**, checked by the kernel, not trusted:
  - `K12/Compute/Cases/Shard*.lean`, `Top.lean`, `All.lean`: the certificate of the case list
    (346,589 nodes: 263 shards in 192 modules and the tree above them in `Top.lean`), written by
    [`scripts/gen_cases.py`](scripts/gen_cases.py) from the search
    [`scripts/gen_cases.c`](scripts/gen_cases.c). Each module proves by `decide +kernel` that the
    checker `K12/Compute/Cases/Checker.lean` accepts its part, and `K12.Cases.check_sound` proves
    the checker sound. `python3 lean/scripts/gen_cases.py` regenerates them (about ten seconds; it
    needs a C compiler), and `--check` compares instead of writing.
  - `K12/Encode/Data59.lean`: the 59 maps, written by
    [`scripts/gen_maps59.py`](scripts/gen_maps59.py) from `data/matrices` after checking
    `data/matrices/SHA256SUMS`; `--check` compares. The hash check also compares them
    with `data/matrices`. That the list is complete is proved for these data (`K12.caseList`).

## Proposition B: the hypothesis and the computation

`PropB` says that 59 values of type `K12.Encode.Cnf` are unsatisfiable. The computation
established this for the formulas whose SHA-256 hashes release `v1.0.0` pins. Each formula was
split into a tree of cases (a cube tree with the empty root), and every leaf of the tree was
refuted by an LRAT proof that the formally verified checker cake_lpr accepted
([STATUS](../STATUS.md#the-computation),
[TRUST](../docs/TRUST.md#the-computation-of-the-59-formulas), data
[doi:10.5281/zenodo.24678754](https://doi.org/10.5281/zenodo.24678754)). The two are connected
as follows.

- `K12.Encode.formula` is a port of the encoder of `packages/neighbourly` with the same numbering
  of variables and the same order of clauses and literals. The executable `k12-emit` prints
  `K12.Encode.Cnf.toDimacs` of the 59 formulas, and
  [`scripts/check_hashes.sh`](scripts/check_hashes.sh) checks that each output is canonical
  DIMACS and has the SHA-256, the number of variables and the number of clauses that
  `data/fixtures/formula_hashes.json` records, and that map 1 is byte-identical to the output of
  the Python encoder. The hashes are those of the formulas of the campaign. That the
  output is the clause list of the Lean value rests on `Cnf.toDimacs` and the program that prints it.
- The theorems are about the same definition that `k12-emit` prints, so `PropB` is
  Proposition B of the article for the published formulas. The hash link runs compiled code:
  it relies on the Lean compiler and on SHA-256, not on the kernel.
- The step from refuted cube trees to unsatisfiability is proved in Lean
  (`K12.unsat_of_cubeTree`: Theorem 9.9 (b) with the empty root, the step used in
  Corollary 9.11), but the cube trees and leaf refutations of the campaign are not imported into
  Lean: that every leaf was refuted rests on cake_lpr and on the journals
  ([TRUST](../docs/TRUST.md)).

## How to build and check

You need:

- Linux x86-64 (the scripts are not tested elsewhere);
- [elan](https://github.com/leanprover/elan), the Lean toolchain installer, which installs the
  version named in `lean-toolchain`;
- git, `curl` and Python 3.10 or newer;
- a C compiler, only to regenerate the certificate;
- network access for the dependencies and their caches;
- about 12 GB of disk: 10 GB in `lean/.lake` for Mathlib and Tau Ceti, 0.5 GB in
  `~/.cache/mathlib` for the downloaded archives, and 1.2 GB for the build of this project.

From the repository root:

```sh
bash lean/scripts/verify.sh            # or: make lean-verify
bash lean/scripts/verify.sh --batch 2  # at most two certificate modules at a time
```

[`scripts/verify.sh`](scripts/verify.sh) fetches the prebuilt Mathlib and Tau Ceti
(`lake exe cache get`, `lake cache get --package=TauCeti`), runs `lake build`, regenerates the
certificate and compares it (`gen_cases.py --check`), runs the axiom audit, and runs
`check_hashes.sh`.

A successful run can still report skipped comparisons. Check the warnings even if the script
prints `verify: OK`. Without a C compiler the script skips regenerating the certificate, though
the kernel still checks the stored certificate. If the Python encoder cannot be imported, the
script skips the byte comparison for map 1 but still checks all 59 hashes.

The axiom audit passes only if the output of `lake lean scripts/axioms.lean` equals `AXIOMS.txt`,
includes the two final theorems, and names no axiom except `propext`, `Classical.choice` and
`Quot.sound`. A `sorry` or a use of `native_decide` in these theorems would therefore make it fail.

`--no-cache` skips the downloads. Unless Mathlib and Tau Ceti are already built, they are then
compiled from source, which takes hours.

Cost, on a 16-core machine with the caches in place: `verify.sh --batch 3` built everything in
830 seconds (about 14 minutes, of which 704 seconds for the certificate modules), and the
whole of `verify.sh` about 15 minutes. The downloads come on top and depend on the network. No
single process needed more than about 5 GB of memory; a certificate module needs up to about
2 GB. Lake builds as many modules at once as the machine has cores, so on a machine with many
cores and little memory, use `--batch N`, which builds the certificate modules `N` at a time
first.

If `lake exe cache get` is interrupted, it can leave zero-filled `.trace` files in
`lean/.lake/packages/*/.lake/build`, after which it fails with messages such as `expected value
at line 1 column 1` and `Decompression of already-cached files failed`. Delete
`lean/.lake/packages/*/.lake/build` (or all of `lean/.lake`) and run it again.

The steps by hand, in `lean/`:

```sh
lake exe cache get && lake cache get --package=TauCeti
lake build
lake lean scripts/axioms.lean     # compare with AXIOMS.txt
bash scripts/check_hashes.sh      # the hash link; PYTHON=... to choose the interpreter
```

### Independent check

`lake build` checks every proof as it compiles it. `lake comparator`, which `verify.sh` does not
run, checks the result again outside the build. With its configuration
[`comparator.json`](comparator.json), it checks that `K12.TheoremAArticle` proves exactly the two
statements of [`Challenge.lean`](Challenge.lean) (stated from `K12/Statement.lean` alone) with no
axiom beyond the three above. It also replays every declaration they depend on, Mathlib and Tau Ceti
included, through the kernel; `--paranoid` adds the other kernels shipped with Lean (`lean4lean`,
`nanoda`, `con-leche`, `con-ron`, `leanchecker-paranoid`). It needs
[bubblewrap](https://github.com/containers/bubblewrap), an unprivileged user and a checkout without
`lean/.lake`, and it builds what it needs of Mathlib and Tau Ceti from source. It trusts
`lakefile.toml`, `lake-manifest.json`, the dependencies and what `Challenge.lean` imports, and it
does not check the hash link. In `lean/`:

```sh
lake comparator              # or: lake comparator --paranoid
```

Recorded run of 17 December 2026, on a virtual machine with 8 vCPU (AMD EPYC Turin), 32 GB of
memory, Ubuntu 24.04 and bubblewrap 0.9.0. It used the Lean sources of release 1.1.0; `git
rev-parse HEAD:lean/K12` gives `a6e568147a577074a245570300d9198f9dd4b463`.

- `verify.sh --batch 2` on a fresh clone: `verify: OK`, in 27 minutes.
- `lake comparator --paranoid` on another fresh clone, building K12 and the parts of Mathlib and
  Tau Ceti it needs from source in a sandbox: accepted. The statements matched, no axiom
  beyond the three was used, and all six kernels (Lean's default kernel, `leanchecker-paranoid`,
  `lean4lean`, `nanoda`, `con-leche`, `con-ron`) accepted the solution, in 2 hours 46 minutes.
- `lake env leanchecker --fresh K12.TheoremAArticle` on the build of `verify.sh`: accepted, in 33
  minutes and 6.8 GB of memory.

## Deviations from the article

The formalization follows the article's proof, with these differences
([`BLUEPRINT.md`](BLUEPRINT.md) gives the details).

| Article | Lean |
|---|---|
| Theorem A, with the hypotheses of Definition 2.1 and (H1)–(H3) | fewer hypotheses (above): the article's edges are not used, and the incidences of the sides are derived from the surface property, by invariance of domain from Tau Ceti |
| General position (Theorem 4.2): a realization satisfying (R1)–(R4) gives one satisfying (G); triangulation, stability of a triangulation (Lemma 4.3), openness (Lemmas 4.5, 4.6) | proved for *weak realizations*, which satisfy (R1) and (R2) and have at most one reflex corner at each vertex. Every realization is a weak one (`IsRealization.toWeak`). For a fixed map the weak realizations form an open set, and (G) holds on a dense set because the brackets are non-zero polynomials, so a map with a weak realization has one satisfying (G). It is not proved that this one satisfies (R3) and (R4), and the rest of the proof does not need it |
| Layer H in the proof of necessity (Theorem 9.2), from Theorem 6.3 (the Plücker relations give (GP)) | layer H directly from the transitivity of the order of points on a line (`Ord.trans`); layer A as in the article |
| Orientability (Proposition 2.5): Alexander duality and the Euler count | parity of the crossings of a generic ray with the faces; the genus is not computed |
| Case list (Theorem 3.8): the induced map is one of exactly 59 pairwise non-isomorphic orientable neighbourly maps; published classification, recomputed by a framed search | only the completeness that Theorem A needs: every orientable neighbourly map on twelve faces is a relabelling of one of the 59 maps (`caseList`), recomputed by a search with a minimal-key framing (`scripts/gen_cases.c`, not trusted), whose certificate of 346,589 nodes the kernel checks and whose leaves are matched to the 59 maps by explicit relabellings. That the 59 maps are pairwise non-isomorphic is not proved |
| Lemma 3.4, (R1) at a corner | the independence of the three normals at a corner is derived from the minimality of the vertex lists (no straight angles), where the article argues from the regular cell structure (two edge germs would overlap) |
| The encoder of release `v1.0.0` (tests and a reference written from the article); the necessity theorem for every neighbourly map on twelve faces | a Lean encoder whose formulas have the same SHA-256 hashes, and the necessity theorem for the 59 maps of the case list with gauge face 1: a weak realization satisfying (G) and the gauge makes the map's formula satisfiable (`satisfiable_of_weakRealization`); `theoremA` supplies general position and the gauge |

Not formalized, because the Lean route does not need it:

- on maps: the direction of Lemma 3.5 from oriented triples to maps, the count of framed maps of
  Lemma 3.6, and the pairwise non-isomorphism of the 59 maps;
- on geometry and signs: the Euler count; the first statement of Lemma 3.4 (a realization gives a
  polyhedron); Lemmas 4.3 and 4.5 and the triangulation proof of Theorem 4.2; the equivalence in
  Theorem 6.3 between S, H and A and the axioms of a uniform chirotope, of which Lean proves only
  the conditions needed for signs that arise from covectors in general position; the span claim of
  Lemma 8.1; the basis and uniqueness claims of Corollary 8.2;
- on the computation: Proposition 9.5, which for d ≥ 1 is the case of a single split in Theorem 9.9;
  in Lemma 9.10, that the splits of the tree come from the given set (`Closed.exists_tree` states
  only that its leaves do); and the verification protocol of Section 10.

Proposition B is the hypothesis `PropB`.

## Layout

| Path | What it is |
|---|---|
| `K12/Defs/` | the definitions of the statements: space and brackets, maps, polygons, realizations, `Surface12`, `PolyhedralSurface12` |
| `K12/TheoremA.lean`, `K12/TheoremAArticle.lean` | the final theorems |
| `K12/Statement.lean`, `Challenge.lean`, `comparator.json` | the imports of the statements and `PropB`; the statements with `sorry` and the configuration for `lake comparator` |
| `K12/Interface.lean` | the statements that join the reduction to the encoder: the 59 maps, the case list, necessity |
| `K12/Sanity.lean` | non-vacuity of the map definitions: the map of the tetrahedron is neighbourly and orientable |
| `K12/Polyhedron/` | from the article's surface to `Surface12`, and the tetrahedron |
| `K12/Steps/`, `K12/Bridge/`, `K12/Map/`, `K12/Polygon/`, `K12/Orient/`, `K12/Dictionary/`, `K12/Necessity/` | the steps of the reduction |
| `K12/Encode/` | the encoder, its data, canonical DIMACS, the specification of a satisfying assignment, the executable `k12-emit` |
| `K12/Cases/`, `K12/Maps/`, `K12/Compute/Cases/` | the case list: the checker, its soundness and the generated certificate |
| `scripts/` | `verify.sh`, `axioms.lean`, `check_hashes.sh` and the generators of `K12/Encode/Data59.lean` and of the certificate |

## Provenance

The formalization was developed with the help of AI. Mathlib and Tau Ceti are under the Apache
License 2.0; the code in this directory is under the repository's [MIT license](../LICENSE).

Reviews of the statement are welcome, as an
[issue](https://github.com/pirozhkov-andrei/polyhedraproof/issues):
[What it rests on](#what-it-rests-on) lists the files to read.
