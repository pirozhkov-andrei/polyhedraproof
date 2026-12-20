# Project status

**The question is answered.** Theorem A of the [article](paper/faces12-en.pdf) proves, with a
computer-assisted step, that no polyhedron with twelve pairwise adjacent faces satisfies the
article's hypotheses (H1)–(H3). The computer-assisted step, Proposition B, says that 59 Boolean
formulas are unsatisfiable. It was established by a checked computation, and the data are
published ([doi:10.5281/zenodo.24678754](https://doi.org/10.5281/zenodo.24678754)).

This page describes the result, the computation, the author's recomputation of a sample of it,
what the result rests on, what has not been done and the scope of the theorem. After that it
covers what the repository contains, how it is tested, the pilot computation and the known
limitations. [CLAIMS](docs/CLAIMS.md) lists every claim with its tests and limits,
[TRUST](docs/TRUST.md) explains what each kind of evidence establishes, and
[AUDITING](docs/AUDITING.md#the-campaign-of-the-59-formulas) shows how to check the computation.

## The result

> **Theorem A** (computer-assisted). There is no closed embedded polyhedral surface in R³
> consisting of twelve simple planar polygonal disks with pairwise distinct supporting planes
> such that the intersection of any two of them is a single common edge of both.

A surface as in Theorem A is exactly a neighbourly polyhedron with twelve faces satisfying
(H1)–(H3) (Definition 2.1 and Hypothesis 2.2, paper: def:polyhedron, hyp:H). The proof has two
parts.

- **The reduction** consists of written proofs (Sections 2 to 9, paper: sec:polyhedra to
  sec:formula). Such a polyhedron realizes one of exactly 59 neighbourly maps (Theorem 3.8,
  paper: thm:59) and can be moved into general position (Theorem 4.2, paper: thm:genpos). It
  then gives a satisfying assignment of the formula of its map (Theorem 9.2,
  paper: thm:necessity). So if all 59 formulas are unsatisfiable, no such polyhedron exists
  (Corollary 9.3, paper: cor:conditional).
- **Proposition B** is the computer-assisted part (Section 11.1, paper: sub:result). For each of
  the 59 maps shipped with the software, the encoder of release `v1.0.0` builds a formula with
  gauge face 1, identified by its SHA-256 hash, and Proposition B says that each of these
  formulas is unsatisfiable. The computation below establishes it: for each formula it gives a
  cube tree with the empty root, and every leaf of the tree was refuted by an LRAT proof checked
  by cake_lpr (Theorem 9.9 and Corollary 9.11, paper: thm:coverage, cor:treecover).

**The reduction is also proved in Lean.** Lean's kernel checks Theorem A in the article's terms,
`K12.theoremA_article`, from one hypothesis, `PropB`: that the 59 formulas emitted by a Lean port of
the encoder are unsatisfiable ([`lean/`](lean/README.md)). The proof covers what Theorem A needs of
Sections 2 to 9, including the completeness of the case list. Some steps are proved differently
from the article or in a narrower form
([`lean/README.md`](lean/README.md#deviations-from-the-article)). It uses only Lean's three
standard axioms. A script checks that the emitted formulas have the pinned SHA-256 hashes, so
`PropB` is Proposition B for the formulas the computation refuted. Lean does not check that
computation. Appendix C of the article (paper: app:lean) describes the formalization.

**The article** is a preprint. It states Theorem A and Proposition B and reports the computation
(Section 11 and Appendices A.4 and B, paper: sec:status, sub:performula, app:software). Its
sections and numbered statements have had the same numbers and labels in every version, except the
subsections of section 11 and appendix A.4, which are new or renumbered since `v1.0.1`.

| Release | Version of the article | What it contains |
|---|---|---|
| `v1.0.0` | 17 October 2026 | the reduction; the computation is described as not yet carried out |
| `v1.0.1` | 1 December 2026 | Theorem A, Proposition B and the report of the computation |
| `v1.0.2` | 14 December 2026 | clearer definitions, proofs and references. This version is [arXiv:2612.22739v1](https://arxiv.org/abs/2612.22739v1) |
| `v1.1.0` | 20 December 2026 | Appendix C on the Lean proof, and a new abstract; Section 11.6 gives the evidence for the written and for the formal proof separately |

## The computation

The campaign of the 59 formulas was created on 20 October 2026 with release `v1.0.0`. It ran from
19 November 2026, 17:14 UTC, to 28 November 2026, 22:53 UTC (Sections 11.2 and 11.3,
paper: sub:campaign, sub:certificate). The campaign document, the 59 journals, the certificate
and the audit are published together with the commands that check them:
[doi:10.5281/zenodo.24678754](https://doi.org/10.5281/zenodo.24678754).

- **How it ran.** Each formula was split at its empty cube on twelve variables
  (`proof-prefix-v1`, 4,096 root cases) and given to one worker, which kept one journal. The
  solver had a wall-clock limit of 900 s on a root case and 300 s on a deeper cube, 1 GiB of
  memory and a proof cap of 4 GiB. When an attempt ran out of time, its cube was split, as a
  rule on four variables chosen by `lookahead-v1`. The proof mode was `transient`, so every
  proof was checked and then deleted. The 59 workers ran the release image on rented cloud
  machines, most of them preemptible, and on one laptop. The journals record 92 restarts after
  an interruption or a move, and no leaf has more than one recorded attempt.
- **What it gave.** The certificate is `PROVED`: every formula is closed at its empty cube.
  `cubeproof certify` and the independent `tools/certify_min.py` wrote byte-identical
  certificates. The certificate reports no open cube, no satisfying assignment, no anomaly, no
  inconsistency and no check by a checker other than the pinned cake_lpr.

| | |
|---|---|
| Leaves of the 59 cube trees, each refuted by a proof that cake_lpr accepted | 1,385,631. Of these, 1,094,080 have proofs by CaDiCaL 3.0.1 (`-q --lrat`) and 291,551 are refuted by unit propagation with a generated proof (route `unit`) |
| Splits | 76,324: the 59 root splits and 76,265 splits of attempts that ran out of time |
| Largest leaf cube | 56 literals |
| Journal records | 1,538,548, among them 1,461,896 attempts |
| Processor time of solver and checker | 34,225 CPU hours over all attempts, 24,878 of them on the refuted leaves. The longest refuted leaf took 1,201 CPU seconds |
| Per formula | From 107 to 1,989 CPU hours (median 448) and from 4,096 to 87,316 leaves (median 17,926). The article lists every formula (Appendix A.4, paper: sub:performula) |
| Proofs checked and deleted | 110 TB |
| Processors, as the journals name them | AMD EPYC 9655 (27,676 CPU hours), EPYC 9V74 (3,406), EPYC 9754 (1,903), EPYC 9R14 (1,182), AMD Ryzen 7 7840HS (58) |

These identifiers fix the computation. The article's appendix B lists the same ones, except the
two image IDs: which of them `docker load` gives depends on how Docker stores images.

| Object | SHA-256 |
|---|---|
| campaign ID (the campaign document without its final line feed) | `0f8b35ed0805b2df8100ea5745998f9e636fe1194a2299db2ee44472179dda2f` |
| certificate file | `1e82e2ff89325645969fd9ca9c94ead9285bf0559310dec5c225e4be3513fa84` |
| cake_lpr binary | `6526bd1462cfdaaa36662ebc87faa9dad7db330b6b3f9b8c175a7852a0e6eedd` |
| CaDiCaL 3.0.1 binary | `c3a77cbc3a354106b0cf0d710aae00d433a8250ba06805d5794b7b07991be7f4` |
| release image file of `v1.0.0` (`docker save`) | `547a5556f7578fda63e210d61a4370b585fdf94eecb3565baf9a4c847dbe1dc4` |
| release image ID after `docker load`, containerd image store | `2af5b6382b43b4fd3dd0811d88711fd3cdad98983e26fd1597eb2e9f130c39d7` |
| release image ID after `docker load`, Docker's classic image store | `0b3680264a8ef18f3c75de639ccde69c4b9b15db0974c51b23abe5b6035e5ce2` |

The 59 formulas are the ones whose hashes the release pins in
`packages/neighbourly/src/neighbourly/data/n12/formula_hashes_n12.json`, and `faces12-campaign
formulas --check` regenerates them and compares the hashes. The certificate names the number of
records, the length and the final head of each journal, so its hash fixes the journals too.

## The author's recomputation of a sample

On 29 November 2026 the author recomputed 3,450 distinct leaves with the same release image
(Section 11.4, paper: sub:audit). The audits ran on a rented AMD EPYC 7B12, a processor type on
which none of the leaves had been computed. The sample consists of 50 refuted leaves of each
formula and 500 further leaves drawn from all leaves of the certificate. Seeds chosen by the
author determine the sample, and the seeds are published with the data.

The audits were strict. For each leaf the audit regenerated its CNF and made a new proof: it ran
the recorded solver binary with the recorded options and no time limit (2,877 leaves), or
regenerated the unit proof (573 leaves). It then had cake_lpr check the new proof and compared
the proof's hash with the journal. All 3,450 new proofs were accepted, and each has the recorded
hash (`HASH_MATCHED`).

This establishes the refutations of those 3,450 leaves anew, without relying on the original
records. It still uses the same software and the author's seeds and machine, and it does not
bear on the reduction or the encoder. For the other leaves it is a reproducibility check, not a
verification. A single false record among 1,385,631 leaves would fall into the sample of 500
with a probability of about 0.04 %, and into the 50 leaves of its formula with a probability
between about 0.06 % and 1.2 %, depending on the formula. An audit with a seed chosen by someone
else, or a complete recomputation, would not depend on the author's choices
([AUDITING](docs/AUDITING.md#the-campaign-of-the-59-formulas)).

## What the result rests on

The article sets this out in one table (Section 11.6, paper: sub:restson). The reduction is justified
in two ways, by the written proof and by the proof in Lean, and items (i) to (iii) give the evidence
for each. Both use the computation, items (iv) to (vi). In short:

| Item | What must hold | How it is checked | Outside the checks |
|---|---|---|---|
| (i) reduction | A polyhedron as in Theorem A induces and realizes an orientable neighbourly map, and a realization of a listed map gives a satisfying assignment of its formula | The written proofs of sections 2 to 9, with cited facts of topology and oriented matroids. In Lean, a proof for the 59 maps and gauge face 1, with the facts of topology from the Lean libraries Mathlib and Tau Ceti | The written proof is not machine-checked. For Lean: that the definitions state Theorem A, the kernel and the three standard axioms |
| (ii) case list | Every orientable neighbourly map on twelve faces is isomorphic to one of the 59 listed maps (the completeness in Theorem 3.8, paper: thm:59) | A published classification, itself computational; an exhaustive recomputation; explicit bijections with the published list, checked by a test. In Lean, a search certificate checked by the kernel | For the written proof, the classification and the enumeration program. For Lean, the kernel |
| (iii) formulas | The encoder emits the formulas the article defines, and the campaign used their pinned hashes | Exact controls, the reference written from the article (`tests/reference`) and positive controls on the realizations with four and seven faces. The certifiers recompute the hash of every leaf CNF. For the proof in Lean, only that the formulas of its own encoder have the pinned hashes | The Python encoder is tested, not formally verified. For Lean: the definitions of satisfiability and of the DIMACS output, and the hash check, a script that runs code compiled by the Lean compiler |
| (iv) checker | An LRAT refutation that cake_lpr accepts proves its CNF unsatisfiable | The verification theorem of cake_lpr. The binary is built from its verified assembly at a pinned commit | Its execution assumptions, its C input layer, the assembler, the linker and the operating system |
| (v) coverage | The certifiers evaluate closure and select the trees correctly | Two separately written certifiers, sharing no code, agree byte for byte | Neither is formally verified |
| (vi) attestations | Every admitted record reports a check that took place on the CNF it names and ran correctly | The certificate fixes the journal heads, which guards against later changes but not against false records. The author recomputed 3,450 leaves | The other leaves, checked once on the campaign's machines, among them a laptop |

The Lean proof does not use the published classification, and it does not prove that the 59 maps
are pairwise non-isomorphic, which Theorem A does not need. Lean does not check the computation,
items (iv) to (vi). See Appendix C (paper: app:lean) and the [Lean README](lean/README.md).

All of this also assumes that no two of the objects involved collide under SHA-256. The solver
does not need to be trusted. A complete recomputation of the leaves would replace the reliance on
the original executions in item (vi) by newly checked refutations, but it would leave items (i)
to (v) as they are. [TRUST](docs/TRUST.md) explains each kind of evidence.

## What has not been done

- **A complete recomputation of the leaves.** Only the author's sample of 3,450 leaves has been
  recomputed. All leaves would take about 25,000 CPU hours on processors like the campaign's,
  but an audit checks one leaf after another, so even one audit per formula, side by side, would
  take about two months. A new campaign of the 59 formulas runs in parallel and proves
  Proposition B again, in about 34,000 CPU hours, without relying on the published records,
  although it does not compare its proofs with them
  ([AUDITING](docs/AUDITING.md#the-campaign-of-the-59-formulas)). The claim
  `faces12:leaf-verification` in [CLAIMS](docs/CLAIMS.md) is open.
- **Formal verification of the computation.** The [Lean proof](lean/README.md) establishes
  the reduction, including completeness of the case list and necessity of the formulas.
  Proposition B is its only hypothesis. The campaign's cube trees and leaf refutations are
  checked outside Lean. The LRAT checker is formally verified. The two coverage certifiers
  are not.
- **The software's claim review.** `faces12-campaign claim` prints the article's conclusion
  unconditionally only from a recomputed certificate and a review file. In that file a named
  person attests the enumeration, the encoding and the reduction with artifacts
  ([COMPUTE](docs/COMPUTE.md#the-claim-review)). With a review file that leaves an obligation
  outstanding, the command prints a conditional statement. No such review file has been written
  for the computation. This is a safeguard of the software, and it does not change what the
  article proves.
- **Source checks.** Some citations of the article have not been compared with the printed
  source. [SOURCES](docs/SOURCES.md) lists each one.

Anyone can take these steps. Recomputing a sample of the leaves, or the whole computation, needs
only the published software and data ([COMPUTE](docs/COMPUTE.md)).

## Scope

Theorem A is stated for polyhedra satisfying (H1)–(H3) (Section 11.7, paper: sub:scope). Three
kinds of variant change the object: two faces that meet in more than one edge or in an
additional point (dropping (H1)), faces with holes (dropping (H2)), and surfaces that cross
themselves. The eight-face surfaces of genus 3 of [Mizhaev](https://arxiv.org/abs/2609.17700) and
[Röst and Vígh](https://arxiv.org/abs/2609.32998), in which eight pairs of faces share two edges,
are of the first kind. For such variants the case list no longer applies, and the 59 formulas
say nothing about them. Nothing is claimed for other numbers of faces either. The next case that
counting allows is 15. Schewe's theorem on the dual problem, with twelve vertices, is a different
statement, because polyhedral realizability is not preserved by combinatorial duality.

## What the repository contains

| Part | What it is |
|---|---|
| The article, [`paper/faces12-en.pdf`](paper/faces12-en.pdf) | the reduction of the question to 59 Boolean formulas (Corollary 9.3, paper: cor:conditional), the list of the 59 maps (Theorem 3.8, paper: thm:59), the statements on which certification of cube trees rests (Theorem 9.9, Lemma 9.10, Corollary 9.11 and Remarks 9.12 and 10.1, paper: thm:coverage, lem:closure, cor:treecover, rem:pilotroot, rem:attestation), Theorem A, Proposition B and the report of the computation (Section 11, paper: sec:status) |
| `neighbourly` | maps, enumeration, exact geometry, the encoding in layers S, H, A, B, I with the gauge, the interpretation of assignments, the 59 maps with twelve faces and the pinned hashes of their formulas, and the CNF emission module `neighbourly.cnf` |
| `cubeproof` | bundles, campaigns, workers, the three proof modes, splitters, shards and handoff, exports, status, journals, certification, audit, verification of retained proofs, the command line and the API |
| `tools/certify_min.py` | the independent certifier: one file that imports only the standard library |
| `faces12-campaign` | the 59 formulas as bundles, the default campaign, pilot roots, the description of models, the claim gate and the release tools |
| `lean/` | the Lean formalization of Theorem A from Proposition B: the reduction, the case list, a port of the encoder that emits the same 59 formulas, and the script that checks all of it (`make lean-verify`). In the source archive, not part of any Python distribution |
| `docker/release/`, `pipeline/` | the release image (`linux/amd64`, pinned CaDiCaL and cake_lpr) and the host wrapper that runs one worker in it |

Release `v1.1.0` adds the Lean formalization. The code of the packages and the Dockerfile of the
release image are still those of `v1.0.0`, which ran the computation, apart from version numbers
and a comment in the Dockerfile. The [CHANGELOG](CHANGELOG.md) lists what else has changed since
then. To check the computation, use the image of `v1.0.0`
([AUDITING](docs/AUDITING.md#the-campaign-of-the-59-formulas)). The data of the computation are
not in the repository. They are the dataset above.

## Implemented and tested

The checks are grouped in tiers, and each tier has one command
([REFERENCE](docs/REFERENCE.md#make-targets)). A tier establishes what its tests check and
nothing more: tests support the implementation, they do not prove the reduction.

| Tier | Command | Needs | What it checks |
|---|---|---|---|
| Static checks | `make lint` | a source checkout, `make install-dev` | style, types (`mypy --strict`), and the consistency of the claims ledger with the code, the tests, the article's labels and the links of the documents |
| Architecture | `make test-architecture` | the same | package boundaries and transitive import rules, the configuration, the release list |
| Fast | `make test-fast` | the same | the fast tests of the three packages and the shared suites (except `tests/architecture` and `tests/release`): the encoding and its exact controls, the bytes of the formulas of maps 1, 2 and 59, cube and split identities, journals, the coordinator with fake tools, certification, audit, the contract corpus on which both certifiers must agree, and the end-to-end suites with fake tools |
| Slow | pytest `--run-slow` | the same (it takes minutes) | the census of the maps with twelve faces against the 59 shipped matrices, the bytes of all 59 formulas, the tournament counts for seven elements |
| Installed | `make test-installed` | the same, and network access or a pip cache | wheels and source distributions installed in clean environments outside the checkout |
| Release view | `make test-release-view` | the same | the files named by `RELEASE_FILES.txt`, alone, pass their own fast suites |
| Test image | `make test-all` in the test image (`docker/test/run.sh`) | Docker, `linux/amd64` | everything above and the tests that run the pinned CaDiCaL and cake_lpr |
| Lean | `make lean-verify` (`lean/scripts/verify.sh`) | elan, network access for the caches of Mathlib and Tau Ceti, about 12 GB of disk; it takes about 15 minutes on 16 cores after the downloads | the Lean proof of Theorem A from Proposition B with its axioms, the regeneration of the case-list certificate, and that the 59 formulas of the Lean encoder have the pinned hashes |
| Release image | `bash docker/release/validate.sh DIR` | Docker, `linux/amd64`, network at build time (in `v1.0.0` and `v1.0.1`, a user with UID 1000: [RUNNING](docs/RUNNING.md#the-workers-user)) | two builds of the release image without cache, the comparison of their recorded hashes, the image's `selfcheck`, the tests of the image and of the wrapper, and a run of two workers in containers of the image with crashes, a handoff, certification and a strict audit |

In the public repository the workflow `.github/workflows/checks.yml` repeats the static
checks, the architecture tier and the fast tier under Python 3.10 and 3.12 on every push to
`main`, every release tag, every pull request and every start by hand, and the test-image tier
on release tags and when started by hand. It does not run the Lean tier.

Two commands check the mathematical data without any test framework:
`faces12-campaign selftest` (identities on map 1, the 59 maps, the formula of map 1) and
`faces12-campaign formulas --check` (all 59 formulas against their pinned hashes). See
[QUICKSTART](docs/QUICKSTART.md).

## Checked only inside the images

The tiers that run from a source checkout use fake tools wherever a solver or a checker is
needed. The following is exercised only by the test-image and release-image tiers, which need
Docker:

- The behavior of the pinned CaDiCaL and cake_lpr themselves: the acceptance of a leaf by the
  real checker, the stream relay with real tools, and the twelve-variable proof-prefix split
  (`proof-prefix-v1`) computed with the real solver.
- The end-to-end workloads with real tools: runs of one and of two workers in every proof
  mode, interruption and recovery, agreement of the two certifiers on their journals, strict
  audits (`HASH_MATCHED`) and the verification of retained proofs. The workloads are small:
  pigeonhole formulas, the encodings of two small maps and a bounded run below one nonempty
  requested root of a twelve-face formula (it leaves that formula open).
- The release image: that it installs only the built wheels, passes its `selfcheck`, that
  two builds give the same tools, helper, sources, wheels, source archive, formulas and
  installed files, and that two workers in its containers, killed and recovered and with a
  handoff between them, end with the same certificate from both certifiers and a passing
  strict audit (`docker/release/validate.sh`).
- The host wrapper against a real Docker engine.

Results of the image tiers are not shipped. Whoever relies on an image runs
`docker/release/validate.sh` for that image and keeps its output directory
([RELEASE](docs/RELEASE.md)).

## The pilot computation

Before the campaign, release 1.0.0rc1 was used to refute the formulas of maps 1 and 2 in a
separate, rehearsal campaign, to measure what the computation would take. It is **not part of
the result**: its journal cannot be certified with the campaign of the 59 formulas, which
computed both formulas again, and the article mentions it only as the pilot that estimated the
cost (Section 11.2, paper: sub:campaign). Its campaign, journal, evidence package, certificates,
audit and logs are published with the commands that check them:
[doi:10.5281/zenodo.23464843](https://doi.org/10.5281/zenodo.23464843).

- **What was run.** A rehearsal campaign of these two formulas alone (`campaign init --maps
  1,2`, campaign ID `fd1e454e…`) with the release image of 1.0.0rc1
  ([doi:10.5281/zenodo.23434450](https://doi.org/10.5281/zenodo.23434450)), the default policy
  and proof mode `transient`, with empty requested roots. One worker with `--jobs 124` ran one
  session of 5 h 30 min on 2026-10-18 on an AWS EC2 `c7a.32xlarge` (2 × AMD EPYC 9R14, 128
  cores without SMT, 256 GiB).
- **What it gave.** The certificate is PROVED for both formulas: 31,187 leaves (13,981 and
  17,206), each refuted by an LRAT proof that cake_lpr accepted, after 1,533 splits, in 648.5
  CPU hours of solver and checker (300.2 and 348.3). 2.57 TB of proofs were checked and deleted.
  Both certifiers wrote the same certificate, and a strict audit of 50 leaves on a laptop with an
  AMD Ryzen 7 7840HS reproduced all 50 proof hashes.
- **The estimate and the outcome.** From the pilot the 59 formulas were estimated at about
  19,000 CPU hours, an order of magnitude. The campaign took 34,225: the formulas differ by a
  factor of almost 19 in cost (from 107 to 1,989 CPU hours), and maps 1 and 2 were among the
  cheaper ones (262 and 303 CPU hours in the campaign).

## Known limitations

- Machines coordinate only through files (shards, handoff files, exports). There is no cluster
  service. Delivery of a handoff file is the operator's job, and an undelivered one leaves its
  region visibly open.
- Process execution, journal writing and audits need Linux with util-linux, POSIX locks and
  `fsync`, on a local file system. The release image is `linux/amd64` only.
- Proofs are not kept by default. Verification is then by recomputation, which in full costs
  about as much as closing the leaves did (24,878 of the 34,225 CPU hours of the campaign).
  The `retain` mode keeps checked proofs for whoever has the storage (the proofs of the campaign
  took 110 TB).
- Strict reproduction of proof bytes depends on the determinism of the pinned CaDiCaL under one
  execution profile. It is tested on the small workloads of the test-image tier. The author's
  audit of the campaign also reproduced the proofs of 3,450 leaves of the 59 formulas, with the
  same image, on an AMD EPYC 7B12 (Zen 2), a processor type on which none of them had been
  computed (they had been computed on Zen 4 and Zen 5 processors). Determinism is not a theorem,
  and nothing is known about it for other versions, options or platforms.
- A journal is an attestation, not a signature. The removal of its tail is detected only
  against a head and length kept elsewhere, and nothing authenticates the writer. Exports are
  backups whose interval is the recovery point, and a journal with one copy lasts only as long as
  that copy ([RUNNING](docs/RUNNING.md#stop-resume-and-recovery)).
- Crash recovery is tested by killing processes and by constructed on-disk states. Power loss
  and failing disks are not simulated end to end, but fault injection covers the journal and
  artifact components. In the campaign of the 59 formulas the workers resumed from their
  journals 92 times, after interruptions and moves between machines.
- The memory, CPU and disk budgets of a worker are accounting, not a sandbox, and the limits
  on the tools are per process.
- The reference encoder of the package tests shares numbering and sign conventions with the
  encoder, so their agreement cannot exclude an error in a shared convention. The reference of
  `tests/reference` has its own numbering, signs and splitting of the parity constraints. It
  was written from the article and reads from the encoder only its clauses, the names of its
  variables and its choices among sound alternatives. It shows, for each of the 59 maps, that
  the formula is the one the article defines. It is a second implementation by the
  same project, not a formal proof, and it does not show that the article's lemmas are true.
  The Lean formalization proves what Theorem A needs of them, for a port of the encoder whose
  formulas have the same hashes ([`lean/README.md`](lean/README.md#deviations-from-the-article)).
- The encoding is exercised geometrically only on smaller maps (the tetrahedron and a
  Szilassi polyhedron). By Theorem A, no realization with twelve faces satisfying (H1)–(H3)
  exists.
