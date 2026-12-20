# Changelog

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/); the three
distributions and the meta-package share one version, written as in PEP 440 (`1.0.0rc1`, `1.0.0`).
How versions are numbered and when a campaign may change its release:
[RELEASE](docs/RELEASE.md#versions).

## Unreleased

## 1.1.0 - 2026-12-20

The reduction is now also proved in Lean 4: if the 59 formulas are unsatisfiable, no polyhedron
as in Theorem A exists. That the formulas are unsatisfiable (Proposition B) is still the
result of the computation, which Lean does not check. Theorem A and the data of the computation
are unchanged, and the code of the packages and the Dockerfile of the release image are those of
`v1.0.0`, apart from version numbers and a comment in the Dockerfile. To check the computation,
use the image of `v1.0.0`, as before ([AUDITING](docs/AUDITING.md#the-campaign-of-the-59-formulas)).

### Added

- **[A Lean 4 proof](lean/README.md) of Theorem A from Proposition B**, in `lean/`. It covers the
  whole reduction, including the completeness of the list of 59 maps, and uses only Lean's three
  standard axioms. Its one hypothesis is that the 59 formulas of its own encoder are
  unsatisfiable; a script checks that they have the SHA-256 hashes of the formulas the computation
  refuted. The [blueprint](lean/BLUEPRINT.md) maps the statements of the article to Lean.
- `make lean-verify` builds the proof and checks its axioms, the certificate of the case list and
  the hashes of the formulas. It needs elan, the Lean toolchain installer, and about 12 GB of
  disk. Neither the test suites nor the CI runs it.

### Changed

- **The article, version of 20 December 2026** (`paper/`). The new Appendix C describes the Lean
  proof: what it states, what it rests on and where it differs from the written proof. Section
  11.6 gives the evidence for the two proofs separately, and the abstract is revised. Theorem A,
  Proposition B, the data of the computation and the numbers and labels of the statements are
  unchanged.
- [STATUS](STATUS.md), [CLAIMS](docs/CLAIMS.md), [TRUST](docs/TRUST.md#the-lean-formalization) and
  the other documents say what Lean checks and what still rests on the computation. The
  [README](README.md) and [CITATION.cff](CITATION.cff) give the arXiv number of the article,
  [2612.22739](https://arxiv.org/abs/2612.22739); its version 1 is the article of release 1.0.2.
- The wrapper's default image is now `faces12-campaign:1.1.0`. A journal of a campaign run with an
  earlier release continues under 1.1.0 only with `--accept-code-change`
  ([RUNNING](docs/RUNNING.md#what-may-change-after-a-campaign-is-created)).

## 1.0.2 - 2026-12-14

The article is revised, and three defects of 1.0.1 are fixed: a race in the installed two-worker
run of `docker/release/validate.sh`, the requirement that the wrapper's worker run as UID 1000,
and the `image` job of the CI running out of memory on the GitHub runner. The code of the
packages and the Dockerfile of the release image are those of `v1.0.0`, which ran the
computation, apart from version numbers and a comment of the Dockerfile; the wrapper mounts its
volumes with `volume-nocopy`. To check the computation, use the image of `v1.0.0`, as before
([AUDITING](docs/AUDITING.md#the-campaign-of-the-59-formulas)).

### Changed

- **The article, revision of 14 December 2026** (`paper/`), prepared for release `v1.0.2`.
  Appendix B identifies the revision of 1 December 2026 in `v1.0.1` as the one that added
  Theorem A and Proposition B. Table 1 now fits on one page. Definition 2.1 defines vertices
  and edges, and the proof of Theorem A shows that a surface as in the theorem has the cell
  structure the definition requires. (H1) is what makes two adjacent faces meet in exactly one
  edge. Lemma 3.5 assumes at least four faces. The proof of Lemma 5.10 treats both endpoints
  of the edge. The article describes the sign conventions, link traversal and parity encoding
  used by the encoder of `v1.0.0`. It also explains how the reports identify the certificate
  by its hash. The abstract, the related work and the bibliography are revised. Theorem A,
  Proposition B, the data in Table 1 and the numbers and labels of the statements are
  unchanged; it changes no code.
- [SOURCES](docs/SOURCES.md): what was checked for the bibliographic details that the revision
  changes.
- Version 1.0.2 in every declaration (`scripts/bump_version.py`, the contract corpus
  regenerated). The wrapper's default image is now `faces12-campaign:1.0.2`. A journal of a
  campaign run with an earlier release continues under 1.0.2 only with `--accept-code-change`
  ([RUNNING](docs/RUNNING.md#what-may-change-after-a-campaign-is-created)).

### Fixed

- **A race in the installed two-worker run** of `docker/release/validate.sh`
  (`tests/endtoend/cluster/cluster_installed.py`). Both halves of its only large formula,
  pigeonhole 11->10, went to the first machine, and the second machine's shard was small:
  when the handoff gave it a small node, its worker could end before the run crashed it, and
  `docker kill` failed (`container ... is not running`), as in the first validation of
  1.0.1. The campaign now has a second large formula (the same one with its clauses in
  reverse order), and `cubeproof shard --weights` gives each machine the large half of one of
  them; the handoff gives away one node instead of three, so that the first machine keeps its
  share. Each worker still has tens of seconds of work when it is crashed or stopped. A worker
  that ended before its crash is reported as such.
- **A worker started by the wrapper works under any UID**, not only UID 1000 (a known problem
  of 1.0.0 and 1.0.1). `pipeline/faces12-worker.sh` mounts the results and work volumes with
  `volume-nocopy` in every command, so that Docker no longer copies the owner of the image's
  mount points (`1000:1000`) onto a volume while it is empty, which undid `init-volumes`. The
  image is unchanged: the wrapper also runs the images of 1.0.0 and 1.0.1 under any UID. A
  test of the release image runs a worker of UID 4242 to the end, with `status` and
  `backup`, and a fast test refuses any mount of a named volume without `volume-nocopy`
  ([RUNNING](docs/RUNNING.md#the-workers-user)).
- **The `image` job of the CI ran out of memory** on the GitHub runner ("memory budget 0" in
  the nested run of the source release and in the crash tests of two workers). The suites kill
  their fake tools with SIGSEGV and SIGABRT hundreds of times, and the runner's
  `kernel.core_pattern` handed every crash to `systemd-coredump` and `apport`, whose processes
  piled up until the machine had no memory left. Both jobs of the workflow now set the core
  pattern `|/bin/false` before the tests, and `docker/test/run.sh` runs the test image with
  `--ulimit core=0`, as does the test run of `docker/test/validate.sh`; RELEASE and AUDITING
  say how to do the same on a host of your own. The tests and the packages are unchanged.

## 1.0.1 - 2026-12-02

The computation of the 59 formulas has been carried out with release `v1.0.0`. Together with the
article's reduction it proves that no polyhedron with twelve pairwise adjacent faces satisfies
the hypotheses (H1)–(H3), which is Theorem A of the article ([STATUS](STATUS.md#the-result)).
This release reports it: only the article, the documents and the version numbers change. The
code of the packages, the Dockerfile of the release image and the wrapper are those of
`v1.0.0`, which ran the computation, apart from version numbers. To check the computation, use
the image of `v1.0.0`: the version number is part of the cubeproof sources, so a strict audit in
an image of 1.0.1 reproves the leaves refuted by unit propagation instead of matching them
([AUDITING](docs/AUDITING.md#the-campaign-of-the-59-formulas)).

### Added

- **The computation of the 59 formulas** ([STATUS](STATUS.md#the-computation)). Campaign
  `0f8b35ed…` was run from 19 to 28 November 2026 by 59 workers, in 34,225 CPU hours. Both
  certifiers wrote the same certificate, byte for byte, with the verdict PROVED and 1,385,631
  leaves, each refuted by a proof that cake_lpr accepted. The author's strict audits of 3,450 leaves
  reproduced every proof hash. The data are published:
  [doi:10.5281/zenodo.24678754](https://doi.org/10.5281/zenodo.24678754).
- **The article, revision of 1 December 2026** (`paper/`), subtitled *a chirotope reduction and
  a computer-assisted proof of non-existence*. It adds Theorem A, Proposition B and the
  related work, including the symmetric case settled by Moki and Julio and the eight-face
  surfaces in which two faces share two edges. Section 11 is rewritten to report the
  computation, the audit and what the result rests on. Appendix A.4 gives the computation
  formula by formula, and appendix B the identifiers and the route to check the computation.
  The sections and numbered statements of the first version keep their labels and numbers.
- [AUDITING](docs/AUDITING.md#the-campaign-of-the-59-formulas): how to check the computation of
  the 59 formulas, from its files to computing it again.
- [SOURCES](docs/SOURCES.md): records of the works the revision adds to the bibliography.
- The terms *Theorem A, Proposition B*, *campaign of the 59 formulas*, *attestation* and *CPU
  hour* in the [GLOSSARY](docs/GLOSSARY.md).
- A badge with the DOI of the data in the README, and a `references` entry for the campaign
  dataset in `CITATION.cff`.
- An illustration in the README of the four-, seven- and twelve-face cases
  (`docs/images/neighbourly-faces.png`), drawn from the coordinates the tests use for the
  tetrahedron and the Szilassi polyhedron.
- The known problem of the worker's user (below, under 1.0.0) in
  [RUNNING](docs/RUNNING.md#the-workers-user), with a check and the way around it, and
  notes in QUICKSTART and AUDITING. Both IDs the release image can have after `docker load`, in
  STATUS and AUDITING.
- In [AUDITING](docs/AUDITING.md#the-campaign-of-the-59-formulas): an audit checks its leaves
  one after another and is meant for a sample, and computing again checks the whole computation
  without its records; what `claim` prints for the published data; and where the README of the
  dataset differs from the documents.

### Changed

- Version 1.0.1 in every declaration (`scripts/bump_version.py`, the contract corpus
  regenerated). The titles of the campaign dataset and of the software record 1.0.0 keep their
  version. The wrapper's default image is now `faces12-campaign:1.0.1`. A journal of a campaign
  run with 1.0.0 continues under 1.0.1 only with `--accept-code-change`
  ([RUNNING](docs/RUNNING.md#what-may-change-after-a-campaign-is-created)).
- The description of the meta-package (`pyproject.toml`) states the result.
- The documents now report the computation instead of describing it as not carried out:
  README, STATUS (the result, the computation, the author's audit, what the result rests on,
  what has not been done, the scope), TRUST, ENGINEERING, QUICKSTART, AUDITING, RUNNING, the
  application guide, decision 0011 and `CITATION.cff`. RUNNING sizes a campaign from the
  measurements of the computation instead of the pilot's estimate, which was low by a factor of
  1.8. COMPUTE is now a guide to helping: review of the mathematics, an audit of a sample of the
  leaves, formalization and a second run of the computation.
- The documents for readers (README, STATUS, TRUST, COMPUTE, AUDITING, RUNNING, GLOSSARY) give
  the number of each statement of the article they cite next to its label.
- The claims ledger: `faces12:campaign` is established by the computation. The limits of
  `cor:conditional`, `cor:treecover`, `rem:attestation`, `faces12:leaf-verification`,
  `faces12:two-certifiers`, `faces12:strict-reproduction` and `faces12:citations` say what the
  computation and the audit established. `faces12:leaf-verification` stays open, because only a
  sample of the leaves has been recomputed.
- [RELEASE](docs/RELEASE.md): the documents name the release that ran the computation by its
  tag, `v1.0.0`, which `scripts/bump_version.py` leaves alone. The mentions it would still
  rewrite are listed there.

### Known problems

- A worker started by the wrapper still works only as UID 1000, as in 1.0.0 (below), and so does
  the two-worker run of `docker/release/validate.sh`
  ([RUNNING](docs/RUNNING.md#the-workers-user)).

## 1.0.0 - 2026-10-19

The first release. The code of the packages, the release image and the wrapper is that of
1.0.0rc1, with which the pilot computation was run; only the version changed. The article is
the revision of 17 October 2026, released with 1.0.0rc1, and does not report the pilot. The
complete computation over the 59 formulas has not been carried out, and no nonexistence result
is claimed ([STATUS](STATUS.md)).

### Added

- **The pilot computation** ([STATUS](STATUS.md#the-pilot-computation)): with release
  1.0.0rc1, a rehearsal campaign of the formulas of maps 1 and 2 was certified PROVED by both
  certifiers, with 31,187 leaves, each with a proof checked by cake_lpr, in 648.5 core-hours of
  solver and checker time, and a strict audit of 50 leaves on a second machine reproduced
  every proof hash. Its data are published
  ([doi:10.5281/zenodo.23464843](https://doi.org/10.5281/zenodo.23464843)). It does not count
  for the result: the two formulas will be computed again in the campaign of the 59.
- **Continuous integration in the public repository**: `.github/workflows/checks.yml` runs
  `make lint`, `make test-architecture` and `make test-fast` under Python 3.10 and 3.12 on
  every push to `main`, every release tag, every pull request and every start by hand, and
  `make test-all` in the test image on a release tag or when started by hand
  ([CONTRIBUTING](docs/CONTRIBUTING.md)).
  `.gitignore` and `.dockerignore` keep `.github`, and a test checks that both keep every
  hidden entry of the release list.
- **A DOI**: `CITATION.cff` and the README name the concept DOI of the software on Zenodo,
  [10.5281/zenodo.23434449](https://doi.org/10.5281/zenodo.23434449), and `CITATION.cff`
  cites the data of the pilot.
- The term *rehearsal campaign* in the [GLOSSARY](docs/GLOSSARY.md).

### Changed

- Where the documents said that no cost figure existed, they give the pilot's measurements and
  the estimate they support for the 59 formulas: about 19,000 core-hours, and about 76 TB of
  proofs in `retain` mode (STATUS, README, COMPUTE, ENGINEERING, QUICKSTART, RUNNING with the
  sizing of one formula, TRUST, decision 0011, and the limits of the claims
  `faces12:campaign` and `faces12:strict-reproduction`).

### Known problems

- **A worker started by the wrapper works only as UID 1000** (also in 1.0.0rc1). The image
  creates `/work/results` and `/work/scratch` owned by `1000:1000` with mode `750`. `launch`
  gives the empty volumes to the worker's user, but Docker copies the image's owner onto a
  volume again at every mount while it is empty. A worker with another UID therefore stops with
  `Permission denied: /work/results` (exit 3). `backup`, `restore`, `status` of a stopped worker
  with an empty volume and the two-worker run of `docker/release/validate.sh` fail the same way.
  Way around it: run the wrapper and `validate.sh` as a user with UID 1000
  ([RUNNING](docs/RUNNING.md#the-workers-user)). The fix, for a later release: the
  wrapper mounts the volumes with `volume-nocopy`. Commands that mount only a host directory,
  such as those that check the campaign of the 59 formulas in
  [AUDITING](docs/AUDITING.md#the-campaign-of-the-59-formulas), are not affected.

## 1.0.0rc1 - 2026-10-17

First public release candidate. It contains the reduction and the tools to carry out the
computation; the complete computation over the 59 formulas has not been carried out, and no
nonexistence result is claimed ([STATUS](STATUS.md)).

### Added

- **The article** (`paper/`): the reduction of the question to the satisfiability of 59 Boolean
  formulas (paper: cor:conditional), the list of the 59 maps, which rests on the published
  classification of the orientable triangulations of genus 6 with twelve vertices
  (paper: thm:59), and the coverage of a formula by a refuted cube tree (paper: thm:coverage).
- **Three distributions under one version**: `cubeproof` (the generic prover), `neighbourly`
  (maps, exact geometry, the encoding and the 59 maps) and `faces12-campaign` (the
  application), with the meta-package `polyhedraproof`; no third-party runtime dependency.
- **The 59 formulas**, generated deterministically and identified by the SHA-256 of their
  bytes. The 59 maps are recomputed by an exhaustive search and compared one by one with the
  published list of the Manifold Page (F. H. Lutz) through recorded relabellings
  (`data/fixtures/lutz_correspondence.json`; [SOURCES](docs/SOURCES.md) says what was checked).
- **An independent reference of the formula** (`tests/reference`), written from the article's
  text without the encoder's conventions: for each of the 59 maps the substantive clauses are
  exactly those the article prescribes; every variable is checked against geometry on random
  planes, and genuine realizations with four and seven faces are taken through relabellings,
  mirror, affine and projective images.
- **The prover**: evidence as a recorded graph of cubes; leaves that count only when the
  verified checker cake_lpr accepts a proof; a known-answer control of the checker before a
  session records anything; the proof modes `transient`, `retain` and `stream`; the splitters
  `proof-prefix-v1` and `lookahead-v1`; workers that stop, resume and recover from
  self-checksummed journals; shards (`shard --formula` for single formulas of a campaign) and
  handoff through files. Each attempt records the processor time and peak memory of its tools.
- **Continuity of a worker.** A session that resumes a journal is refused when its policy
  differs from the session before in a value its command line does not name
  (`run.policy_changed`; `--campaign-policy` accepts the campaign's values on purpose), or when
  it runs other cubeproof sources, a later release or a rebuilt image (`run.code_changed`;
  `--accept-code-change` continues on purpose and says so in the session's notes).
- **Certification and audit**: `cubeproof certify` and the independent
  `tools/certify_min.py`, which must agree byte for byte; `cubeproof audit` and
  `cubeproof verify-retained`. Certificates of the size of the campaign of the 59 formulas
  (about 130 MB at its start) can be planned from and audited.
- **The claim gate** (`faces12-campaign claim`): the SHA-256 of the cake_lpr and CaDiCaL
  binaries of the release image are pinned (`faces12_campaign.pins`); the claim requires the
  admitted checkers to be that cake_lpr or accepted by hash, and names the checkers, the solver
  and the cubeproof sources of the records the certificate uses.
- **Commands**: `cubeproof` (`bundle import`, `campaign create`, `shard`, `run`, `handoff`,
  `status`, `certify`, `evidence package`, `journal verify`, `journal repair`, `audit`,
  `verify-retained`) and `faces12-campaign` (`formulas`, `campaign init`, `campaign prefixes`,
  `run`, `shard`, `handoff`, `certify`, `audit`, `status`, `claim`, `model`, `maps`,
  `selftest`, `release bundle`, `release verify`, `release provenance`, `release docs`).
- **The release image and the host wrapper**: `docker/release/` (`linux/amd64`, pinned CaDiCaL
  and cake_lpr) and `pipeline/faces12-worker.sh`.
- **The specification, schemas and contract corpus**: [SPECIFICATION](docs/SPECIFICATION.md),
  `schemas/` and `tests/contracts`.
- **Documentation**: the guides and references under `docs/`, among them what cannot be changed
  after a campaign is created ([RUNNING](docs/RUNNING.md)), the claims ledger
  ([CLAIMS](docs/CLAIMS.md)) and the [design decisions](docs/decisions/README.md).
- **Licenses**: the code and the data under the MIT license, the article under CC BY 4.0
  ([README](README.md#license)).
