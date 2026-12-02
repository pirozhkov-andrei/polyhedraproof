# Twelve pairwise adjacent faces

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.23434449.svg)](https://doi.org/10.5281/zenodo.23434449)
[![Data DOI](https://img.shields.io/badge/data-10.5281%2Fzenodo.24678754-blue.svg)](https://doi.org/10.5281/zenodo.24678754)
[![checks](https://img.shields.io/github/actions/workflow/status/pirozhkov-andrei/polyhedraproof/checks.yml?branch=main&label=checks)](https://github.com/pirozhkov-andrei/polyhedraproof/actions/workflows/checks.yml)
[![License: MIT](https://img.shields.io/badge/license-MIT-blue.svg)](LICENSE)
![Python 3.10+](https://img.shields.io/badge/python-3.10%2B-blue.svg)

Take a tetrahedron: four triangular faces, and **every face touches every other face** along
exactly one edge. Can you build a bigger solid with the same property?

Only one more example is known. In 1977 the Hungarian mathematician Lajos Szilassi found a
ring-shaped polyhedron with **seven** faces, each sharing exactly one edge with each of the six
others. Counting faces, edges and corners shows that the next candidate must have **twelve
faces** and wrap around **six holes**. Whether it exists has been an open question of
discrete geometry, listed as unsolved as recently as 2024.

**This project proves that it does not exist.** No polyhedron with twelve faces has every two
faces sharing exactly one edge and meeting nowhere else, as long as it is an ordinary
polyhedron: flat faces without holes, no two of them in one plane, and a surface that does not
pass through itself ([the precise statement](#the-precise-statement)).

![Tetrahedron with 4 faces and Szilassi polyhedron with 7 faces, each pair sharing exactly one edge. Under the hypotheses of Theorem A, there is no such polyhedron with 12 faces.](docs/images/neighbourly-faces.png)

## At a glance

<table>
<tr><td><b>The question</b></td><td>Can twelve flat faces form a closed surface where every face meets every other face along exactly one edge? Until now this was an open question, listed as unsolved in a 2024 paper in <i>Discrete &amp; Computational Geometry</i>.</td></tr>
<tr><td><b>The answer</b></td><td>No. This is Theorem A of the <a href="paper/faces12-en.pdf">article</a>.</td></tr>
<tr><td><b>The method</b></td><td>Each of the 59 possible combinatorial types becomes a Boolean formula that every realization of that type would satisfy. A SAT computation proves that none of the 59 formulas can be satisfied.</td></tr>
<tr><td><b>The computation</b></td><td>Each formula is split into a recorded tree of subcases, each of which fixes the values of some variables (cube-and-conquer). All 1,385,631 leaf cases are refuted by LRAT proofs, step-by-step refutations that a small program can check, using 34,225 CPU hours of solving and checking. The <a href="docs/GLOSSARY.md">glossary</a> explains the terms.</td></tr>
<tr><td><b>The check</b></td><td>Every case was checked, as it ran, by a proof checker whose own correctness is mathematically proved (110 TB of proofs, deleted after the check). Two separately written programs confirm that the cases cover all 59 formulas, and a sample of 3,450 cases was recomputed with identical proofs.</td></tr>
<tr><td><b>Open data</b></td><td>The complete record of the computation is <a href="https://doi.org/10.5281/zenodo.24678754">published</a>, so anyone can re-run any part of the check.</td></tr>
</table>

## What was built

- **The mathematics.** A reduction, written as a 32-page article, from the shape question to
  59 Boolean formulas: if any twelve-face polyhedron existed, one of the formulas would be
  satisfiable. Every statement of the article is linked to the code and tests that implement it
  ([theory map](docs/THEORY_MAP.md)).
- **The solver is never trusted.** A SAT solver searches each case and must hand over a
  step-by-step refutation, and only the verdict of a formally verified checker counts. Two
  separately written certifiers rebuild the coverage of every formula from the records and
  agree byte for byte.
- **Infrastructure that does not lose a case.** The campaign software, written in pure Python
  with no third-party dependencies, splits the work into independent shards, resumes on
  interruptible cloud machines and records everything in self-checking, hash-chained journals.
  Its general engine, `cubeproof`, accepts formulas unrelated to polyhedra. The
  [engineering overview](docs/ENGINEERING.md) is a ten-minute technical tour.

## The precise statement

The article, [*Twelve pairwise adjacent faces: a chirotope reduction and a computer-assisted
proof of non-existence*](paper/faces12-en.pdf), proves:

> **Theorem A** (computer-assisted). There is no closed embedded polyhedral surface in R³
> consisting of twelve simple planar polygonal disks with pairwise distinct supporting planes
> such that the intersection of any two of them is a single common edge of both.

In plain words, the conditions are those of an ordinary polyhedron: every face is a flat
polygon without holes, no two faces lie in one plane, the surface does not pass through itself,
and any two faces meet along one whole edge and nowhere else. These are the article's hypotheses
(H1)–(H3). If two faces may share two edges, other shapes become possible: surfaces with eight
faces of this kind are known ([Mizhaev](https://arxiv.org/abs/2609.17700) and
[Röst and Vígh](https://arxiv.org/abs/2609.32998)), and Theorem A says nothing about them
([STATUS](STATUS.md#scope)).

The question is recorded as open by [Arseneva et al., *Discrete Comput. Geom.*
2024](https://doi.org/10.1007/s00454-023-00537-6). The dual question, for twelve *vertices*, was
answered with a SAT solver by [Schewe, *Discrete Comput. Geom.*
2010](https://doi.org/10.1007/s00454-009-9222-y), but that answer does not carry over to faces.
A parallel project proved the case of *symmetric* polyhedra
([Moki & Julio, 2026](https://doi.org/10.5281/zenodo.23003257)), and Theorem A removes the
assumption of symmetry.

**How the proof works.**

- **A geometric reduction**, proved in the article. Such a polyhedron realizes one of 59
  combinatorial maps. Its face planes can be moved into general position, and the signs of the
  determinants of the twelve face planes and the plane at infinity then satisfy the Boolean
  formula of its map, one of **59 formulas** with 5,257 variables and 52,177 clauses each
  (Corollary 9.3 of the article).
- **A checked computation** (Proposition B of the article): all 59 formulas are unsatisfiable.
  They were split into 1,385,631 cases. For every case an LRAT refutation was accepted by the
  formally verified checker **cake_lpr**, and two separately written certifiers agree byte for
  byte that the cases cover every formula. The solver CaDiCaL only proposes proofs, and its
  answer alone is never accepted. The computation ran from 19 to 28 November 2026 with release
  `v1.0.0` and took 34,225 CPU hours of solver and checker.

**What it rests on.** The data are published
([doi:10.5281/zenodo.24678754](https://doi.org/10.5281/zenodo.24678754)): the campaign, the 59
journals, the certificate and the author's recomputation of 3,450 cases, each of which reproduced
its recorded proof. The proofs themselves, 110 TB, were checked and then deleted, so for each case
the evidence is the journal record in which the machine that ran the check states that cake_lpr
accepted the proof: an *attestation*. Anyone can regenerate and check any or all of the cases
with the published software and data. [STATUS](STATUS.md#the-result) states what the result
rests on, how each part is checked and what has not been done.

## Start here

| Your goal | Start with |
|---|---|
| Know what is proved and what the proof rests on | [Status](STATUS.md), then [trust](docs/TRUST.md) and [claims and evidence](docs/CLAIMS.md) |
| Understand the mathematical question and reduction | [Article](paper/faces12-en.pdf) and [theory map](docs/THEORY_MAP.md) |
| Check the computation yourself: recertify it, or recompute leaves with a seed of your own | [Auditing the campaign of the 59 formulas](docs/AUDITING.md#the-campaign-of-the-59-formulas) |
| Inspect the formulas and run small checks | [Quickstart](docs/QUICKSTART.md) |
| Evaluate the engineering without a geometry background | [Engineering overview](docs/ENGINEERING.md) |
| Help: review the reduction, recompute leaves | [How to help](docs/COMPUTE.md) |
| Run a campaign of the 59 formulas again, on one host or several, and recover from failures | [Running](docs/RUNNING.md), starting with the [full campaign on one host](docs/RUNNING.md#full-campaign-on-one-host) |
| Look up the normative behavior of the tools and file formats | [Specification](docs/SPECIFICATION.md) |
| Change the implementation | [Contributing](docs/CONTRIBUTING.md) and [architecture](docs/ARCHITECTURE.md) |

## The packages

The release consists of three distributions, versioned together
([decision 0009](docs/decisions/0009-three-distributions.md)):

| Package | What it is |
|---|---|
| [`cubeproof`](packages/cubeproof/README.md) | the generic prover: formula bundles, cube trees, bounded leaf work with pinned tools, journals, certification (checked against the independent `tools/certify_min.py`) and audit. It knows nothing about polyhedra |
| [`neighbourly`](packages/neighbourly/README.md) | the mathematics: maps, exact geometry, the encoding, the corpus of the 59 maps, and the CNF emission module `neighbourly.cnf` |
| [`faces12-campaign`](packages/faces12-campaign/README.md) | the application: the 59 formulas and their campaign, the description of models, the claim gate and the release integration |

The root distribution `polyhedraproof` is a meta-package that installs the three at the same
version. What the tools must do, and the formats of the files they read and write, is fixed by
the [specification](docs/SPECIFICATION.md), and the [architecture](docs/ARCHITECTURE.md) gives
an overview of it.

## How to help

The most useful contributions now are checks made by somebody other than the author: a
mathematical review of the reduction, of the enumeration of the 59 maps and of the encoder, an
audit of a sample of the leaves with a seed of one's own, and a second run of the whole
computation, which proves Proposition B again without relying on the published records (about
34,000 CPU hours, in parallel). [COMPUTE](docs/COMPUTE.md) explains each and what it would
establish.

## Requirements

Supported platform: Linux x86-64 (native, WSL 2 or a container)
([RUNNING](docs/RUNNING.md#support-matrix)). Formula generation and the checks without proof
search need Python 3.10 or newer, with no third-party Python runtime dependencies. Proof
production and checking also need util-linux, CaDiCaL and cake_lpr. The release image
`docker/release/Dockerfile` provides pinned builds of them (`linux/amd64`) and the wrapper
`pipeline/faces12-worker.sh` starts a worker with one command. [STATUS](STATUS.md) says which
checks run from a source checkout and which need the images.

An installed wheel includes the map data. Development checks and publication tools use a source
checkout.

## Use of generative AI

Generative AI assisted with mathematical review, software development and checking, English
exposition, and the scripts that deployed and monitored the workers of the computation on
rented machines. The author is responsible for the final claims, code and text. AI output is
not proof, independent peer review or formal verification. The result does not depend on the
deployment scripts: a leaf counts only through a check by cake_lpr recorded in a journal, and
the certificate can be recomputed from the published journals. The article includes the
disclosure and describes the computational checking protocol.

## License

Everything in this repository except the article is under the [MIT license](LICENSE): the
code, the data, the documentation and `paper/Makefile`. The article, `paper/faces12-en.tex`
and `paper/faces12-en.pdf`, is under the [Creative Commons Attribution 4.0 International
license](https://creativecommons.org/licenses/by/4.0/) (CC BY 4.0), not under the MIT license.

The upstream tools this project builds and runs keep their own licenses: CaDiCaL the MIT
license, cake_lpr the CakeML license (a BSD-style license). Pinning or building them does not
change those. The release image installs their license texts in `/opt/faces12/licenses` and
the sources it built them from in `/opt/faces12/sources`.

## Further documentation

Beyond the pages of the table above: [Reference](docs/REFERENCE.md) ·
[cubeproof commands](docs/cubeproof/cli-reference.md) ·
[faces12-campaign commands](docs/faces12/cli-reference.md) ·
[Glossary](docs/GLOSSARY.md) · [Sources](docs/SOURCES.md) ·
[Design decisions](docs/decisions/README.md) · [Release guide](docs/RELEASE.md) ·
[Reporting a soundness problem](docs/SECURITY.md)

Release **1.0.1**. The computation of the 59 formulas ran with release `v1.0.0`.
Author: Andrei Pirozhkov ([ORCID 0009-0008-6901-7843](https://orcid.org/0009-0008-6901-7843)).
[Repository](https://github.com/pirozhkov-andrei/polyhedraproof) · [License](#license) ·
[Citation metadata](CITATION.cff) · [Changelog](CHANGELOG.md).
