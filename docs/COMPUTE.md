# How to help

The computation of the 59 formulas has been carried out, and together with the article's
reduction it proves Theorem A ([STATUS](../STATUS.md#the-result)). What helps most now are
checks made by somebody other than the author, of the parts listed under
[what the result rests on](../STATUS.md#what-the-result-rests-on). To offer one, or to report
what you found, write to the author (the address is on the first page of the article) or open an
[issue](https://github.com/pirozhkov-andrei/polyhedraproof/issues) in the repository.

## Review the mathematics

The reduction from polyhedra to the 59 formulas (Sections 2 to 9, paper: sec:polyhedra to
sec:formula) consists of written proofs, and it is also formalized in Lean
([below](#formalization)). It can be reviewed in three separate parts, which are also the three
obligations of [the claim review](#the-claim-review):

- **The reduction**: the hypotheses (Hypothesis 2.2, paper: hyp:H), general position
  (Theorem 4.2, paper: thm:genpos), the sign dictionary and the layers (Sections 5, 6 and 7,
  paper: sec:dictionary, sec:chirotope, sec:geometric), the gauge (Corollary 8.2,
  paper: cor:gauge) and the formula (Theorem 9.2, paper: thm:necessity).
- **The enumeration**: the list of the 59 maps (Theorem 3.8, paper: thm:59), its recomputation
  and its comparison with the published list ([SOURCES](SOURCES.md)).
- **The encoding**: that the formulas the release builds are the ones the article defines. The
  [theory map](THEORY_MAP.md) links statements to code and tests where available. The reference
  encoder in `tests/reference`, written from the article, checks the clauses of each formula.

A reviewer who has checked one of these parts can record it in a review file for
`faces12-campaign claim` (below), together with an artifact such as a written report. The gate
states the article's conclusion unconditionally only when all three parts are reviewed. The
command does not take the Lean proof into account: a part counts as reviewed only when the review
file says so.

## Recompute leaves

The proofs of the computation were checked once, on the machines that ran it, and then deleted.
The author has recomputed 3,450 of the 1,385,631 leaves
([STATUS](../STATUS.md#the-authors-recomputation-of-a-sample)). A strict audit by somebody else,
with a seed the author did not choose, verifies its leaves independently of the original records
and of the author's choices, and it compares each new proof with the recorded one.
[AUDITING](AUDITING.md#the-campaign-of-the-59-formulas) gives the steps. An audit is meant for a
sample: it checks one leaf after another, and 50 leaves of one formula took from 0.4 to 3.9 CPU
hours. To check the whole computation without its records, [compute again](#compute-again)
rather than audit all leaves, which would take about two months even with one audit per formula
side by side.

Send the audit report, the seed and how it was fixed. A report with every leaf `HASH_MATCHED`
reproduces the records, and any other status needs to be looked at.

## Formalization

The [Lean 4 proof](../lean/README.md) derives Theorem A from Proposition B. It covers the
reduction, including completeness of the case list and necessity of the formulas for the 59 maps.
To review this proof, compare the definitions in `lean/K12/Defs/Polyhedron.lean` and their
dependencies with Theorem A. To check the hypothesis, read `PropB` and the definitions of
a satisfiable formula: `Cnf.Satisfiable`, `Cnf.Eval` and `litValue`, the truth value of a literal.
Then examine how `Cnf.toDimacs` and `lean/scripts/check_hashes.sh` link those formulas to the
computation. The [Lean README](../lean/README.md#what-it-rests-on) lists the files.

Run `make lean-verify` to check the reduction and the formula hashes. To conclude Theorem A,
you also need the computational evidence for Proposition B. The article's own proofs, the
Python encoder's agreement with the article and the comparison with the published list of maps
require separate review.

Of the computation, only the checker cake_lpr is formally verified; the two certifiers are not.
A verified certifier of cube-tree coverage, or a check in Lean of the cube trees and of LRAT
refutations of the leaves, would remove more items from the list of what the result rests on.

## Compute again

The direct way to check the whole computation without relying on its records is to run it
again. A new campaign of the 59 formulas proves Proposition B with refutations checked on the
machines of whoever runs it, without any record of the published journals, in about 34,000 CPU
hours that can be spread over as many cores and machines as are available
([AUDITING](AUDITING.md#the-campaign-of-the-59-formulas), step 6). It refutes the leaves of its
own tree, so it does not verify the published leaves one by one: a strict audit does that, for
the leaves it selects. In the computation a formula took from 107 to 1,989 CPU hours (median
448), no solver used more than 351 MiB of memory and no check more than 1.0 GiB
([RUNNING](RUNNING.md#one-formula-on-one-machine)). [RUNNING](RUNNING.md) describes how a
campaign is created, divided between machines, backed up, certified and audited. Whether it is
complete is decided by `cubeproof certify`, not by any worker's exit code. Run in `retain` mode,
it also keeps its proofs for checking without the solver, if somebody can store them: the proofs
of the computation took 110 TB ([decision 0011](decisions/0011-three-proof-modes.md)).

No such campaign is being organized at present. To run one with others, or to take part, write
to the author (above): the shares, the campaign file and the return of the journals are agreed
beforehand.

## Models and anomalies

A model of a formula is an assignment that satisfies its clauses, which are necessary
conditions only; it is not automatically a geometric realization (Remark 9.4,
paper: rem:noconverse). If a certificate lists one, `faces12-campaign model --evidence
EVIDENCE/evidence.json` describes it in the article's vocabulary (brackets, orders, violated
clauses per layer, reflex corners) and exits 2. It is examined by a person, and a valid model
contradicts a completed proof of the same formula (`INCONSISTENT`, exit 4).

An *anomaly* (a claimed model that is not one, a rejected proof, a malformed split) does not
invalidate an otherwise complete proof tree, but it stays in the certificate. Before any
application claim, every anomaly needs a written resolution in the claim review.

## The claim review

`faces12-campaign claim --evidence EVIDENCE/evidence.json --review review.json --article
paper/faces12-en.tex` recertifies the evidence and reads a review file of format
`faces12-claim-review-1`, whose fields are listed in the [application
guide](faces12/application.md#the-claim). The review is a human attestation: it names the
reviewer, the certificate and article hashes, the checker hashes of the campaign, whether each
of the three obligations (`enumeration`, `encoding`, `reduction`) is reviewed (with a verified
artifact) or still open (status `outstanding`), and the resolution of every anomaly. The
command prints a conditional statement of computational support while any obligation is still
open, and the unconditional article conclusion only when all three are reviewed with artifacts
that verify. Writing the file does not replace the mathematical review, and the review is not
a signature.
