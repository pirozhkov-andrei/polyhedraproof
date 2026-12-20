# Auditing

Check the release first, then a published campaign. The release checks establish the
software's tested behavior, and a campaign audit checks the evidence of a computation. Why each
step matters is explained in [TRUST](TRUST.md). The normative rules of certification and audit
are in the [SPECIFICATION](SPECIFICATION.md) (SPECIFICATION §10, §11).

The computation of the 59 formulas, on which Theorem A of the article rests, is published with
its campaign, journals, certificate and the author's audits
([doi:10.5281/zenodo.24678754](https://doi.org/10.5281/zenodo.24678754)). The section
[The campaign of the 59 formulas](#the-campaign-of-the-59-formulas) below is the route to check
it, from the files to computing it again. The general procedure, for any campaign,
is in [A campaign](#a-campaign). The data of the
[pilot computation](../STATUS.md#the-pilot-computation), a rehearsal campaign of two formulas
with release 1.0.0rc1, can be checked the same way with the image of that release. The pilot is
not part of the result.

## The release

1. **Read [STATUS](../STATUS.md)** for what is tested and what has not been done, and
   [CLAIMS](CLAIMS.md) for the evidence and limits of each claim.
2. **Run the checks** from a source checkout (`make install-dev` first):

   ```sh
   make lint               # style, types, the claims ledger, article labels and relative links
   make test-architecture  # package boundaries, transitive imports, configuration, release list
   make test-fast          # the fast tests of the three packages and of the shared suites
   make test-installed     # wheels and sdists in clean environments outside the checkout
   ```

   `make test-all` runs every supported test, including the ones that need the pinned CaDiCaL
   and cake_lpr, and only inside the declared Linux test image
   (`bash docker/test/run.sh build`, then `bash docker/test/run.sh run` from a full clone of the
   source). A green `make test-fast` does not give the same assurance: it skips the tests
   that need the real tools. The suites crash their fake tools hundreds of times: on a host
   whose `kernel.core_pattern` pipes crashes to `systemd-coredump` or `apport`, set
   `sudo sysctl -w 'kernel.core_pattern=|/bin/false'` first, or the crash handlers can take
   the machine's memory ([RELEASE](RELEASE.md#2-the-complete-test-run-and-the-article)).
3. **Check the image.** `bash docker/release/validate.sh /path/outside/the/checkout/validation`
   builds the release image twice without cache and compares the hashes of the tools, the
   helper, their sources, the three wheels, the source archive, the 59 formulas, every
   installed file and the release provenance document without its time of recording; it
   then runs the image's `selfcheck`, the tests of the image and of the wrapper, and a
   two-worker run in containers of the image with crashes, a handoff, certification and a
   strict audit ([RELEASE](RELEASE.md)). The `validate.sh` of `v1.0.0` and `v1.0.1` must run as
   a user with UID 1000: its two-worker run starts its workers through the wrapper of that
   release ([RUNNING](RUNNING.md#the-workers-user)). Image IDs, layer timestamps and sdists are
   not compared.
4. **Check the formulas and the controls.**

   ```sh
   python3 -m faces12_campaign selftest          # identities, corpus and map 1
   python3 -m faces12_campaign formulas --check  # all 59 pinned hashes
   python3 -m faces12_campaign maps              # recompute the census (minutes)
   ```

5. **Read the article**, [`paper/faces12-en.pdf`](../paper/faces12-en.pdf).
   [THEORY_MAP](THEORY_MAP.md) links numbered statements to code and tests where available.
   The tests check the implementation. For the cube trees defined in `lean/K12/Steps/Cubes.lean`,
   Lean proves Theorem 9.9 (paper: thm:coverage). For Lemma 9.10 (paper: lem:closure), it proves
   that a closed cube is refuted. The statement of `Closed.exists_tree` requires the leaves to
   belong to the set `R` of refuted cubes but does not assert that the splits belong to the
   recorded set `S`.

   For the Lean proof of Theorem A from Proposition B, read the
   [definitions it rests on](../lean/README.md#what-it-rests-on), run `make lean-verify` and
   check for warnings about skipped comparisons. For an
   [additional check of the two theorems](../lean/README.md#independent-check), run
   `lake comparator` in `lean/` in a separate clean checkout. This does not repeat the hash
   comparison.
6. **Read what no test can check.** [CLAIMS](CLAIMS.md) marks the statements that have a
   proof and no test, and the limits of the tests that exist: the proofs in the article, the
   conventions the reference encoder shares with the encoder, the scope of the hypotheses
   (H1) to (H3) (Hypothesis 2.2, paper: hyp:H), and the citations marked open
   ([SOURCES](SOURCES.md)).

## A campaign

The commands below use the release image's command names. Outside that image,
replace `cubeproof` by `python3 -m cubeproof` and `faces12-campaign` by
`python3 -m faces12_campaign`; the packages do not install console scripts.
The [full campaign walkthrough](RUNNING.md#full-campaign-on-one-host) provides a
Docker function for running these commands with consistent paths and pinned tools.

A campaign is the complete obligation: the 59 formulas, each closed at its empty cube
([RUNNING](RUNNING.md)). What you audit is an **evidence directory**: the campaign, its
bundles, snapshots of the journals, the certificate and a manifest `evidence.json` that
lists every file with its size and SHA-256 (`cubeproof evidence package`). Take the
following from the publication and compare them with what you hold: the campaign ID, the
SHA-256 of the certificate and of each journal head, the image digest and the hashes of the
tools. A journal's chain cannot show that its tail is complete; only a head you obtained
independently can.

Two different SHA-256 values describe one certificate. The manifest and the
`certificate_file_sha256` that `cubeproof evidence package` prints are the hash of the file
`certificate.json` as written, the number `sha256sum` prints. The `certificate_sha256` of an
audit report, and the default seed of an audit, is the document hash, which excludes the
final line feed of the file: `head -c -1 certificate.json | sha256sum`. Say which of the two
a published number is.

1. **Certify twice.** The main certifier recomputes the certificate from the evidence, and
   the independent one does it without sharing any code:

   ```sh
   cubeproof certify --evidence EVIDENCE/evidence.json -o certificate.json
   python3 tools/certify_min.py certify --campaign EVIDENCE/campaign.json \
       --journals EVIDENCE/journals/worker-a.jsonl EVIDENCE/journals/worker-b.jsonl \
       -o certificate-min.json
   python3 tools/certify_min.py compare certificate.json certificate-min.json
   ```

   Exit 0 means PROVED; 1, OPEN; 2, a model; 4, an integrity failure, including a packaged
   certificate that its journals do not produce. Both should write the same bytes. If they
   differ, one of them has a defect: do not publish before it is explained.
2. **Read the certificate, not only its verdict.** `open` and `formula_open` list the work that
   remains; `not_admitted` lists attempts made with tools the campaign does not admit (their
   models and anomalies still count); `models` and `anomalies` must each be examined and
   resolved ([COMPUTE](COMPUTE.md)); `machinery` shows which binaries, platform and limits made
   each used leaf. Its `runtime.image_digest` is `null` in every journal the command line
   writes, inside the release image as well: a container cannot read the digest of its own
   image. The field therefore does not identify the image; the image digest is the one you take
   from the publication and check with Docker. A journal names its worker and no machine. A
   bounded run may close a nonempty requested root (a pilot root) while the
   certificate stays OPEN: that is not a proof of the formula (Remark 9.12,
   paper: rem:pilotroot).
3. **Choose the verification you can afford.** The certificate is an attestation: it says
   what the journals claim, not that anybody checked a proof afterwards. Either route below
   verifies leaves independently, and the cost of either grows with the number of leaves it
   covers.
4. **Recompute leaves** with the tools of the campaign, in the release image whose digest
   you checked (`IMAGE` is the tag or digest of that image):

   ```sh
   docker run --rm --init --network none --user "$(id -u):$(id -g)" -v "$PWD/audit-io:/io" \
       "$IMAGE" audit --evidence /io/evidence/evidence.json --sample 50 \
       --seed 1111111111111111111111111111111111111111111111111111111111111111 \
       --results /io/audit/results --work /io/audit/work --worker auditor-1
   ```

   The entry point supplies the pinned solver, checker and helper explicitly. Without Docker,
   pass `--solver`, `--checker` and optionally `--helper` yourself and use the same binaries
   the campaign pins. `--results` and `--work` are the audit's own directories, never the
   evidence; the evidence is only read.
5. **Check retained proofs**, if somebody kept them (`retain` mode):

   ```sh
   cubeproof verify-retained --campaign campaign.json --journals worker-a.jsonl \
       --proofs-root /data/results-worker-a --results verify/results --work verify/work \
       --worker verifier-1 --checker /path/to/cake_lpr
   ```

   Every committed retained reference of the journals is expected; a missing, corrupt or
   rejected proof is an integrity failure (exit 4), and nothing is skipped because its file
   is absent. A report that lists `unretained` leaves says that those leaves are not covered
   by it.
6. **Check the application claim.**

   ```sh
   faces12-campaign claim --evidence EVIDENCE/evidence.json --review review.json \
       --article paper/faces12-en.tex
   ```

   It recertifies, requires PROVED for exactly the 59 published formulas and a resolution
   for every anomaly, and prints a conditional statement until the review attests the
   enumeration, the encoding and the reduction with verified artifacts
   ([COMPUTE](COMPUTE.md)). The review is a human attestation, not a signature.

## The campaign of the 59 formulas

The dataset [doi:10.5281/zenodo.24678754](https://doi.org/10.5281/zenodo.24678754) holds the
campaign document with its 59 bundles, the 59 journals, the certificate, the author's audits and
their seeds, and a README whose section *How to check* gives every command of the steps below.
All steps run on Linux x86-64 with Docker, in the release image of release `v1.0.0`, the one that
ran the computation, except the independent certifier, which needs only Python 3.10 or newer.
Use that image, not the one of a later release. The version number is part of the cubeproof
sources, so a strict audit in the image of any later release reproves the leaves refuted by unit
propagation instead of matching them, and exits with code 1.
You can stop after any step. Compare what you obtain with the identifiers of
[STATUS](../STATUS.md#the-computation), which the article repeats in its appendix B.

| Step | What it establishes | Cost |
|---|---|---|
| 1. `sha256sum -c SHA256SUMS` in the directory of the dataset | the files are the published ones | seconds |
| 2. Download the image file (the `.tar` file) from the assets of the GitHub release `v1.0.0` or from the software record [doi:10.5281/zenodo.23491042](https://doi.org/10.5281/zenodo.23491042), check its SHA-256 (`547a5556…`), `docker load` it, check its image ID (`docker image inspect -f '{{.Id}}' IMAGE`) and run `selfcheck` as the image's own user (without `--user`). The ID is `sha256:2af5b638…39d7` with the containerd image store or `sha256:0b368026…5ce2` with Docker's classic image store ([STATUS](../STATUS.md#the-computation) gives both in full) | the image is the one the workers ran, and its tools are the pinned ones | minutes |
| 3. Recertify: `cubeproof evidence package` of the 59 journals, then the independent `tools/certify_min.py`, run from the unpacked source archive of `v1.0.0` (in the assets of the release), on the same journals | both certifiers recompute the verdict PROVED and the certificate file `1e82e2ff…` byte for byte from the journals | `evidence package` takes hours and at least 16 GB of memory, `certify_min.py` about ten minutes and about 24 GB |
| 4. Recompute the leaves of one formula: an evidence package of its journal and `cubeproof audit --sample N --seed S` with a seed of your own | the selected leaves are refuted anew, and their proof hashes reproduce the records | 50 leaves took from 0.4 to 3.9 CPU hours on an AMD EPYC 7B12, with about 2 GB of memory |
| 5. Recompute a sample of the whole campaign: `cubeproof audit` on the package of step 3 with `--sample N` | the same, for leaves drawn from all 1,385,631 | at least 16 GB for the package of step 3, and per leaf as in step 4 |
| 6. Compute again: a new campaign of the 59 formulas, run in parallel ([RUNNING](RUNNING.md#full-campaign-on-one-host)) | Proposition B anew, from checked refutations made on your own machines, without any record of the published journals | about 34,000 CPU hours with the default policy, spread over as many cores and machines as you have |

**An audit is meant for a sample.** It checks one selected leaf after another, and it has no
option to run leaves in parallel or to divide its selection between machines. `--all` on one of
the large formulas of this campaign therefore runs for weeks: the largest, of map 59, needs
about 1,350 CPU hours, that is about 56 days in one process, and 59 audits side by side would
take about two months. To check the whole computation without its records, compute again instead
(step 6). A new campaign of the 59 formulas runs its leaves in parallel (`--jobs` on each
worker, one worker per machine), and its certificate proves Proposition B with refutations
checked on your own machines, so it does not rely on any record of the published journals. It
can reuse the root splits of the dataset (`prefixes.json`, with `campaign init --prefixes`). It
costs about 40 % more than recomputing the leaves, because attempts that run out of time are
split again, and its tree may differ from the published one, so it confirms the result, not the
individual records. A strict audit of a sample does the latter. Either way the software is the
same, so the reduction, the encoder and the certifiers (items (i) to (v) in
[STATUS](../STATUS.md#what-the-result-rests-on)) are not checked again. Run in `retain` mode, a
new campaign also keeps its proofs (about 110 TB) for checking without the solver.

The dataset README numbers its steps from 0. Its steps 0 and 1 are the steps 1 and 2 here, its
step 2 unpacks the files, and its steps 3 to 5 are steps 3 to 5 here. In the commands,
`IMAGE` is the image loaded in step 2 (the tag that `docker load` prints, or its ID), `SRC` the
unpacked source archive of `v1.0.0`, and `io` the directory into which the campaign, the
journals and the certificate of the dataset are unpacked. The commands below mount only `io`, so
they run under any UID: the UID 1000 requirement of the wrapper of `v1.0.0` and `v1.0.1`
concerned only the volumes of a worker started by that wrapper
([RUNNING](RUNNING.md#the-workers-user)).

```sh
f12() { docker run --rm --init --network none --cap-drop ALL --security-opt no-new-privileges \
          --user "$(id -u):$(id -g)" -v "$PWD/io:/io" "$IMAGE" "$@"; }
# step 3: must print "verdict":"PROVED" and the certificate_file_sha256 of the certificate
f12 cubeproof evidence package --campaign /io/campaign.json \
    --journals $(cd io && ls returns/w9*/journal.1.jsonl | sed 's|^|/io/|') -o /io/evidence/all
# step 3, the independent certifier (Python 3.10+), from the unpacked source archive SRC
python3 -I "$SRC/tools/certify_min.py" certify --campaign io/campaign.json \
    --journals io/returns/w9*/journal.1.jsonl -o certificate-min.json
cmp certificate-min.json io/certificate.json && echo identical
# step 4, for map 7 (journal w907) and a seed of your own
K=map07 W=w907 SEED=$(head -c 32 /dev/urandom | sha256sum | cut -c1-64)
f12 cubeproof evidence package --campaign /io/campaign.json \
    --journals /io/returns/$W/journal.1.jsonl -o /io/evidence/$K
f12 cubeproof audit --evidence /io/evidence/$K/evidence.json --sample 50 --seed $SEED \
    --results /io/audit/$K/results --work /io/audit/$K/work --worker my-audit-$K
```

Worker `w9NN` computed the formula of map NN. The certificate of a one-journal package is `OPEN`,
because the other 58 formulas have no journal in it. The audit draws its sample from the refuted
leaves of the one formula that is closed. Exit 0 means that every selected leaf is
`HASH_MATCHED`, and the report is `io/audit/$K/results/audit-report.json`. To make the selection
independent of yourself as well as of the author, publish the seed (or a hash of it) before you
start, or take it from a public random source of a later date. A report of such an audit, sent
to the author or published, is the contribution [COMPUTE](COMPUTE.md#recompute-leaves) asks for.

**What `faces12-campaign claim` prints.** For these data the claim gate of the release does not
print Theorem A. It states the article's conclusion unconditionally only with a review file in
which a named person attests the enumeration, the encoding and the reduction, and no such file
has been written ([STATUS](../STATUS.md#what-has-not-been-done)). With a review file that leaves
those obligations outstanding, it recertifies the evidence, prints a conditional statement of
computational support and exits 1. That is the expected outcome, not a failed check: the
computational part is established by steps 1 to 5, and the reduction by the article.

**Differences from the dataset README.** The README of the dataset was written before the
documents of this repository and cannot be changed without a new version of the record. Where
they differ, the numbers here and in the article are the ones recomputed from the journals:

- It gives 3,407 CPU hours for the AMD EPYC 9V74. The journals give 3,406.48, which the article
  and [STATUS](../STATUS.md#the-computation) round to 3,406.
- It calls the author's audits the *organizer's audit*. They are the same audits.
- The scripts in `audits.tar.gz` that ran the audits mention a secret and a plan of a private
  registry. The seeds were derived from that secret, which is not published, and the scripts
  read only the derived seeds. Those seeds are in `audit-seeds.tsv` of the dataset, so the
  selection can be checked without the secret. The seeds were chosen by the author, as said
  above.

## Strict audit and reproof

`cubeproof audit` first binds the certificate to the exact journal prefixes it names
(records appended later are never read), recomputes the certificate and refuses to go on if
it differs. It then regenerates each selected leaf from the bundle and the cube, runs the
recorded solver **without a time limit** (an audit never splits and never swaps a tool), has
the admitted checker check the new proof, and compares.

| Status | Meaning |
|---|---|
| `HASH_MATCHED` | The same execution profile produced the same proof bytes, and the new proof was checked: the leaf is verified now and reproduced |
| `MISMATCH` | The same profile produced other bytes. The leaf may still be verified, but something differs from the record, which needs an explanation |
| `REPROVED_UNSAT` | Another profile (solver binary, options, platform, libc) produced a checked proof. The leaf is verified now; nothing is reproduced |
| `NOT_COMPARABLE` | The source solver or profile is not available and no reproof was made |
| `OPEN` | The new run exhausted a resource |
| `FAILED` | A tool failed, the new proof was rejected, or the solver found a model of a leaf the certificate used (an inconsistency, never `NOT_COMPARABLE`) |

`--comparison strict` (the default) exits 0 only when every selected target is `HASH_MATCHED`.
`--comparison reprove` never exits 0, and its report says that its guarantee is a new proof, not
a historical match. Strictness depends on determinism of the pinned CaDiCaL under one execution
profile; if it fails, the report shows it as `MISMATCH`, which has to be explained before the
campaign is relied on (SPECIFICATION §11.3). Run a strict audit in the same image (or an
identical build) as the campaign, with the campaign's solver binary and options. A `unit` leaf
is compared by its unit algorithm and `cubeproof_sha256`: the unit leaves recorded by another
release (a journal continued with `--accept-code-change`) are reproved, not matched, by a strict
audit, which then exits 1 for them.

## What a sample shows

`--sample N` selects the N used leaves with the smallest `SHA-256(seed NUL node_id)`
(`N` is clamped to the population, and the report states the population and the number
selected). The default seed is the document hash of the certificate (above); to fix the
selection in advance, publish an explicit `--seed` before you start. `--sample` takes a count,
not a fraction: a sample of 5 % of the leaves is `ceil(population/20)` leaves. A sample
verifies the leaves it selected and nothing else. The report gives counts, not a statistical
bound on the rest. Only `--all` with every target `HASH_MATCHED` (strict) or verified
(reprove) covers the whole certified tree. An audit whose population is empty is not a
success: it reports an empty, OPEN audit and exits 1.

An audit runs to completion in its own results directory; restarting there continues the
same plan and refuses a different selection (`audit.plan_changed`): use a new directory for
a new selection.

## What does not count

- A journal, certificate or evidence directory you did not recompute: it records that a
  checker once said so, somewhere else.
- A sample, for the leaves it did not select.
- A `REPROVED_UNSAT` as a reproduction of the original proofs.
- The agreement of the two certifiers as evidence that the journals are honest.
- Anybody else's audit results directory, resumed.
- The solver's own answer, which is never evidence.
