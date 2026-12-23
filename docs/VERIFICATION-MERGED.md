# Checking the Dec23 formalization

The [two statements](../lean/Challenge.lean) concern return probabilities
on a fixed trace and a random flow on a five-dimensional trace. The
[implementations](../lean/Solution.lean) use the construction in
[BRW.MergedMain](../lean/BRW/MergedMain.lean). The declaration ledger also
covers results outside the dependency closure of the two theorems.

## What can be checked locally?

| Question | Evidence and its limits |
| --- | --- |
| Does the committed tree contain precisely the intended project? | [Preflight](../lean/tools/preflight.py) reads Git blobs, mode bits and file sizes. It checks the pins, licence text, metadata, module headers and consistency of the shared statement vocabulary. |
| Do the numbers in the text correspond to the paper? | [Scope](../evidence/scope.tsv) gives the two document hashes, labels, PDF pages and TeX lines. [The inventory](MERGED-INVENTORY.md) excludes the disabled appendix. |
| Which Lean declarations implement each argument? | [The ledger](MERGED-MAP.md) records the correspondence. The source anchors come from Lean's imported declaration ranges. A label may require several lemmas, and the same lemma can serve several labels. |
| Do the proofs elaborate, and what do they use? | A serial Lean build records each compiler exit, including warnings. A separate Lake build tests project resolution. The generated audit reads private proofs and tests transitive axioms and selected dependency paths. |
| Does the proof match the standalone statement? | Comparator compares the two exported targets. A local run of the default kernel and a verified con-ron replay check the solution export. These are separate from the registry's own checks. |

The evidence checks below target this revision. Re-run them after any change
to sources, pins, the proof ledger or the compared statements. A file hash
can detect a mismatch with a record. It cannot authenticate the record or
replace independent proof checking.

## Inspect a checkout without building Lean

Use a clean checkout, Python 3.11 or later with PyYAML, Git and Poppler's
`pdftotext` on the search path. Run the commands from the repository root.
Python's UTF-8 mode also works with a Windows console.

```sh
python -X utf8 lean/tools/verify.py --static
python -X utf8 lean/tools/serial.py --plan Solution
python -X utf8 lean/tools/serial.py --plan MergedAudit
```

The first command checks the tracked tree, the paper inventory, both
upstream inventories, the module port, the source scan and the generated
audit. The other two commands show the actual build order for the result
and the wider audit. They need no package checkouts. With the packages
present, pass `--packages lean/.lake/packages` to the first command to
compare the toolchain, Mathlib manifest and Git revisions as well.

[Port check](../lean/tools/port_check.py) recomputes the [normalized source
digest](../evidence/port.json) of the migrated BRW modules. The normalization
is in the script. It removes the module and visibility directives, blank
lines and a small number of named non-proof edits. The two construction
theorems now live under `BRW.Construction` to leave their original public
names available in `Solution`. The port gives formerly private cut encodings
and radius helpers distinct namespaces to prevent shadowing. Ten local
macros in the gluing argument now look up public names before falling back
to the originating private names. The source comparison checks the
namespaces, modules, macro calls and proof bodies. The three audit modules
are checked separately.
The pre-port comparison also checked that the old ledger queries were
retained. Repeating that side of the comparison requires a local pre-port
commit. That history is outside the standalone source snapshot.

[Upstream check](../lean/tools/upstream.py) reconstructs the original Git
blob identifiers of the copied files, including the upstream legal texts.
For LatticeProb it reverses the documented header changes. For
BranchingProcess it checks the bytes directly. [The list](../evidence/upstream.tsv)
pins both revisions. With local copies of the upstream projects, supply
`--lattice-probability PATH --branching-process PATH` to that script to
compare the list with the two Git trees.

## Rebuild the proofs

The [toolchain](../lean/lean-toolchain) and the [manifest](../lean/lake-manifest.json)
must match. From `lean/` run `lake exe cache get` if the dependencies are
not built yet. The ordinary command for all configured targets is
`lake build`. Use a fresh checkout for an independent build. No project
build products are distributed with the source.

For the monitored build, run the following individually from the repository
root with the pinned dependencies present. They share an exclusive lock
under `lean/build/`. Keep them serial.

```sh
python -X utf8 lean/tools/serial.py Challenge
python -X utf8 lean/tools/serial.py --all MergedAudit
python -X utf8 lean/tools/lake_build.py
```

* The direct driver sets `-j 1 -M 4000` for each Lean process. The default
  Windows working set limit is 3,840 MiB. It waits for headroom before
  launching a job and stops at 78% sampled total physical memory use.
  The two expected placeholder warnings belong to `Challenge` alone.
* The direct build uses `lean/build/lean/`. Each cache tag covers the
  toolchain version, the manifest, the file and the input signatures of
  its project imports. It also checks the bytes of `.olean`,
  `.olean.private`, `.olean.server`, `.ir` and `.ir.sig`. A source change
  invalidates dependent modules.
* The Lake driver uses `lean/.lake/build/`. It runs `lake --no-cache build`
  with `LEAN_NUM_THREADS=1` and checks for all module outputs. The Windows
  process guard limits the number of concurrent children, monitors resident
  memory and stops at 77% sampled system usage. The Linux driver monitors
  `/proc/meminfo`. Windows working set limits do not apply on Linux.
* These limits concern local diagnostics. Observed peaks are samples across
  the whole machine, including other processes. They do not predict the
  registry's resource consumption.

## What the audit reads

[The generated audit](../lean/BRW/MergedAudit.lean) directly imports each
proof-side module with `import all`. This exposes proof bodies for inspection
under Lean's module system. The statement placeholders are absent from the
import graph. [The verifier](../lean/BRW/MergedVerifier.lean) performs three
checks.

1. Each declaration in the ledger must resolve, with a source module and
   declaration line. Lean prints its type and its transitive axioms.
2. [The route checks](../lean/BRW/MergedRoutes.lean) walk the constants in
   the actual proofs and types. They require specified intermediate results
   and reject listed shortcuts. The traversal follows project modules only.
   For each public result it keeps the set reached, including the starting
   theorem. Counts include definitions, types and generated constants. A
   declaration can occur on both routes, on one, or on neither. For example,
   an independent argument for a supporting claim can be checked in the
   ledger even when neither proof uses it. Module imports alone do not
   determine these sets.
   [FinalAudit](../lean/BRW/FinalAudit.lean) preserves additional earlier
   dependency tests.
3. Every constant in each imported project module, including private and
   compiler-generated constants, is checked with `Lean.collectAxioms`.
   The verifier rejects a new axiom and every dependency outside `propext`,
   `Classical.choice` and `Quot.sound`. This includes `sorryAx` and
   `Lean.ofReduceBool`. The generated audit driver itself is compiled last.

[The separate source scan](../lean/tools/proof_scan.py) removes comments,
ordinary strings and `#print axioms` queries before checking the proof tree.
The scan can find accidental placeholders. It cannot establish axiom safety
on its own.

## Reconstruct the per-module evidence

After the successful proof build, repeat `serial.py --all MergedAudit` with
the unchanged inputs to obtain a compact final run log. The driver prints
the log path. Use that same filename in place of `RUN.log` below and a
fresh output directory in place of `OUT`.

```sh
python -X utf8 lean/tools/serial_evidence.py --all lean/build/logs/RUN.log --index OUT/proofs.tsv --transcript OUT/proofs.jsonl
python -X utf8 lean/tools/serial_check.py lean/build/logs/RUN.log OUT/proofs.tsv OUT/proofs.jsonl
python -X utf8 lean/tools/merged_audit.py --transcript OUT/proofs.jsonl --signatures
```

The first command requires all five tagged outputs for each module. It
selects a direct, successful compiler job with matching sources, imports,
toolchain and dependency pins for every cached entry. A completed job can
come from a session stopped later. Its recorded exit is the exit of that
particular Lean process. The index stores the selected session and job,
source and artifact digests, warning count, elapsed time and sampled peak.
The JSON lines contain the corresponding diagnostics with LF line endings.

The second command checks those records without loading the compiled
artifacts. The third checks the generated signature index and two tables
of actual proof dependencies. When updating the manuscript or proofs,
review the ledger and audit source first. Maintainers can then add
`--sync` to the last command to refresh the derived indexes. Keep the
previous build logs. Always run the checks against the new inputs.

## Compare the two exports

Run only on trusted source and dependencies. The command below deliberately
uses local tools without a sandbox. It cannot certify the isolation, resource
limits or tool revisions of the registry service.

```sh
python -X utf8 lean/tools/replay.py --local-no-sandbox
```

The default uses the checked serial outputs. Use `--lake` immediately after
a fresh successful Lake build to choose the Lake outputs instead.
[The driver](../lean/tools/replay.py) compiles the statement on a path
containing only Lean and the pinned dependencies, with a fresh module alias
for the export. The direct source dependencies are Init and Mathlib. It
exports the two target names from each side, checks the exported axioms,
runs the toolchain's Comparator with the default kernel, and calls con-ron
in verified mode with one worker. NanoDa is advisory. The raw exports and
stage logs stay under `lean/build/replay/`. The summary records byte counts
and digests for the specific exports. Repeated exports can differ in the
fresh alias and internal names.

An independent human reader must still decide whether the statements and
the ledger capture the mathematics of the manuscript. See the
[handover](../HANDOVER.md) for the outstanding review and release steps.
