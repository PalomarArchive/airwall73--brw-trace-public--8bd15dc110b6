# Recurrence and transience of the spatial trace of critical branching random walk

Lean 4 formalization of the **unpublished manuscript revised 23 December 2026**
by Tianyi Bai, Xinxin Chen, Xinyi Li, Runsheng Liu and Yuval Peres.

[Manuscript (PDF)](paper/critical_brw_merged-Dec23.pdf) · [TeX](paper/critical_brw_merged-Dec23.tex) · [Statement](lean/Challenge.lean) · [Proofs](lean/Solution.lean) · [Metadata](lean/formalization.yaml)

**Draft under verification.** The status of this local export is separate from
any later manuscript revision, author sign-off or Palomar review.

## What is being proved?

Give each edge of a critical Galton–Watson tree conditioned to survive an
independent, uniform signed coordinate step in the integer lattice. The root
starts at zero. Identify particles at the same site and keep one copy of each
traversed bond. This gives the **trace** $H$. Two visited sites can be neighbours
in the lattice without being joined in $H$.

Fix that graph and run a new simple random walk, starting at zero and choosing
a uniformly random distinct neighbour at each step. Assume the offspring law
has mean one and strictly positive, finite variance.

The change at dimension six concerns the geometry left behind by the
particles. Even when only finitely many particles visit zero, a walker using
their accumulated paths can keep returning there.

| Manuscript | Compared declaration | Claim |
| --- | --- | --- |
| [Theorem 1.1, p. 2](paper/critical_brw_merged-Dec23.tex#L247) | [`BRW.main_merged`](lean/Solution.lean) | Almost surely over the tree and its increments, the probability of a return at a strictly positive time is less than one in dimension five and equals one in every dimension at least six. |
| [Theorem 1.2, p. 3](paper/critical_brw_merged-Dec23.tex#L279) | [`BRW.flow_merged`](lean/Solution.lean) | In dimension five a measurable function of the observed bonds gives a unit flow from zero to infinity with finite mean energy. Effective resistance to infinity is measurable and has finite mean. |

Neither statement classifies this walk in dimensions one through four.
The deterministic one-child law has zero variance and is excluded.
There is no bound on the number of children and no higher-moment assumption.
The isolated-vertex convention makes the walk total. The infinite spine
ensures that at least one bond leaves the origin.

## Reading the statement

[Challenge.lean](lean/Challenge.lean) imports only Mathlib. It gives the full
sampling law, the trace, the trajectory measure and both network quantities.

* A marked family of size $k$ with a specified continuing child has probability
  $p_k$. Summing over the $k$ choices gives the size-biased distribution along
  the spine. Ordinary family sizes and signed directions are separate
  independent fields. Children are indexed from zero.
* The graph is simple. A bond is present exactly when a parent and child
  traverse it. The return probability conditions on this graph. The outer
  almost-sure quantifier uses the spatial branching law.
* Each edge has unit conductance and a single positive reference orientation.
  The divergence of a unit flow is one at zero and zero elsewhere. Energy
  sums the squared currents once per edge. Resistance is the infimum of
  these energies, with value infinity if no unit flow exists.
* The random current is specified on all positive lattice bonds so the
  target space is fixed. Its restriction to the observed edges is the flow.
  The witness depends only on those bond indicators. Both the observation
  map and the function selecting the current are measurable. Its energy
  agrees almost everywhere with a measurable function on the spatial sample.

On the proof side, [Tree](lean/BRW/Tree.lean) and
[RegistryModel](lean/BRW/RegistryModel.lean) supply the statement vocabulary.
[RegistryNetwork](lean/BRW/RegistryNetwork.lean) identifies its quantities
with the ones in the construction, including the finite incidence sum for
divergence. [MergedMain](lean/BRW/MergedMain.lean) retains the construction
statements as `BRW.Construction.main_merged` and `BRW.Construction.flow_merged`.
The latter uses an enlarged experiment. [MergedTraceWitness](lean/BRW/MergedTraceWitness.lean)
supplies the projected witness on the original sample, and
[Solution](lean/Solution.lean) gives the two public theorems.

## Build and check

The single Lean project is [`lean/`](lean). The submitted configuration
path would be [`lean/comparator.json`](lean/comparator.json). The project uses
Lean `v4.35.0-rc2` and [pins Mathlib and its dependencies](lean/lake-manifest.json).
With Elan and Git installed, run from the repository root

```sh
cd lean
lake exe cache get
lake build Challenge Solution
lake build BRW
```

The cache command is optional when the pinned dependencies are already built.
The two deliberate `sorry` warnings in the standalone statement are expected.
The proof imports no part of that module. The only allowed axioms are
`propext`, `Classical.choice` and `Quot.sound`. The proof-side audit checks
the declarations in the imported project modules, including private helpers.

A serial build with memory monitoring, offline evidence checks and local
Comparator instructions are in [Verification](docs/VERIFICATION-MERGED.md).
The [handover](HANDOVER.md) lists the decisions and checks to revisit before
any external submission.

## Coverage and provenance

The mathematical source is the included December manuscript. The registry
comparison selects the two theorems above. The wider ledger follows the
active text of Sections 1–8. Its entries may use several declarations or
separate auxiliary arguments. It excludes the disabled appendix.
A passing type or dependency check alone cannot certify fidelity to prose.

* [Numbered results and equations](docs/MERGED-INVENTORY.md) link the PDF
  pages to the TeX source.
* [Statement ledger](docs/MERGED-MAP.md) records the mathematical
  correspondence in Chinese, including unnumbered arguments.

The project reuses earlier proofs of intermediate results and keeps
conditional lemmas available for inspection. Comments inside those proofs
occasionally cite numbering or filenames from earlier drafts. Use the Dec23
ledger for the present correspondence. The [dependency checks](lean/BRW/MergedRoutes.lean)
require the merged proof routes and exclude shortcuts through earlier
conditional entry points. The two supporting libraries are
[Lattice-Probability](lean/LatticeProb/README.md), ported to Lean modules,
and the [BranchingProcess](lean/BranchingProcess/README.md) files, copied
from their pinned upstream revision. No independent claim of novelty or
priority has been established.

Codex agents contributed to proof development, statement alignment, the
module migration and verification scripts. The available automation record
and review status are in [formalization.yaml](lean/formalization.yaml).
No independent human endorsement is claimed.

## Licence

The repository is licensed under [Creative Commons Attribution 4.0 International](LICENSE).
Please credit the named authors, identify the manuscript version and indicate
changes. The bundled [LatticeProb](lean/LatticeProb/LICENSE) and
[BranchingProcess](lean/BranchingProcess/LICENSE) files retain their
Apache 2.0 terms. See also the [upstream notice](lean/LatticeProb/NOTICE).
