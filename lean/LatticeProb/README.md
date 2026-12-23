# LatticeProb

This directory contains the import closure used here from Ahmed Bou-Rabee's
[Lattice-Probability at 4813e84](https://github.com/nitromannitol/Lattice-Probability/tree/4813e841be22ce80bb1ad2d24ba606a63eb98b8a/LatticeProb).
It retains the upstream [Apache 2.0 license](LICENSE) and [notice](NOTICE).
The notice covers the whole upstream project. Only the files present here
are included in this distribution.

At this revision the required files use Lean's legacy import system. This
port adds module headers and marks imports and definitions for use across
module boundaries. The original mathematical arguments are retained.
The project uses this code for lattice geometry, simple random walk,
heat and Green kernels, and auxiliary network estimates. The independent
[statement](../Challenge.lean) has no import from this directory.
