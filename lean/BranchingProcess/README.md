# BranchingProcess

These three Lean files are verbatim copies of
[`BranchingProcess` at 35e7896](https://github.com/sascha2718/qi-trees-and-matching-lean/tree/35e78969d036b4f663fc9a96d8c22750834a6ac4/BranchingProcess)
from the formalization by Jayadev S. Athreya and Sascha Troscheit.
Their [Apache 2.0 license](LICENSE) applies here.

`Field` supplies the independent product field. `Word` and `Sample` support
the comparison with bounded offspring alphabets in [BRW.Tree](../BRW/Tree.lean).
BRW itself uses words over all natural numbers.
The upstream repository also contains unrelated top-level modules called
`Challenge` and `Solution`. Including just the three modules used here keeps
Lake's resolution of those two names unambiguous.
