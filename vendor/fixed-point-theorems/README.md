# Brouwer's fixed-point theorem

These five Lean modules come from [harfe/fixed-point-theorems-lean4 at
93a3eed](https://github.com/harfe/fixed-point-theorems-lean4/tree/93a3eed3364281a9dbf9652bb52356a8db65057c).
The [upstream MIT license](LICENSE) applies to these files.

Only the imports needed for Brouwer's theorem are included. For mathlib 4.37,
the files use the current names `Finset.ne_empty_iff_nonempty.mp`,
`continuous_subtypeVal` and `ContinuousMap.ofClass`. The project builds these
proofs from source and checks the axioms of the resulting theorem.
