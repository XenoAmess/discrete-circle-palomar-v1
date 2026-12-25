# Exact Counts for Double Coverage of a Discrete Circle

Jin Xu · [Preprint v1](https://doi.org/10.5281/zenodo.25625007) · [Correspondence with the paper](RESULTS.md)

Run `lake build` with Lean 4.37.1. The two modules import only Std.
Challenge contains independent statements with the placeholders required by Comparator.
Solution contains the proofs. The definitions are reproduced in both environments.
The list in [theorems.json](theorems.json) identifies every target, including
all newly added lemmas, the source file and line, and statement and proof locations.
Every entry point from the correspondence table is included here. Earlier auxiliary
lemmas also have a [separate complete check](https://github.com/XenoAmess/discrete-circle-palomar-v1/actions/runs/51763468881).
The [transfer check](https://github.com/XenoAmess/discrete-circle-palomar-v1/actions/runs/51766877788)
also covers all the prior transfer lemmas. The proof module contains the entire dependency chain. The unit transfer is
proved by direct counting and rational threshold comparisons for the limits.
The first 86 theorems come from the preprint ZIP. The partition recurrence and
the graph and four-arc proofs were developed afterwards. The four-arc
count uses conservation of endpoint multiplicity, independently of the
general paired-path identity. The regular family uses a separate
count via the multiplicities of starts. Its top order is proved from
the definition of the pairing term, independently of the expansion. In the list representation of partitions, every label
occurrence is processed separately. The recurrence holds for arbitrary block
weights, hence for the factorial and binomial factors of the paper as well.

This is a partial formalization. Mechanical acceptance of the listed statements
does not certify the open rows of the table, prose interpretation, or priority.
See formalization.yaml for the use of AI. The proof code is licensed under MIT.
