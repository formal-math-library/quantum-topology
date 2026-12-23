/-
The beta-numbers of a partition and its beads on the abacus.
-/
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.ZMod.Basic

/-!
# Beta-numbers and the abacus

A partition `μ` with at most `k` parts is recorded by `k` different natural numbers, its
beta-numbers `μ₁ + k - 1 > μ₂ + k - 2 > ⋯ > μₖ`. On an abacus with `e` runners, whose places are
numbered `0, 1, 2, …` row by row, every beta-number carries a bead, and the bead of `b` lies on the
runner of the residue of `b` modulo `e`.

## Main definitions

* `Published.Young.betaSet k μ`: the set of the `k` beta-numbers of `μ`.
* `Published.Young.beadRunners e k μ`: the runners of the abacus that carry a bead.
-/

namespace Published.Young

/-- The set of the `k` beta-numbers of a partition `μ` with at most `k` parts: the numbers
`μᵢ + k - i` for `1 ≤ i ≤ k`, where `μᵢ` is the `i`-th part, or `0` if there are fewer parts. When
`k` is the number of the parts, they are the hook lengths of the first column.

Original citation: James, Kerber, The Representation Theory of the Symmetric Group.
See more: standard notion (Fayers, General runner removal and the Mullineux map, arXiv:0712.2390, §2.5; Etingof
et al., Introduction to representation theory, arXiv:0901.0827)
Convention: the rows of a Young diagram are counted from 0; of a partition with more than `k` parts, outside the source's domain, only the first `k` are read. -/
def betaSet (k : ℕ) (μ : YoungDiagram) : Finset ℕ :=
  (Finset.range k).image fun i => μ.rowLen i + (k - 1 - i)

/-- The runners that carry a bead when the partition `μ` is put on the abacus with `e` runners by
its `k` beta-numbers: the residues of the beta-numbers modulo `e`.

Original citation: James, Kerber, The Representation Theory of the Symmetric Group.
See more: standard notion (Fayers, General runner removal and the Mullineux map, arXiv:0712.2390, §2.5; Etingof
et al., Introduction to representation theory, arXiv:0901.0827)
Convention: the runners are numbered by the residues modulo `e`; a runner with several beads is counted once. -/
def beadRunners (e k : ℕ) (μ : YoungDiagram) : Finset (ZMod e) :=
  (betaSet k μ).image fun b : ℕ => (b : ZMod e)

end Published.Young
