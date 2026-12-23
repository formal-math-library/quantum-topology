/-
The highest weights and quantum dimensions of the modules of sl(N) given by partitions.
-/
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.RootSystem.QuantumDimension
import Mathlib.Combinatorics.Young.YoungDiagram

/-!
# Partitions and modules of `sl(N)`

A partition with at most `N` rows gives the simple module of `sl(N)` with the highest weight
`∑ i, (μ_i - μ_(i+1)) ω_i`; a partition with more rows gives the zero module.

## Main definitions

* `YoungDiagram.slWeight μ N`: the highest weight.
* `QuantumGroup.slDatum N`: the Cartan datum of `sl_N`.
* `QuantumGroup.slQuantumDimension N μ`: the quantum dimension of the module.
-/

/-- The weight `∑ i < N - 1, (μ_i - μ_(i+1)) ω_i` of `sl(N)` that a Young diagram with the row
lengths `μ_i` gives, in the coordinates of the fundamental weights.

See more: aiston-morton-idempotents-hecke p.25
See more: standard textbooks
Convention: rows are numbered from 0; it is meant for diagrams with at most N rows, and for others it reads only the first N rows. -/
def YoungDiagram.slWeight (μ : YoungDiagram) (N : ℕ) : Fin (N - 1) → ℤ :=
  fun i => (μ.rowLen i : ℤ) - μ.rowLen ((i : ℕ) + 1)

namespace QuantumGroup

/-- The Cartan datum of `sl_N`: that of type `A_(N-1)`, with all symmetrizers `1`.

See more: aiston-morton-idempotents-hecke p.25
See more: standard textbooks
Convention: the form has the square length 2 on every root; the domain is N ≥ 1, the datum being empty for N = 1, and outside it, at N = 0, the default is the datum of N = 1, the empty one. -/
def slDatum (N : ℕ) : CartanDatum (Fin (N - 1)) :=
  CartanDatum.typeA (N - 1)

/-- The quantum dimension `dim_q V_μ` of the module of `U_q(sl_N)` given by the Young diagram `μ`,
as a rational function of `v = q ^ (1/2)`: that of the simple module with the highest weight
`μ.slWeight N`, and `0` if `μ` has more than `N` rows.

See more: aiston-morton-idempotents-hecke p.25
See more: standard textbooks
Convention: N ≥ 1 is meant; for N = 1 every module is the trivial one, of quantum dimension 1. -/
noncomputable def slQuantumDimension (N : ℕ) (μ : YoungDiagram) : RatFunc ℚ :=
  if μ.colLen 0 ≤ N then
    if N ≤ 1 then 1 else (slDatum N).quantumDimension (μ.slWeight N)
  else 0

end QuantumGroup
