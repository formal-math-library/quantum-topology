import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.OfFn

/-!
# The quantum determinant

For a commutative ring `R`, a unit `q` of `R` and an `n × n` matrix `X` with entries in an
`R`-algebra, the quantum determinant is the sum over the permutations `σ` of the rows of the
products `X (σ 0) 0 * ⋯ * X (σ (n-1)) (n-1)` with the weights `(-q)⁻¹ ^ ℓ(σ)`.

## Main definitions

* `QuantumGroup.inversions f`: the number of inversions of a sequence `f : Fin n → Fin n`;
  for a permutation this is its length.
* `QuantumGroup.qdet q X`: the quantum determinant.
-/

universe u v w

namespace QuantumGroup

open Finset

variable {R : Type u} [CommRing R] {n : ℕ}

/-- The number of inversions of a sequence `f` of length `n`: the pairs of positions `i < j`
whose values are out of order, `f j < f i`. For a permutation this is its length, the least
number of adjacent transpositions that it is a product of. -/
def inversions (f : Fin n → Fin n) : ℕ :=
  (univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ f p.2 < f p.1).card

variable {B : Type v} [Ring B] [Algebra R B]

/-- The quantum determinant of an `n × n` matrix `X` (first index the row) with entries in an
`R`-algebra, for a unit `q` of `R`:
`det_q X = ∑ σ, (-q)⁻¹ ^ ℓ(σ) • X (σ 0) 0 * X (σ 1) 1 * ⋯ * X (σ (n-1)) (n-1)`,
the sum over all permutations `σ` of the rows, `ℓ(σ)` the number of inversions, the factors in
the order of the columns. For `n = 2` it is `X 0 0 * X 1 1 - q⁻¹ • X 1 0 * X 0 1`, and for
`q = 1` and commuting entries it is the determinant.

See more: lauve-taft-left-quantum-groups p.4
Convention: the factors are ordered by columns and the weight of `σ` is `(-q)⁻¹ ^ ℓ(σ)`, as in Lauve–Taft's `D`; Kassel's and Majid's `ad - q⁻¹bc`. -/
def qdet (q : Rˣ) (X : Fin n → Fin n → B) : B :=
  ∑ σ : Equiv.Perm (Fin n), (-(↑q⁻¹ : R)) ^ inversions σ • (List.ofFn fun i => X (σ i) i).prod

/-- An algebra homomorphism carries the quantum determinant of a matrix to that of its image. -/
theorem map_qdet {C : Type w} [Ring C] [Algebra R C] (f : B →ₐ[R] C) (q : Rˣ)
    (X : Fin n → Fin n → B) : f (qdet q X) = qdet q fun i j => f (X i j) := by
  simp [qdet, map_sum, map_smul, map_list_prod, List.map_ofFn, Function.comp_def]

end QuantumGroup
