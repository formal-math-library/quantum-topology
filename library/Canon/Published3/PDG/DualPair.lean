import Canon.Published3.PDG.Ground
import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# Dual p-complexes

The dual of a finite-dimensional p-complex `P` over a field is the p-complex `P*` of the linear
forms on `P`, with the differential `f ↦ -f ∘ ∂`.  A p-complex `Q` is identified with it by a
perfect pairing of `P` with `Q`.

## Main definitions

* `Published3.PDG.DualPair P Q`: a duality between the p-complexes `P` and `Q`.
-/

namespace Published3.PDG

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {δ : ℤ}

/-- A duality between the p-complexes `P` and `Q` over a field `k`: a perfect pairing
`⟨x, y⟩ ∈ k` of `x ∈ P` and `y ∈ Q`, of degree zero, with `⟨∂ x, y⟩ = -⟨x, ∂ y⟩`.  It identifies
`Q` with the dual `P*`, the p-complex of the linear forms on `P` with the differential
`f ↦ -f ∘ ∂`.

See more: khovanov-qi-approach-categorification-some p.7
Convention: the pairing is bijective on both sides, so that `P` and `Q` are finite-dimensional, the case in which the source's duality is involutive. -/
structure DualPair (P Q : PDG.Mod (ground k p δ)) where
  /-- The pairing. -/
  pairing : P.carrier →ₗ[k] Q.carrier →ₗ[k] k
  /-- It is perfect. -/
  isPerfPair : pairing.IsPerfPair
  /-- It has degree zero: pieces whose degrees do not add up to zero are orthogonal. -/
  pairing_degree : ∀ i j, i + j ≠ 0 → ∀ x ∈ P.grading i, ∀ y ∈ Q.grading j, pairing x y = 0
  /-- The differentials are adjoint up to the sign. -/
  pairing_d : ∀ x y, pairing (P.d x) y = -pairing x (Q.d y)

end Published3.PDG
