import Canon.Lemmas.Hyperbolic.HalfSpaceModelIsometry

/-!
# Horizontal translations of the upper half-space

The translations of the boundary `ℝⁿ` of the upper half-space model of hyperbolic space extend to
isometries of hyperbolic space, the Euclidean translations in the horizontal directions. Apart from
the identity they are parabolic: the point `∞` is the only point of the closed upper half-space that
they fix.

## Main definitions

* `Published.Hyperbolic.horizontalTranslation v`: the horizontal translation by the vector `v`.
-/

noncomputable section

open Hyperbolic (HalfSpaceModel)

namespace Published.Hyperbolic

/-- The horizontal translation of the upper half-space model of hyperbolic space of dimension
`n + 1` by a vector `v` of `ℝⁿ`: the isometry
`(x₀, …, xₙ₋₁, xₙ) ↦ (x₀ + v₀, …, xₙ₋₁ + vₙ₋₁, xₙ)`, which extends the translation by `v` of the
boundary.

See more: thurston-gt3m-notes p.126 ; purcell-hyperbolic-knot-theory p.50 -/
def horizontalTranslation {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    HalfSpaceModel n ≃ᵢ HalfSpaceModel n :=
  HalfSpaceModel.translation (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) v 0)) (by simp)

end Published.Hyperbolic

end
