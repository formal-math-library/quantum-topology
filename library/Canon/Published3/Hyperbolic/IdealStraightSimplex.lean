/-
Straight simplices of hyperbolic 3-space with their vertices at the cusps.
-/
import Canon.Lemmas.Links3.Hyperbolic.NullCombination

/-!
# Straight ideal simplices

A nonzero vector of `ℂ²` determines a point at infinity of hyperbolic 3-space, the quotient of its
coordinates. Vectors that determine different cusps of a group of isometries are the vertices of a
straight simplex of hyperbolic space with its cusps.

## Main definition

* `Published3.idealStraightSimplex`: the straight simplex with the cusps of given vectors as its
  vertices.
-/

noncomputable section

open Hyperbolic Published2.HermitianModel

namespace Published3

open Classical in
/-- The **straight ideal simplex** whose vertices are the cusps of the nonzero vectors `v₀, …, vₙ`
of `ℂ²`, which span different lines: a singular simplex of hyperbolic 3-space completed by the cusps
of the group `Γ`. It sends the `i`-th vertex of the standard simplex to the cusp of `vᵢ`, and every
other point, with the barycentric coordinates `x₀, …, xₙ`, to the point of hyperbolic space of the
positive definite Hermitian matrix `x₀ v₀ v₀* + ⋯ + xₙ vₙ vₙ*`. Multiplying the vectors by scalars
changes the parametrisation of the simplex, not its image.

See more: standard textbooks -/
def idealStraightSimplex {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {n : ℕ}
    (v : Fin (n + 1) → {v : Fin 2 → ℂ // v ≠ 0})
    (hv : Function.Injective fun i => Projectivization.mk' ℂ (v i))
    (hΓ : ∀ i, IsParabolicFixedPoint Γ
      ((OnePoint.equivProjectivization ℂ).symm (Projectivization.mk' ℂ (v i)))) :
    C(stdSimplex ℝ (Fin (n + 1)), CuspidalHalfSpace Γ) where
  toFun x :=
    if h : ∃ i, x i = 1 then .ofCusp ⟨_, hΓ h.choose⟩
    else .ofPoint (ofHermitian (∑ i, x i • Matrix.vecMulVec (v i).1 (star (v i).1))
      (HermitianPoint.posDef_of_ne_one hv x (not_exists.1 h)))
  continuous_toFun := HermitianPoint.continuous_of_sum hv (fun i => ⟨_, hΓ i⟩) (fun _ => rfl)
    (fun _ h => dif_pos h) fun _ _ h => dif_neg (not_exists.2 h)

end Published3

end
