import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SphereHandle.Param

/-!
# The new level over the slice of the box

Over the middle slice the new parametrisation is the old one at a point that does not depend on
the surgery: at the sphere near the middle, at the surface outside the unit circle.

## Main results

* `Canon.SphereHandle.levelParam_inr_point`, `Canon.SphereHandle.exists_levelParam_inl`
-/

noncomputable section

open Set Function
open scoped Manifold

namespace Canon.SphereHandle

open SphereCurves (southPole)

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {S : Type*} {d : E2 → S}

/-- Within radius three quarters the slice is the part at the sphere, point for point. -/
theorem levelParam_inr_point {N : Type*} (σ : Fin 1 → ℝ × ℂ → N) (ψ : SphereThree → N)
    (Φ : E3 → SphereThree) (e : S → SphereThree) (d : E2 → S) {x : E2} (hx : ‖x‖ ≤ 3 / 4) :
    levelParam σ ψ Φ e d (Sum.inr (SpherePlane.point x)) = ψ (Φ (slice x)) := by
  have h : SpherePlane.point x ≠ southPole := by
    refine sphere_ne_southPole fun h => ?_
    have h' := SpherePlane.one_add_embedding x
    rw [show SpherePlane.embedding x 2 = -1 from h, add_neg_cancel] at h'
    have := SpherePlane.denominator_pos x
    field_simp at h'
    linarith
  rw [levelParam, Sum.elim_inr, sphereParam, if_neg h]
  simp [SpherePlane.point, SpherePlane.projection_embedding,
    radialMap_of_eq (innerRadius_of_le hx)]

/-- Outside the unit circle the slice is the part at the surface, at one point for all surgeries. -/
theorem exists_levelParam_inl (hdi : Injective d) {x : E2} (hx : 1 < ‖x‖) :
    ∃ w : E2, w ≠ 0 ∧ ∀ {N : Type*} (σ : Fin 1 → ℝ × ℂ → N) (ψ : SphereThree → N)
      (Φ : E3 → SphereThree) (e : S → SphereThree), (∀ x, e (d x) = Φ (slice x)) →
      levelParam σ ψ Φ e d (Sum.inl (d w)) = ψ (Φ (slice x)) := by
  obtain ⟨s, hs, hsx⟩ : ‖x‖ ∈ outerRadius '' Ioi 0 := image_outerRadius.symm.subset hx
  obtain ⟨w, hw, hwx⟩ := exists_radialMap_eq (ρ := outerRadius) hs
    (one_pos.trans (one_lt_outerRadius hs)) hsx.symm
  have hw0 : w ≠ 0 := fun e => by
    rw [e, norm_zero] at hw
    exact hs.ne hw
  refine ⟨w, hw0, fun σ ψ Φ e hde => ?_⟩
  rw [levelParam, Sum.elim_inl, surfaceParam, if_neg fun e => hw0 (hdi e), surfacePush_apply hdi,
    hwx, hde]

end Canon.SphereHandle

end
