/-
The points of the models of hyperbolic space on the rays of the future cone.
-/
import Canon.Geometry.Hyperbolic.IdealTetrahedron
import Canon.Lemmas.Links3.Hyperbolic.FutureCone

/-!
# The points of hyperbolic space as rays of the future cone

Each ray of the future cone of `ℝⁿ⁺¹` meets the sheet `Hⁿ` of the hyperboloid in one point, so the
rays are the points of hyperbolic space, in the hyperboloid model and in every other one.

## Main definitions

* `Published3.Hyperbolic.centralProjection`: the projection of the future cone to the hyperboloid
  along its rays.
* `Published3.Hyperbolic.rayPoint`: the point of the upper half-space that a ray stands for.
-/

noncomputable section

open Hyperboloid

namespace Published3.Hyperbolic

variable {n : ℕ}

/-- The **central projection** of the future cone to the hyperboloid: the vector `X` goes to the
point `X / √(-⟨X, X⟩)` of the sheet `Hⁿ` on its ray.

See more: thurston-gt3m-notes p.137 -/
def centralProjection : C(futureCone n, sheet n) where
  toFun X := ⟨(√(-lorentzForm n X))⁻¹ • (X : Fin (n + 1) → ℝ), inv_sqrt_smul_mem_sheet X.2⟩
  continuous_toFun :=
    (((continuous_lorentzForm.comp continuous_subtype_val).neg.sqrt.inv₀ fun X =>
      (Real.sqrt_pos.2 (neg_pos.2 X.2.1)).ne').smul continuous_subtype_val).subtype_mk _

/-- The **point of the upper half-space on the ray of a future vector** `X = (X₀, …, Xₙ₊₁)`: the
point with the coordinates `X₁, …, Xₙ` and the height `√(-⟨X, X⟩)`, all divided by `X₀ - Xₙ₊₁`.
The central projection to the ball of the projective model, followed by the vertical projection to
the upper hemisphere and by the stereographic projection from the point `(0, …, 0, 1)` of the
equator, gives the same point.

See more: thurston-gt3m-notes p.22
See more: thurston-gt3m-notes p.21
See more: thurston-gt3m-notes p.22
See more: thurston-gt3m-notes p.49
See more: thurston-gt3m-notes p.26
Convention: the point at infinity of the upper half-space is the light-like ray of `(1, 0, …, 0, 1)`. -/
def rayPoint (X : futureCone (n + 1)) : UpperHalfSpace n where
  coe := WithLp.toLp 2 (((X : Fin (n + 2) → ℝ) 0 - (X : Fin (n + 2) → ℝ) (Fin.last (n + 1)))⁻¹ •
    Fin.snoc (α := fun _ => ℝ) (fun i : Fin n => (X : Fin (n + 2) → ℝ) i.castSucc.succ)
      √(-lorentzForm (n + 1) X))
  last_pos := by
    have h := lt_of_mem_futureCone X.2 (Fin.last n)
    rw [Fin.succ_last] at h
    simp only [Pi.smul_apply, Fin.snoc_last, smul_eq_mul]
    exact mul_pos (inv_pos.2 (sub_pos.2 h)) (Real.sqrt_pos.2 (neg_pos.2 X.2.1))

end Published3.Hyperbolic

end
