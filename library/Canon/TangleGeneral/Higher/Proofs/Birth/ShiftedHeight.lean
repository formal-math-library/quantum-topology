import Canon.TangleGeneral.Higher.Proofs.Birth.Flatten

/-!
# Flattening onto a given profile

A function with a fold along an axis, magnified across it and given another profile on it, has
again the fold when the new profile has a positive third derivative.  On the axis its Hessian is
the magnified one across it and the second derivative of the profile along it.

## Main definitions

* `TangleGeneral.Higher.shiftedHeight f p a μ`: the magnified function with profile `μ`.

## Main results

* `TangleGeneral.Higher.hessian_shiftedHeight`, `axisRestriction_shiftedHeight`: its Hessian and
  profile.
* `TangleGeneral.Higher.isAxisFunction_shiftedHeight`: it has the fold.
-/

open Set CobordismGeneral
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {N : ℕ} {p : Fin N} {f : (Fin N → ℝ) → ℝ} {a : ℝ} {μ : ℝ → ℝ}

/-- The function magnified across the axis of `p`, with profile `μ` on it. -/
def shiftedHeight (f : (Fin N → ℝ) → ℝ) (p : Fin N) (a : ℝ) (μ : ℝ → ℝ) (x : Fin N → ℝ) : ℝ :=
  flatten f p a x + (μ (x p) - axisRestriction f p (x p))

/-- Its profile. -/
theorem axisRestriction_shiftedHeight : axisRestriction (shiftedHeight f p a μ) p = μ :=
  funext fun X ↦ by simp [shiftedHeight, flatten, axisRestriction]

/-- A smooth family so changed is smooth. -/
theorem contDiff_shiftedHeight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : (Fin N → ℝ) × E → ℝ} (hF : ContDiff ℝ ∞ F) (hμ : ContDiff ℝ ∞ μ) :
    ContDiff ℝ ∞ fun q : (Fin N → ℝ) × E ↦ shiftedHeight (fun x ↦ F (x, q.2)) p a μ q.1 :=
  (contDiff_flatten hF contDiff_const).add
    ((hμ.comp ((contDiff_apply ℝ ℝ p).comp contDiff_fst)).sub
      (hF.comp (((contDiff_single (𝕜 := ℝ) (F' := fun _ : Fin N ↦ ℝ) ∞ p).comp
        ((contDiff_apply ℝ ℝ p).comp contDiff_fst)).prodMk contDiff_snd)))

variable (hf : ContDiff ℝ 2 f) (hμ : ContDiff ℝ 2 μ)
include hf hμ

/-- Its derivative. -/
theorem fderiv_shiftedHeight (x : Fin N → ℝ) :
    fderiv ℝ (shiftedHeight f p a μ) x = fderiv ℝ (flatten f p a) x +
      (deriv μ (x p) - deriv (axisRestriction f p) (x p)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) p := by
  have hA : ContDiff ℝ 2 (flatten f p a) :=
    hf.add (contDiff_const.mul (hf.sub ((contDiff_axisRestriction hf).comp (contDiff_apply ℝ ℝ p))))
  exact ((hA.differentiable two_ne_zero x).hasFDerivAt.add
    ((((hμ.differentiable two_ne_zero) (x p)).hasDerivAt.sub
      ((((contDiff_axisRestriction (p := p) hf).differentiable two_ne_zero)
        (x p)).hasDerivAt)).comp_hasFDerivAt x
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) p).hasFDerivAt)).fderiv

/-- **Its Hessian.** -/
theorem hessian_shiftedHeight (x v w : Fin N → ℝ) :
    fderiv ℝ (fderiv ℝ (shiftedHeight f p a μ)) x v w =
      (1 + a) * fderiv ℝ (fderiv ℝ f) x v w -
        ((1 + a) * deriv (deriv (axisRestriction f p)) (x p) - deriv (deriv μ) (x p)) *
          (v p * w p) := by
  have hA : ContDiff ℝ 2 (flatten f p a) :=
    hf.add (contDiff_const.mul (hf.sub ((contDiff_axisRestriction hf).comp (contDiff_apply ℝ ℝ p))))
  have hd := (((hA.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero) x).hasFDerivAt
  have h1 : ∀ {m : ℝ → ℝ}, ContDiff ℝ 2 m →
      HasDerivAt (deriv m) (deriv (deriv m) (x p)) (x p) := fun {m} hm ↦
    ((ContDiff.deriv' (n := 1) (f := m) (by rwa [one_add_one_eq_two])).differentiable one_ne_zero
      (x p)).hasDerivAt
  have hm := ((h1 hμ).sub (h1 (contDiff_axisRestriction (p := p) hf))).comp_hasFDerivAt x
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) p).hasFDerivAt
  rw [show fderiv ℝ (shiftedHeight f p a μ) = fun y ↦ fderiv ℝ (flatten f p a) y +
    (deriv μ (y p) - deriv (axisRestriction f p) (y p)) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) p from
    funext (fderiv_shiftedHeight hf hμ)]
  refine (DFunLike.congr_fun (DFunLike.congr_fun
    (hd.add (hm.smul_const _)).fderiv v) w).trans ?_
  simp [hessian_flatten hf]
  ring

/-- **It has the fold.** -/
theorem isAxisFunction_shiftedHeight (h : IsAxisFunction f p) (ha : 0 ≤ a)
    (h₃ : ∀ X, 0 < iteratedDeriv 3 μ X) : IsAxisFunction (shiftedHeight f p a μ) p where
  neg x v hv hvi := by
    rw [hessian_shiftedHeight hf hμ, hvi p le_rfl]
    simpa using mul_neg_of_pos_of_neg (by linarith : 0 < 1 + a) (h.neg x v hv hvi)
  pos x v hv hvi := by
    rw [hessian_shiftedHeight hf hμ, hvi p le_rfl]
    simpa using mul_pos (by linarith : 0 < 1 + a) (h.pos x v hv hvi)
  axis X v hv := by
    rw [fderiv_shiftedHeight hf hμ, fderiv_flatten hf]
    simp [h.axis X v hv, hv]
  third X := by
    rw [axisRestriction_shiftedHeight]
    exact h₃ X

end TangleGeneral.Higher
