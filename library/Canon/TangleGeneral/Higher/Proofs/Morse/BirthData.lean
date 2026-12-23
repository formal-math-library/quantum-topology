import Canon.TangleGeneral.Higher.Proofs.Morse.BirthHeight
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# The data of birth heights

Along the plane the second differential of the height of a birth member is the second derivative
of the profile in the axis and twice the signed squares, and at a point of the axis its third
derivative along a vector is that of the profile times the cube of the axis value.

## Main results

* `TangleGeneral.Higher.fderiv_fderiv_birthHeight`: the second differential.
* `TangleGeneral.Higher.iteratedDeriv_birthHeight`: the third derivative on the axis.
-/

open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {n l : ℕ} {p : Fin (n + 1)} {μ : ℝ × (Fin (l + 1) → ℝ) → ℝ}

/-- **The second differential of the height along the plane.** -/
theorem fderiv_fderiv_birthHeight (hμ : ContDiff ℝ ∞ μ) (τ v w : Fin (n + 1) → ℝ)
    (s : Fin (l + 1) → ℝ) :
    fderiv ℝ (fun ξ ↦ fderiv ℝ (fun η ↦ birthHeight p μ (η, s)) ξ w) τ v =
      v p * w p * deriv (deriv fun X ↦ μ (X, s)) (τ p) +
        ∑ i, 2 * axisSign p i * v i * w i := by
  have hf : ContDiff ℝ ∞ fun X ↦ μ (X, s) := hμ.comp (contDiff_id.prodMk contDiff_const)
  have hd : Differentiable ℝ (deriv fun X ↦ μ (X, s)) :=
    (contDiff_infty_iff_deriv.1 hf).2.differentiable (by simp)
  have h₁ : (fun ξ ↦ fderiv ℝ (fun η ↦ birthHeight p μ (η, s)) ξ w) =
      fun ξ ↦ w p * deriv (fun X ↦ μ (X, s)) (ξ p) + ∑ i, 2 * axisSign p i * w i * ξ i := by
    funext ξ
    have h : HasFDerivAt (fun η ↦ birthHeight p μ (η, s))
        ((fderiv ℝ (birthHeight p μ) (ξ, s)).comp (ContinuousLinearMap.inl ℝ _ _)) ξ :=
      ((contDiff_birthHeight hμ).differentiable (by simp) _).hasFDerivAt.comp ξ
        ((hasFDerivAt_id ξ).prodMk (hasFDerivAt_const s ξ))
    rw [h.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      fderiv_birthHeight_inl hμ]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by ring)
  rw [h₁]
  have h₂ : HasFDerivAt
      (fun ξ ↦ w p * deriv (fun X ↦ μ (X, s)) (ξ p) + ∑ i, 2 * axisSign p i * w i * ξ i)
      ((w p * deriv (deriv fun X ↦ μ (X, s)) (τ p)) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) p) +
        ∑ i, (2 * axisSign p i * w i) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) i)) τ := by
    refine HasFDerivAt.add ?_ (HasFDerivAt.fun_sum fun i _ ↦ ?_)
    · have hp := (hd (τ p)).hasDerivAt.comp_hasFDerivAt τ
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) p).hasFDerivAt
      simpa [mul_smul] using hp.const_mul (w p)
    · simpa using ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (n + 1) ↦ ℝ) i).hasFDerivAt (x := τ)).const_mul (2 * axisSign p i * w i)
  rw [h₂.fderiv]
  simp only [FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sum,
    ContinuousLinearMap.proj_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  exact congrArg₂ _ (by ring) (Finset.sum_congr rfl fun i _ ↦ by ring)

/-- **The third derivative on the axis** is that of the profile times the cube of the axis
value. -/
theorem iteratedDeriv_birthHeight (hμ : ContDiff ℝ ∞ μ) (X : ℝ) (v : Fin (n + 1) → ℝ)
    (s : Fin (l + 1) → ℝ) :
    iteratedDeriv 3 (fun r : ℝ ↦ birthHeight p μ (Pi.single p X + r • v, s)) 0 =
      v p ^ 3 * iteratedDeriv 3 (fun x ↦ μ (x, s)) X := by
  let C := ∑ i, axisSign p i * v i ^ 2
  have e : (fun r : ℝ ↦ birthHeight p μ (Pi.single p X + r • v, s)) =
      fun r ↦ μ (X + v p * r, s) + C * r ^ 2 := funext fun r ↦ by
    simp only [birthHeight, C, Finset.sum_mul, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
      smul_eq_mul]
    refine congrArg₂ _ (by ring_nf) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rcases eq_or_ne i p with rfl | hi
    · simp [axisSign_self]
    · rw [Pi.single_eq_of_ne hi]
      ring
  have hf : ContDiff ℝ 3 fun x ↦ μ (x, s) :=
    (hμ.comp (contDiff_id.prodMk contDiff_const)).of_le (WithTop.coe_le_coe.2 le_top)
  have hf' : ContDiff ℝ 3 fun x ↦ μ (X + x, s) := hf.comp (contDiff_const.add contDiff_id)
  have h₁ : ContDiffAt ℝ 3 (fun r : ℝ ↦ μ (X + v p * r, s)) 0 :=
    (hf'.comp (contDiff_const.mul contDiff_id)).contDiffAt
  have h₂ : ContDiffAt ℝ 3 (fun r : ℝ ↦ C * r ^ 2) 0 :=
    (contDiff_const.mul (contDiff_id.pow 2)).contDiffAt
  have h₃ : iteratedDeriv 3 (fun x ↦ μ (X + x, s)) 0 = iteratedDeriv 3 (fun x ↦ μ (x, s)) X := by
    rw [iteratedDeriv_comp_const_add 3 (fun x ↦ μ (x, s))]
    simp
  rw [e, iteratedDeriv_fun_add h₁ h₂, iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate (f :=
      fun r : ℝ ↦ r ^ 2), iter_deriv_pow,
    iteratedDeriv_comp_const_mul (f := fun x ↦ μ (X + x, s)) hf']
  simp [h₃, Finset.prod_range_succ]

end TangleGeneral.Higher
