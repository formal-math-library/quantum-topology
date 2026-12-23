import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.StagedPath

/-!
# The centre along the stages of straightening a saddle

At every progress the tilt and the Hessian at the centre of a staged saddle are those of the path,
and matrices with smooth entries in the parameter are continuous there.

## Main results

* `TangleGeneral.Higher.SaddleGraph.restSlope_staged`, `hessian_staged`: tilt and Hessian.
* `TangleGeneral.Higher.SaddleGraph.continuous_entries`: continuity of matrices of the data.
-/

open Matrix Set Function HigherBord
open scoped ContDiff

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher.SaddleGraph

variable {k n j l : ℕ} (Γ : SaddleGraph k n j l)

/-- The tilt of a saddle at a progress is that of the path. -/
theorem restSlope_staged (P : Γ.StraightPath) (ξ : Progress l) (s : ExtSimplex l) :
    (Γ.staged P ξ).restSlope 0 s = P.tilt (ξ.step 3 s) s := by
  have hq : HasFDerivAt (fun v ↦ (2⁻¹ * P.form (ξ.step 3 s) s v v) • lastUnit k n)
      (0 : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) 0 := by
    have h := (((P.form (ξ.step 3 s) s).hasFDerivAt (x := 0)).clm_apply
      (hasFDerivAt_id (𝕜 := ℝ) (0 : Fin (n + 1) → ℝ))).const_mul (2⁻¹ : ℝ)
    refine (h.smul_const (lastUnit k n)).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp
  have hd : HasFDerivAt (fun v ↦ Γ.stagedRest P ξ v s) ((1 - ξ.step 0 s) • Γ.restSlope 0 s +
      ξ.step 0 s • (P.tilt (ξ.step 3 s) s + 0)) 0 :=
    ((Γ.hasFDerivAt_rest 0 s).const_smul (1 - ξ.step 0 s)).add
      (((P.tilt (ξ.step 3 s) s).hasFDerivAt.add hq).const_smul (ξ.step 0 s))
  refine hd.fderiv.trans ?_
  rcases eq_or_ne (ξ.step 3 s) 0 with h | h
  · rw [h, P.tilt_zero, add_zero, ← add_smul, sub_add_cancel, one_smul]
  · rw [ξ.eq_one_of_ne_zero (i := 0) (j := 3) (by decide) h, sub_self, zero_smul, zero_add,
      add_zero, one_smul]

/-- Its Hessian at the centre is the form of the path. -/
theorem hessian_staged (P : Γ.StraightPath) (ξ : Progress l) (s : ExtSimplex l) :
    (Γ.staged P ξ).hessian s 0 = P.form (ξ.step 3 s) s := by
  refine (Γ.hessian_stagedRest P ξ 0 s).trans ?_
  rcases eq_or_ne (ξ.step 3 s) 0 with h | h
  · rw [h, P.form_zero, ← add_smul, sub_add_cancel, one_smul]
  · rw [ξ.eq_one_of_ne_zero (i := 0) (j := 3) (by decide) h, sub_self, zero_smul, zero_add,
      one_smul]

/-- The matrices of a saddle are continuous in the parameter. -/
theorem continuous_entries {a b : ℕ} {M : ExtSimplex l → Matrix (Fin a) (Fin b) ℝ}
    (h : ∀ i i', ContDiff ℝ ∞ fun y ↦ M (toSimplex y) i i') : Continuous M :=
  continuous_pi fun i ↦ continuous_pi fun i' ↦
    ((h i i').continuous.comp (continuous_subtype_val (p := _))).congr fun s ↦
      congrArg (fun z ↦ M z i i') (toSimplex_val s)

end TangleGeneral.Higher.SaddleGraph
