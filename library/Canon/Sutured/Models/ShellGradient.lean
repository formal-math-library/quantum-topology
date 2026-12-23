/-
The fields on the shell are gradient-like for the two sutures.
-/
import Canon.Sutured.Models.ShellSaddles
import Canon.Sutured.Models.ShellSutures

/-!
# The boundary behaviour of the fields on the shell

The fields on the shell leave it through the upper caps, enter it through the lower ones and are
vertical on the bands, so with the height they are gradient-like for the two sutures.

## Main results

* `Sutured.Shell.isGradientLike_field`.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Module Set Manifold

noncomputable section

namespace Sutured.Shell

theorem latitude_eq_axial (p : Shell) : latitude p = axial p.val := rfl

theorem levelRate_of_mem_boundary (a b : ℝ) {p : Shell} (hp : p ∈ (𝓡∂ 3).boundary Shell) :
    levelRate a b p.val = level p.val * push (axial p.val) := by
  have h : level p.val ^ 2 = 1 := by
    rcases (mem_boundary_iff p).1 hp with h | h <;> simp [h]
  rw [levelRate, h, sub_self, zero_mul, add_zero]

/-- The velocity of a collar in its second variable, seen in space. -/
theorem mvfderiv_collar_vertical (i : Fin 2) (z : Circle) (t : ℝ) :
    mvfderiv (𝓡∂ 3) val (collar i (z, t))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => collar i (z, s)) t (1 : ℝ)) =
      (radius i * (Real.sqrt (1 + t ^ 2))⁻¹ ^ 3) •
        !₂[-(t * (turned i z : ℂ).re), -(t * (turned i z : ℂ).im), 1] :=
  mvfderiv_val_velocity (c := fun s : ℝ => collar i (z, s)) (s₀ := t) rfl
    ((((contMDiff_collar i).comp (contMDiff_const.prodMk contMDiff_id)) t).mdifferentiableAt
      (by simp))
    (hasDerivAt_collarPoint_rise i z t)

/-- The fields have the boundary behaviour of the sutured shell. -/
theorem isBoundaryVector_field (a b : ℝ) (p : Shell) :
    sutures.IsBoundaryVector p (field a b p) := by
  have hx : p.val ≠ 0 := norm_ne_zero_iff.1 (norm_val_pos p).ne'
  have side : ∀ h : p ∈ (𝓡∂ 3).boundary Shell, ∀ v : TangentSpace (𝓡∂ 3) p,
      0 < level p.val * ⟪p.val, mvfderiv (𝓡∂ 3) val p v⟫ →
        IsOutwardPointing (𝓡∂ 3) p v := fun h v hv =>
    (isOutwardPointing_iff ((gauge_eq_zero_iff _).2 ((mem_boundary_iff p).1 h)) v).2 hv
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hP, hA⟩
    rw [mem_rPlus_sutures] at hP
    rw [mem_annuli_sutures] at hA
    have hz : edge < axial p.val := by
      refine lt_of_not_ge fun h => hA ⟨hP.1, abs_le.2 ⟨?_, h⟩⟩
      have h2 : edge ≤ latitude p := hP.2
      have := edge_pos
      show -edge ≤ latitude p
      linarith
    refine side hP.1 _ ?_
    rw [mvfderiv_field, inner_ambientField a b hx, levelRate_of_mem_boundary a b hP.1]
    have hl : level p.val ^ 2 = 1 := by
      rcases (mem_boundary_iff p).1 hP.1 with h | h <;> simp [h]
    nlinarith [push_pos hz]
  · rintro ⟨hP, hA⟩
    rw [mem_rMinus_sutures] at hP
    rw [mem_annuli_sutures] at hA
    have hz : axial p.val < -edge := by
      refine lt_of_not_ge fun h => hA ⟨hP.1, abs_le.2 ⟨h, ?_⟩⟩
      have h2 : latitude p ≤ -edge := hP.2
      have := edge_pos
      show latitude p ≤ edge
      linarith
    refine side hP.1 _ ?_
    rw [map_neg, inner_neg_right, mvfderiv_field, inner_ambientField a b hx,
      levelRate_of_mem_boundary a b hP.1]
    have hl : level p.val ^ 2 = 1 := by
      rcases (mem_boundary_iff p).1 hP.1 with h | h <;> simp [h]
    nlinarith [push_neg_of_lt hz]
  · rintro (i : Fin 2) z t ht rfl
    show Sutured.SuturedManifold.IsPositiveMultiple
      (show Space from field a b (collar i (z, t)))
      (show Space from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => collar i (z, s)) t (1 : ℝ))
    refine ⟨Real.sqrt (1 + t ^ 2), by positivity, ?_⟩
    show field a b (collar i (z, t)) = Real.sqrt (1 + t ^ 2) •
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => collar i (z, s)) t (1 : ℝ)
    apply (bijective_mvfderiv_val (collar i (z, t))).1
    rw [map_smul, mvfderiv_collar_vertical, mvfderiv_field]
    have hr : 0 < Real.sqrt (1 + t ^ 2) := by positivity
    have hr2 : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
    have hz : axial (collarPoint i (z, t)) = t / Real.sqrt (1 + t ^ 2) := by
      rw [axial, dirCoord, norm_collarPoint, collarPoint_two,
        mul_div_cancel_left₀ _ (radius_pos i).ne']
    have habs : |axial (collarPoint i (z, t))| ≤ edge := by
      rw [hz, abs_le]
      constructor
      · show -(Real.sqrt 2)⁻¹ ≤ _
        rw [← heightFun_neg_one]
        exact Sutured.Test.strictMono_heightFun.monotone ht.1
      · show _ ≤ (Real.sqrt 2)⁻¹
        rw [← Sutured.Test.heightFun_one]
        exact Sutured.Test.strictMono_heightFun.monotone ht.2
    have hS : levelRate a b (collarPoint i (z, t)) = 0 := by
      rw [show collarPoint i (z, t) = (collar i (z, t)).val from rfl,
        levelRate_of_mem_boundary a b (collar_mem_boundary i _)]
      rw [show axial (collar i (z, t)).val = axial (collarPoint i (z, t)) from rfl,
        push_of_abs_le habs, mul_zero]
    ext j
    show ambientField a b (collarPoint i (z, t)) j = _
    rw [ambientField_apply, hS, hz, norm_collarPoint]
    fin_cases j <;> simp [collarPoint, Sutured.Test.bandPoint] <;> field_simp <;>
      linear_combination (radius i) * hr2

/-- The fields with the height are gradient-like for the two sutures. -/
theorem isGradientLike_field (a b : ℝ) :
    IsGradientLike sutures (field a b) height (fun _ : Fin 1 => southPole)
      (fun _ : Fin 1 => northPole) := by
  have hne : southPole ≠ northPole := fun h => by
    have := congrArg (fun p : Shell => axial p.val) h
    simp only [southPole, northPole, val_mk, axial_polePoint (show (-1 : ℝ) ^ 2 = 1 by norm_num),
      axial_polePoint (show (1 : ℝ) ^ 2 = 1 by norm_num)] at this
    norm_num at this
  have hsq : ∀ {p : Shell}, p ∈ (𝓡∂ 3).boundary Shell → level p.val ^ 2 = 1 := fun {p} h => by
    rcases (mem_boundary_iff p).1 h with h | h <;> simp [h]
  refine ⟨contMDiff_field a b, contMDiff_height,
    ⟨Function.injective_of_subsingleton _, Function.injective_of_subsingleton _, by
      simpa [Set.range_const] using hne⟩, fun p => ?_,
    fun _ => isLowerSaddle_southPole a b, fun _ => isUpperSaddle_northPole a b,
    ⟨height_mem_Icc, ?_, ?_, ?_⟩, ?_, isBoundaryVector_field a b⟩
  · rw [field_eq_zero_iff]
    simp [Set.range_const, or_comm]
  · intro p hp
    rw [mem_rMinus_sutures] at hp
    have hz : axial p.val ≤ -edge := hp.2
    have hw : capWeight (axial p.val) = 1 :=
      capWeight_of_edge_le (by linarith [neg_le_abs (axial p.val)])
    have h0 : expNegInvGlue (edge + axial p.val) = 0 :=
      expNegInvGlue.zero_of_nonpos (by linarith)
    have hD := heightDenom_pos (val_mem p)
    simp only [height, ambientHeight, heightDenom, bumpDiff, hw, hsq hp.1, h0] at hD ⊢
    rw [div_eq_iff hD.ne']
    ring
  · intro p hp
    rw [mem_rPlus_sutures] at hp
    have hz : edge ≤ axial p.val := hp.2
    have hw : capWeight (axial p.val) = 1 :=
      capWeight_of_edge_le (le_trans hz (le_abs_self _))
    have h0 : expNegInvGlue (edge - axial p.val) = 0 :=
      expNegInvGlue.zero_of_nonpos (by linarith)
    have hD := heightDenom_pos (val_mem p)
    simp only [height, ambientHeight, heightDenom, bumpDiff, hw, hsq hp.1, h0] at hD ⊢
    rw [div_eq_iff hD.ne']
    ring
  · intro (i : Fin 2) z
    rw [height_eq_zero_iff, axial, dirCoord, suture_sutures_val]
    simp
  · intro p hedge h0
    refine mfderiv_height_field_pos a b p (fun hl he => ?_) h0
    refine hedge ?_
    have hp : p ∈ (𝓡∂ 3).boundary Shell :=
      (mem_boundary_iff p).2 (sq_eq_one_iff.1 hl)
    obtain ⟨i, ⟨z, t⟩, ht, rfl, -⟩ :=
      exists_collar_eq_of_mem_boundary hp (le_of_eq he)
    have h1 : latitude (collar i (z, t)) ^ 2 = edge ^ 2 := by
      rw [latitude_eq_axial, ← sq_abs, he]
    rw [latitude_collar, edge_sq, div_pow, Real.sq_sqrt (by positivity),
      div_eq_iff (by positivity)] at h1
    rcases sq_eq_one_iff.1 (show t ^ 2 = 1 by linarith) with rfl | rfl
    exacts [⟨i, z, Or.inr rfl⟩, ⟨i, z, Or.inl rfl⟩]

end Sutured.Shell
