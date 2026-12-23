/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.Append
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.HopfPair
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.Twist

/-!
# The braid of two bundles turning about one another

The loop of two small bundles about opposite points of the turning circle is one full turn of the
two bundles, each turned back once, side by side.  So its braid is the full twist times the two
braids, each divided by the full twist of its own strands, side by side.

## Main results

* `SkeinStructure.PlaneCurve.HasPlaneBraid.unturn`: a loop turned back once.
* `SkeinStructure.PlaneCurve.HasPlaneBraid.hopfLoop`: the braid of the two bundles.
-/

open scoped ContDiff
open Complex Braid Homfly.AnnulusLoop

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {n m : ℕ} {π : Equiv.Perm (Fin n)} {π' : Equiv.Perm (Fin m)} {Y : Fin n → ℝ → ℂ}
  {Y' : Fin m → ℝ → ℂ}

/-- A loop of points turned back once. -/
theorem IsPlaneLoop.unturn {A : Type*} {ρ : Equiv.Perm A} {Z : A → ℝ → ℂ}
    (h : IsPlaneLoop ρ Z) :
    IsPlaneLoop ρ fun a θ => Complex.exp (-(θ * I)) * Z a θ where
  contDiff a := (((ofRealCLM.contDiff.mul contDiff_const).neg).cexp).mul (h.contDiff a)
  injective θ a b hab := h.injective θ a b (mul_left_cancel₀ (Complex.exp_ne_zero _) hab)
  shift a θ := by
    simp only [h.shift, Complex.exp_neg, exp_add_two_pi]

/-- Turning undoes turning back. -/
theorem turnLoop_unturn {A : Type*} (Z : A → ℝ → ℂ) :
    turnLoop (fun a θ => Complex.exp (-(θ * I)) * Z a θ) = Z := by
  funext a θ
  simp [turnLoop, ← mul_assoc, ← Complex.exp_add]

/-- **A loop turned back once** has the braid divided by the full twist. -/
theorem HasPlaneBraid.unturn (hY : IsPlaneLoop π Y) {β : BraidGroup n}
    (h : HasPlaneBraid π Y β) :
    HasPlaneBraid π (fun a θ => Complex.exp (-(θ * I)) * Y a θ) ((garside n ^ 2)⁻¹ * β) := by
  obtain ⟨δ, hδ⟩ := hY.unturn.exists_hasPlaneBraid
  have h' := hδ.turn hY.unturn
  rw [turnLoop_unturn] at h'
  obtain ⟨c, hc⟩ := isConj_iff.1 (h'.isConj h)
  refine hδ.of_isConj (isConj_iff.2 ⟨c, ?_⟩)
  have hcen : c * garside n ^ 2 = garside n ^ 2 * c :=
    Subgroup.mem_center_iff.1 (garside_sq_mem_center n) c
  rw [← hc, ← mul_assoc c (garside n ^ 2), hcen]
  simp only [mul_assoc, inv_mul_cancel_left]

/-- Multiplying a loop by a constant, and moving it, gives a homotopic loop when the segment of
constants from `1` avoids `0`. -/
theorem IsPlaneLoop.planeHomotopic_affine {A : Type*} {ρ : Equiv.Perm A} {Z : A → ℝ → ℂ}
    (h : IsPlaneLoop ρ Z) (p : ℂ) {c : ℂ}
    (hc : ∀ u ∈ Set.Icc (0 : ℝ) 1, ((1 - u : ℝ) : ℂ) + (u : ℂ) * c ≠ 0) :
    PlaneHomotopic ρ Z fun a θ => p + c * Z a θ := by
  have hc0 : c ≠ 0 := by simpa using hc 1 ⟨zero_le_one, le_rfl⟩
  refine .of_segment h ⟨fun a => contDiff_const.add (contDiff_const.mul (h.contDiff a)),
    fun θ a b e => h.injective θ a b (mul_left_cancel₀ hc0 (add_left_cancel e)),
    fun a θ => by simp only [h.shift]⟩ fun u hu θ a b e => h.injective θ a b ?_
  exact mul_left_cancel₀ (hc u hu) (by linear_combination e)

/-- **The braid of two bundles turning about one another.** -/
theorem HasPlaneBraid.hopfLoop (hY : IsPlaneLoop π Y) (hY' : IsPlaneLoop π' Y') {ε : ℝ}
    (hε : 0 < ε) (hεY : ∀ a θ, ε * ‖Y a θ‖ < 1) (hεY' : ∀ b θ, ε * ‖Y' b θ‖ < 1)
    {β : BraidGroup n} {γ : BraidGroup m} (hβ : HasPlaneBraid π Y β)
    (hγ : HasPlaneBraid π' Y' γ) :
    HasPlaneBraid (sideEquiv π π') (SkeinStructure.PlaneCurve.hopfLoop 1 ε Y Y')
      (garside (n + m) ^ 2 *
        (BraidGroup.shiftHom 0 (show 0 + n ≤ n + m by omega) ((garside n ^ 2)⁻¹ * β) *
          BraidGroup.shiftHom n (le_refl (n + m)) ((garside m ^ 2)⁻¹ * γ))) := by
  set c : ℂ := I * ε with hc
  have hne : ∀ u ∈ Set.Icc (0 : ℝ) 1, ((1 - u : ℝ) : ℂ) + (u : ℂ) * c ≠ 0 := fun u _ e => by
    simp [Complex.ext_iff, hc, hε.ne'] at e
    linarith [e.1, e.2]
  have hU := hY.unturn.planeHomotopic_affine I hne
  have hU' := hY'.unturn.planeHomotopic_affine (-I) hne
  have hsep : ∀ θ a b, (-I + c * (Complex.exp (-((θ : ℝ) * I)) * Y' b θ)).im <
      (I + c * (Complex.exp (-((θ : ℝ) * I)) * Y a θ)).im := fun θ a b => by
    have e : ∀ z : ℂ, (c * z).im = ε * z.re := fun z => by simp [hc]
    have hn : ∀ z : ℂ, ‖Complex.exp (-((θ : ℝ) * I)) * z‖ = ‖z‖ := fun z => by
      simp [Complex.norm_exp]
    have e₁ := Complex.abs_re_le_norm (Complex.exp (-((θ : ℝ) * I)) * Y a θ)
    have e₂ := Complex.abs_re_le_norm (Complex.exp (-((θ : ℝ) * I)) * Y' b θ)
    rw [hn] at e₁ e₂
    simp only [Complex.add_im, Complex.neg_im, Complex.I_im, e]
    nlinarith [mul_le_mul_of_nonneg_left (abs_le.1 e₁).1 hε.le,
      mul_le_mul_of_nonneg_left (abs_le.1 e₂).2 hε.le, hεY a θ, hεY' b θ]
  have hV := HasPlaneBraid.append hU.isPlaneLoop_right hU'.isPlaneLoop_right hsep
    ((hβ.unturn hY).of_homotopic hU) ((hγ.unturn hY').of_homotopic hU')
  have hl := hU.isPlaneLoop_right.append hU'.isPlaneLoop_right fun θ a b e =>
    (hsep θ a b).ne' (congrArg Complex.im e)
  have hT := hV.turn hl
  have hF := isPlaneLoop_hopfLoop hY hY' (c := 1) norm_one hε hεY hεY'
  refine hT.of_homotopic (PlaneHomotopic.symm ?_)
  have hI : ∀ u ∈ Set.Icc (0 : ℝ) 1, ((1 - u : ℝ) : ℂ) + (u : ℂ) * I ≠ 0 := fun u _ e => by
    simp [Complex.ext_iff] at e
    linarith [e.1, e.2]
  convert hF.planeHomotopic_affine 0 hI using 1
  funext k θ
  have hexp : Complex.exp (θ * I) * Complex.exp (-(θ * I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  refine Fin.addCases (fun a => ?_) (fun b => ?_) k <;>
    simp only [turnLoop, SkeinStructure.PlaneCurve.hopfLoop, Fin.append_left, Fin.append_right,
      zero_add, one_mul, hc]
  · linear_combination (I * ε * Y a θ) * hexp
  · linear_combination (I * ε * Y' b θ) * hexp

end SkeinStructure.PlaneCurve
