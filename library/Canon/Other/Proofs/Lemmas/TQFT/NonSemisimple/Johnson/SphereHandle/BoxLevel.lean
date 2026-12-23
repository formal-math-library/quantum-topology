import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Manifold.Surgery.Gluing
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Straightening a level function in a box

A function of the sphere that has in a box the sign of the first coordinate is changed, inside the
box alone, to one which is this coordinate on the ball of radius two, with the same sign everywhere
and again no critical zero.

## Main results

* `Canon.SphereHandle.contMDiff_extend_zero`
* `Canon.SphereHandle.exists_boxLevel`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.SphereHandle

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {Φ : E3 → SphereThree}

/-- A smooth function of the box with compact support, extended by zero, is smooth. -/
theorem contMDiff_extend_zero (hΦ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Φ) (hinj : Injective Φ)
    {h : E3 → ℝ} (hh : ContDiff ℝ ∞ h) (hsupp : HasCompactSupport h) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (extend Φ h 0) := fun q ↦ by
  by_cases hr : q ∈ range Φ
  · obtain ⟨y, rfl⟩ := hr
    have hl := hΦ y
    refine ((hh.contMDiff y).comp_of_eq hl.localInverse_contMDiffAt
      (hl.localInverse_eventuallyEq_left.self_of_nhds)).congr_of_eventuallyEq ?_
    filter_upwards [hl.localInverse_eventuallyEq_right] with z hz
    exact (congrArg (extend Φ h 0) hz).symm.trans (hinj.extend_apply _ _ _)
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(hsupp.image hΦ.contMDiff.continuous).isClosed.isOpen_compl.mem_nhds
      fun ⟨y, _, e⟩ ↦ hr ⟨y, e⟩] with z hz
    by_cases hz' : z ∈ range Φ
    · obtain ⟨y, rfl⟩ := hz'
      rw [hinj.extend_apply]
      exact image_eq_zero_of_notMem_tsupport fun e ↦ hz ⟨y, e, rfl⟩
    · exact extend_apply' _ _ _ hz'

/-- A function with the sign of the first coordinate in a box is straightened inside the box. -/
theorem exists_boxLevel (hΦ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Φ) (hinj : Injective Φ)
    {f : SphereThree → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ q, f q = 0 → differential (𝓡 3) 𝓘(ℝ, ℝ) f q ≠ 0)
    (hfΦ : ∀ y, SignType.sign (f (Φ y)) = SignType.sign (y 0)) :
    ∃ f' : SphereThree → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f' ∧
      (∀ q, f' q = 0 → differential (𝓡 3) 𝓘(ℝ, ℝ) f' q ≠ 0) ∧
      (∀ q, SignType.sign (f' q) = SignType.sign (f q)) ∧ (∀ y, ‖y‖ ≤ 2 → f' (Φ y) = y 0) := by
  let b : ContDiffBump (0 : E3) := ⟨2, 3, two_pos, by norm_num⟩
  have hFs : ContDiff ℝ ∞ (f ∘ Φ) := contMDiff_iff_contDiff.1 (hf.comp hΦ.contMDiff)
  let k : E3 → ℝ := fun y ↦ b y * (y 0 - f (Φ y))
  have hk : ContDiff ℝ ∞ k := b.contDiff.mul ((by fun_prop : ContDiff ℝ ∞ fun y : E3 ↦ y 0).sub hFs)
  have hks : HasCompactSupport k := b.hasCompactSupport.mul_right
  let f' : SphereThree → ℝ := fun q ↦ f q + extend Φ k 0 q
  have hf' : ∀ y, f' (Φ y) = (1 - b y) * f (Φ y) + b y * y 0 := fun y ↦ by
    simp only [f', hinj.extend_apply, k]; ring
  have hout : ∀ q ∉ range Φ, f' q = f q := fun q hq ↦ by
    simp only [f', extend_apply' _ _ _ hq, Pi.zero_apply, add_zero]
  have hsign : ∀ q, SignType.sign (f' q) = SignType.sign (f q) := fun q ↦ by
    by_cases hq : q ∈ range Φ
    · obtain ⟨y, rfl⟩ := hq
      rw [hf']
      have h0 : 0 ≤ b y := b.nonneg
      have h1 : b y ≤ 1 := b.le_one
      have hs := hfΦ y
      rcases lt_trichotomy (y 0) 0 with hy | hy | hy
      · rw [sign_neg hy, sign_eq_neg_one_iff] at hs
        rw [sign_neg hs, sign_eq_neg_one_iff]
        rcases h1.lt_or_eq with h1 | h1
        · nlinarith [mul_nonpos_of_nonneg_of_nonpos h0 hy.le]
        · rw [h1]; linarith
      · rw [hy, sign_zero, sign_eq_zero_iff] at hs
        simp [hy, hs]
      · rw [sign_pos hy, sign_eq_one_iff] at hs
        rw [sign_pos hs, sign_eq_one_iff]
        rcases h1.lt_or_eq with h1 | h1
        · nlinarith [mul_nonneg h0 hy.le]
        · rw [h1]; linarith
    · rw [hout q hq]
  have hsm : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f' := hf.add (contMDiff_extend_zero hΦ hinj hk hks)
  refine ⟨f', hsm, fun q hq hd ↦ ?_, hsign, fun y hy ↦ ?_⟩
  · have hq0 : f q = 0 := by
      have := hsign q
      rwa [hq, sign_zero, eq_comm, sign_eq_zero_iff] at this
    by_cases hr : q ∈ range Φ
    · obtain ⟨y, rfl⟩ := hr
      have hy0 : y 0 = 0 := by
        have := hfΦ y
        rwa [hq0, sign_zero, eq_comm, sign_eq_zero_iff] at this
      set e : E3 := EuclideanSpace.single 0 1
      have hline : HasDerivAt (fun t : ℝ ↦ y + t • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add y
      obtain ⟨a, ha, hpos⟩ : ∃ a, HasDerivAt (fun t : ℝ ↦ f (Φ (y + t • e))) a 0 ∧ 0 ≤ a := by
        have h := ((hFs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline)
        refine ⟨_, h, ge_of_tendsto
          ((hasDerivAt_iff_tendsto_slope.1 h).mono_left (nhdsGT_le_nhdsNE 0)) ?_⟩
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        have := hfΦ (y + t • e)
        rw [show (y + t • e) 0 = t by simp [e, hy0], sign_pos ht, sign_eq_one_iff] at this
        simp only [slope_def_field, comp_apply, sub_zero]
        rw [zero_smul, add_zero, hq0, sub_zero]
        positivity
      have hb := (b.contDiff.differentiable (n := 1) one_ne_zero _).hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) hline
      have hder := ((hb.const_sub 1).mul ha).add (hb.mul (hasDerivAt_id (0 : ℝ)))
      simp only [comp_apply, zero_smul, add_zero, hq0, mul_zero, id_eq, zero_add, mul_one] at hder
      have hg : (fun t : ℝ ↦ f' (Φ (y + t • e))) =ᶠ[𝓝 0]
          fun t ↦ (1 - b (y + t • e)) * f (Φ (y + t • e)) + b (y + t • e) * t :=
        .of_forall fun t ↦ by
          show f' _ = _
          rw [hf', show (y + t • e) 0 = t by simp [e, hy0]]
      have hder' := hder.congr_of_eventuallyEq hg
      have hz : fderiv ℝ (f' ∘ Φ) y = 0 := by
        have hc : differential (𝓡 3) 𝓘(ℝ, ℝ) (f' ∘ Φ) y = 0 := by
          rw [differential_comp (hsm.mdifferentiableAt (by simp))
            ((hΦ y).contMDiffAt.mdifferentiableAt (by simp)), hd, ContinuousLinearMap.zero_comp]
        rwa [differential, mfderiv_eq_fderiv] at hc
      have hz0 := ((contMDiff_iff_contDiff.1 (hsm.comp hΦ.contMDiff)).differentiable (by simp)
        _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
      rw [show fderiv ℝ (f' ∘ Φ) (y + (0 : ℝ) • e) = 0 by simpa using hz] at hz0
      have heq := hder'.unique hz0
      rw [zero_apply] at heq
      have hby : b y = 0 := by
        nlinarith [b.le_one (x := y), b.nonneg (x := y), mul_nonneg
          (sub_nonneg.2 (b.le_one (x := y))) hpos]
      have hk0 : fderiv ℝ k y = 0 := by
        have := ((b.contDiff.differentiable (n := 1) one_ne_zero y).hasFDerivAt.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.sub
            (hFs.differentiable (by simp) y).hasFDerivAt)).fderiv
        refine this.trans ?_
        simp [hby, hy0, hq0]
      have hF : fderiv ℝ (f ∘ Φ) y = 0 := by
        have he : f' ∘ Φ = (f ∘ Φ) + k := funext fun z ↦ by
          simp [f', hinj.extend_apply]
        rw [he, fderiv_add (hFs.differentiable (by simp) y) (hk.differentiable (by simp) y), hk0,
          add_zero] at hz
        exact hz
      refine hreg _ hq0 (ContinuousLinearMap.ext fun v ↦ ?_)
      obtain ⟨u, rfl⟩ := (bijective_differential (hΦ y) (by simp)).2 v
      rw [zero_apply, ← ContinuousLinearMap.comp_apply, ← differential_comp
        (hf.mdifferentiableAt (by simp)) ((hΦ y).contMDiffAt.mdifferentiableAt (by simp)),
        differential, mfderiv_eq_fderiv, hF]
      rfl
    · refine hreg q hq0 ((Filter.EventuallyEq.mfderiv_eq (?_ : f =ᶠ[𝓝 q] f')).trans hd)
      filter_upwards [(hks.image hΦ.contMDiff.continuous).isClosed.isOpen_compl.mem_nhds
        fun ⟨y, _, e⟩ ↦ hr ⟨y, e⟩] with z hz
      show f z = f z + extend Φ k 0 z
      by_cases hz' : z ∈ range Φ
      · obtain ⟨y, rfl⟩ := hz'
        rw [hinj.extend_apply, image_eq_zero_of_notMem_tsupport fun e ↦ hz ⟨y, e, rfl⟩, add_zero]
      · rw [extend_apply' _ _ _ hz', Pi.zero_apply, add_zero]
  · rw [hf', b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hy)]
    ring

end Canon.SphereHandle

end
