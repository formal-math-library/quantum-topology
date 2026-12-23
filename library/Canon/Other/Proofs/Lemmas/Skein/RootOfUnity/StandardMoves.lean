import Canon.Other.Proofs.Lemmas.Analysis.SlowCutoff
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.TubeMoves
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Translations and similarities of a tube near its core

Small translations of the disc and, about the core, any rotation along it combined with any
similarity of the disc are the restrictions of moves supported in the tube.
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff RealInnerProductSpace NNReal

namespace Canon.SolidTorus

/-- The bump that is one on the unit disc and vanishes from radius two on. -/
def shiftBump : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- Short translations cut off by the bump have small derivative. -/
lemma exists_shiftBound : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ c : ℂ, ‖c‖ < δ → ∀ z h : ℂ,
    ‖fderiv ℝ shiftBump z h • c‖ ≤ 1 / 2 * ‖h‖ := by
  obtain ⟨C, hC⟩ := ((shiftBump.contDiff (n := ⊤)).continuous_fderiv
    (by simp)).bounded_above_of_compact_support (shiftBump.hasCompactSupport.fderiv ℝ)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨1 / (2 * (C + 1)), by positivity, by
    rw [div_le_div_iff₀ (by positivity) two_pos]; linarith, fun c hc z h => ?_⟩
  rw [lt_div_iff₀ (by positivity)] at hc
  rw [norm_smul]
  calc ‖fderiv ℝ shiftBump z h‖ * ‖c‖ ≤ C * ‖h‖ * ‖c‖ := by
        gcongr
        exact ((fderiv ℝ shiftBump z).le_opNorm h).trans
          (mul_le_mul_of_nonneg_right (hC z) (norm_nonneg h))
    _ ≤ 1 / 2 * ‖h‖ := by nlinarith [norm_nonneg c, norm_nonneg h]

/-- The length of a short translation. -/
def shiftBound : ℝ := exists_shiftBound.choose

lemma shiftBound_pos : 0 < shiftBound := exists_shiftBound.choose_spec.1

lemma shiftBound_le_half : shiftBound ≤ 1 / 2 := exists_shiftBound.choose_spec.2.1

/-- The translation by `-c` near the axis of the cover, cut off by the bump. -/
def shiftFun (c : ℂ) (q : ℝ × ℂ) : ℝ × ℂ := (q.1, q.2 - shiftBump q.2 • c)

lemma shiftFun_zero (q : ℝ × ℂ) : shiftFun 0 q = q := by simp [shiftFun]

lemma shiftFun_of_norm_le (c : ℂ) {q : ℝ × ℂ} (hq : ‖q.2‖ ≤ 1) :
    shiftFun c q = (q.1, q.2 - c) := by
  simp [shiftFun, shiftBump.one_of_mem_closedBall
    (mem_closedBall_zero_iff.2 (show ‖q.2‖ ≤ shiftBump.rIn from hq))]

lemma hasFDerivAt_shiftFun (c : ℂ) (q : ℝ × ℂ) :
    HasFDerivAt (shiftFun c) ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℂ -
        ((fderiv ℝ shiftBump q.2).smulRight c).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) q :=
  hasFDerivAt_fst.prodMk (hasFDerivAt_snd.sub
    ((((shiftBump.contDiff (n := ⊤)).differentiable (by simp) q.2).hasFDerivAt.smul_const c).comp q
      hasFDerivAt_snd))

/-- A short translation and its shorter ones are a move. -/
theorem isTubeMove_shiftFun {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) (hb : ∀ s, ‖c s‖ < shiftBound) :
    IsTubeMove fun s => shiftFun (c s) where
  smooth := (contDiff_fst.comp contDiff_snd).prodMk ((contDiff_snd.comp contDiff_snd).sub
    ((shiftBump.contDiff.comp (contDiff_snd.comp contDiff_snd)).smul (hc.comp contDiff_fst)))
  periodic s m q := by simp [shiftFun]
  support := ⟨2, fun s q hq => by
    simp [shiftFun, shiftBump.zero_of_le_dist (show shiftBump.rOut ≤ dist q.2 0 by
      rw [dist_zero_right]; exact hq.le)]⟩
  injective s p q e := by
    have hbd := exists_shiftBound.choose_spec.2.2 (c s) (hb s)
    have hl : LipschitzWith (1 / 2) fun z => shiftBump z • c s := by
      refine lipschitzWith_of_nnnorm_fderiv_le
        ((shiftBump.contDiff.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)).smul_const _)
        fun z => ?_
      rw [← NNReal.coe_le_coe, coe_nnnorm]
      refine ContinuousLinearMap.opNorm_le_bound _ (NNReal.coe_nonneg _) fun h => ?_
      rw [((((shiftBump.contDiff (n := ⊤)).differentiable (by simp)
        z).hasFDerivAt.smul_const (c s))).fderiv, ContinuousLinearMap.smulRight_apply]
      simpa using hbd z h
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 e
    refine Prod.ext h₁ (sub_eq_zero.1 (norm_le_zero_iff.1 ?_))
    have := hl.norm_sub_le p.2 q.2
    rw [← sub_eq_sub_iff_sub_eq_sub.1 (show p.2 - shiftBump p.2 • c s =
      q.2 - shiftBump q.2 • c s from h₂)] at this
    push_cast at this
    linarith
  immersive s q := by
    rw [(hasFDerivAt_shiftFun (c s) q).fderiv, injective_iff_map_eq_zero]
    intro v hv
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hv
    simp at h₁ h₂
    refine Prod.ext h₁ (norm_le_zero_iff.1 ?_)
    have := exists_shiftBound.choose_spec.2.2 (c s) (hb s) q.2 v.2
    rw [Complex.real_smul, ← sub_eq_zero.1 h₂] at this
    linarith

/-- Near the axis any translation along it combined with any similarity of the disc extends to a
family of moves from the identity. -/
theorem exists_tubeMove_similarity (θ : ℝ) (κ : ℂ) (ρ : ℝ) :
    ∃ g, IsTubeMove g ∧ (∀ q, g 0 q = q) ∧ ∀ s (q : ℝ × ℂ), ‖q.2‖ ≤ ρ →
      g s q = (q.1 + Real.smoothTransition s * θ,
        Complex.exp ((Real.smoothTransition s : ℂ) * κ) * q.2) := by
  set ε : ℝ := 1 / (4 * |κ.re| + 4)
  have hε : 0 < ε := by positivity
  have hεκ : 4 * |κ.re| * ε < 1 := by
    rw [show 4 * |κ.re| * ε = 4 * |κ.re| / (4 * |κ.re| + 4) by simp [ε]; ring,
      div_lt_one (by positivity)]
    linarith
  set σ : ℝ := slowRadius ε / (ρ ^ 2 + 1)
  have hσ : 0 < σ := div_pos (slowRadius_pos hε) (by positivity)
  set ψ : ℝ → ℝ := fun t => slowCutoff ε (σ * t)
  have hψ : ContDiff ℝ ∞ ψ := (contDiff_slowCutoff hε).comp (contDiff_const.mul contDiff_id)
  have hslope : ∀ t, 0 ≤ t → |t * deriv ψ t| ≤ 2 * ε := fun t ht => by
    have hd : HasDerivAt ψ (deriv (slowCutoff ε) (σ * t) * σ) t := by
      exact (((contDiff_slowCutoff hε).differentiable (by simp) (σ * t)).hasDerivAt.comp t
        ((hasDerivAt_id' t).const_mul σ)).congr_deriv (by simp)
    rw [hd.deriv, mul_comm _ σ]
    calc |t * (σ * deriv (slowCutoff ε) (σ * t))|
        = |σ * t * deriv (slowCutoff ε) (σ * t)| := by ring_nf
      _ ≤ 2 * ε := abs_mul_deriv_slowCutoff_le hε (mul_nonneg hσ.le ht)
  have hpos : ∀ s t : ℝ, 0 ≤ t → 0 < 1 + 2 * Real.smoothTransition s * κ.re * (t * deriv ψ t) :=
    fun s t ht => by
    have h : |2 * Real.smoothTransition s * κ.re * (t * deriv ψ t)| ≤ 2 * |κ.re| * (2 * ε) := by
      rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg (Real.smoothTransition.nonneg s)]
      gcongr
      · exact mul_le_of_le_one_right zero_le_two (Real.smoothTransition.le_one s)
      · exact hslope t ht
    nlinarith [abs_le.1 h]
  let g : ℝ → ℝ × ℂ → ℝ × ℂ := fun s q =>
    (q.1 + Real.smoothTransition s * ψ (‖q.2‖ ^ 2) * θ,
      Complex.exp (((Real.smoothTransition s * ψ (‖q.2‖ ^ 2) : ℝ) : ℂ) * κ) * q.2)
  have hnorm : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℂ) => ‖p.2.2‖ ^ 2 :=
    (contDiff_norm_sq ℝ).comp (contDiff_snd.comp contDiff_snd)
  have hmono : ∀ s, StrictMonoOn
      (fun t => t * Real.exp (2 * Real.smoothTransition s * κ.re * ψ t)) (Ici 0) := fun s => by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (continuous_id.mul (Real.continuous_exp.comp
        (continuous_const.mul hψ.continuous))).continuousOn fun t ht => ?_
    rw [interior_Ici] at ht
    rw [((hasDerivAt_id' t).fun_mul
      (((hψ.differentiable (by simp) t).hasDerivAt.const_mul _).exp)).deriv]
    have := Real.exp_pos (2 * Real.smoothTransition s * κ.re * ψ t)
    nlinarith [hpos s t (le_of_lt ht), mem_Ioi.1 ht]
  refine ⟨g, ⟨?_, fun s m q => ?_, ⟨√(ε / σ), fun s q hq => ?_⟩, fun s p q e => ?_,
    fun s q => ?_⟩, fun q => by simp [g, Real.smoothTransition.zero], fun s q hq => ?_⟩
  · refine ((contDiff_fst.comp contDiff_snd).add
      (((Real.smoothTransition.contDiff.comp contDiff_fst).mul (hψ.comp hnorm)).mul
        contDiff_const)).prodMk ?_
    exact ((Complex.ofRealCLM.contDiff.comp
      ((Real.smoothTransition.contDiff.comp contDiff_fst).mul (hψ.comp hnorm))).mul
        contDiff_const).cexp.mul (contDiff_snd.comp contDiff_snd)
  · simp only [g, Prod.fst_add, Prod.snd_add, add_zero, Prod.mk_add_mk]
    ring_nf
  · have hz : ψ (‖q.2‖ ^ 2) = 0 := by
      refine slowCutoff_eq_zero hε ?_
      rw [← div_le_iff₀' hσ, ← Real.sq_sqrt (div_nonneg hε.le hσ.le)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hq.le 2
    simp [g, hz]
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 e
    have hn : ‖p.2‖ ^ 2 = ‖q.2‖ ^ 2 := by
      refine (hmono s).injOn (mem_Ici.2 (sq_nonneg _)) (mem_Ici.2 (sq_nonneg _)) ?_
      have h₃ := congrArg (fun z : ℂ => ‖z‖ ^ 2) h₂
      simp only [g, norm_mul, mul_pow, Complex.norm_exp, ← Real.exp_nat_mul,
        Complex.re_ofReal_mul] at h₃
      push_cast at h₃
      ring_nf at h₃ ⊢
      exact h₃
    simp only [g, hn] at h₁ h₂
    exact Prod.ext (by simpa using h₁) (mul_left_cancel₀ (Complex.exp_ne_zero _) h₂)
  · set α := Real.smoothTransition s
    set t := ‖q.2‖ ^ 2
    have hN : HasFDerivAt (fun p : ℝ × ℂ => ψ (‖p.2‖ ^ 2))
        (deriv ψ t • ((2 • innerSL ℝ q.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) q :=
      (hψ.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt q hasFDerivAt_snd.norm_sq
    have hd : HasFDerivAt (g s) _ q :=
      (hasFDerivAt_fst.add ((hN.const_mul α).mul_const θ)).prodMk
        (((Complex.ofRealCLM.hasFDerivAt.comp q (hN.const_mul α)).mul_const κ).cexp.mul'
          hasFDerivAt_snd)
    rw [hd.fderiv, injective_iff_map_eq_zero]
    intro v hv
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hv
    set i := ⟪q.2, v.2⟫
    set e := Complex.exp (((α * ψ t : ℝ) : ℂ) * κ)
    have hi : v.2 + (((α * (deriv ψ t * (2 * i)) : ℝ) : ℂ) * κ) * q.2 = 0 := by
      refine mul_left_cancel₀ (Complex.exp_ne_zero (((α * ψ t : ℝ) : ℂ) * κ)) ?_
      rw [mul_zero]
      refine Eq.trans ?_ h₂
      simp [i, t, α]
      ring
    have h0 : i = 0 := by
      have h₃ := congrArg (fun z => ⟪q.2, z⟫) hi
      have hw : ∀ w : ℂ, ⟪q.2, w * q.2⟫ = w.re * t := fun w => by
        rw [Complex.inner, show w * q.2 * starRingEnd ℂ q.2 = w * ((t : ℝ) : ℂ) by
          rw [mul_assoc, Complex.mul_conj']; simp [t]]
        simp
      simp only [inner_add_right, inner_zero_right, hw, Complex.re_ofReal_mul] at h₃
      change i + _ = 0 at h₃
      have h₄ : i * (1 + 2 * α * κ.re * (t * deriv ψ t)) = 0 := by linear_combination h₃
      exact (mul_eq_zero.1 h₄).resolve_right (hpos s t (sq_nonneg _)).ne'
    rw [h0] at hi
    refine Prod.ext ?_ (by simpa using hi)
    have hv2 : v.2 = 0 := by simpa using hi
    simpa [hv2] using h₁
  · have h1 : ψ (‖q.2‖ ^ 2) = 1 := by
      refine slowCutoff_eq_one hε ?_
      rw [show σ * ‖q.2‖ ^ 2 = slowRadius ε * (‖q.2‖ ^ 2 / (ρ ^ 2 + 1)) by simp [σ]; ring]
      refine mul_le_of_le_one_right (slowRadius_pos hε).le ((div_le_one (by positivity)).2 ?_)
      nlinarith [pow_le_pow_left₀ (norm_nonneg q.2) hq 2]
    simp [g, h1]

end Canon.SolidTorus

end
