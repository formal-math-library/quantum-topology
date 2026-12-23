import Canon.Other.Proofs.Lemmas.Skein.ParallelCopies.Family
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Interpolating between two bands along the same framed curve

Two maps of the strip with the same middle and the same framing across are the ends, near the
middle, of a family of such maps: in a chart they are interpolated linearly over an arc of the
curve, and finitely many arcs cover it.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology Real

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {b : ℝ → TangentBundle I M}

/-- An angle with the larger cosine is the smaller one, up to a whole number of turns. -/
theorem exists_int_abs_sub_lt {m r t : ℝ} (hr : 0 < r) (hr' : r < 1 / 2)
    (h : Real.cos (2 * π * r) < Real.cos (2 * π * (t - m))) : ∃ k : ℤ, |t - k - m| < r := by
  refine ⟨round (t - m), ?_⟩
  set d := t - m - round (t - m)
  have hd : |d| ≤ 1 / 2 := abs_sub_round (t - m)
  rw [show t - round (t - m) - m = d by simp only [d]; ring]
  have hc : Real.cos (2 * π * |d|) = Real.cos (2 * π * (t - m)) := by
    rw [show 2 * π * |d| = |2 * π * d| by rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)],
      Real.cos_abs, show 2 * π * d = 2 * π * (t - m) - (round (t - m) : ℤ) * (2 * π) by
        simp only [d]; ring, Real.cos_sub_int_mul_two_pi]
  by_contra hle
  have hπ := Real.pi_pos
  have : Real.cos (2 * π * |d|) ≤ Real.cos (2 * π * r) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (by nlinarith [hd]) (by nlinarith [not_lt.1 hle])
  linarith [hc ▸ this]

/-- One step: over an arc inside a chart the last member is pushed onto the second band. -/
theorem IsStripFamily.exists_step {e e' : ℝ × ℝ → M} (he' : IsStripFamily I b fun z => e' z.2)
    {m r : ℝ} (hr : 0 < r) (hr' : r < 1 / 2)
    (hsrc : ∀ t ∈ Icc (m - r) (m + r), (b t).proj ∈ (extChartAt I (b m).proj).source) {T : Set ℝ}
    {G : ℝ × ℝ × ℝ → M} (hG : IsStripFamily I b G)
    (h0 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t, G (0, t, s) = e (t, s))
    (h1 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ T, G (1, t, s) = e' (t, s)) :
    ∃ G' : ℝ × ℝ × ℝ → M, IsStripFamily I b G' ∧ (∀ᶠ s in 𝓝 (0 : ℝ), ∀ t, G' (0, t, s) = e (t, s)) ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ T ∪ {t | Real.cos (2 * π * (r / 3)) < Real.cos (2 * π * (t - m))},
        G' (1, t, s) = e' (t, s) := by
  classical
  set x := (b m).proj
  set φ := extChartAt I x
  set τ := Real.smoothTransition
  set c : ℝ → ℝ := fun t => Real.cos (2 * π * (t - m))
  set k₀ := Real.cos (2 * π * (r / 3))
  set k₁ := Real.cos (2 * π * (2 * r / 3))
  set k₂ := Real.cos (2 * π * r)
  have hπ := Real.pi_pos
  have hk₁ : k₁ < k₀ := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith)
    (by nlinarith)
  have hk₂ : k₂ < k₁ := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith)
    (by nlinarith)
  set β : ℝ → ℝ := fun t => τ ((c t - k₁) / (k₀ - k₁))
  have hβc : ContDiff ℝ ∞ β := Real.smoothTransition.contDiff.comp
    ((((Real.contDiff_cos.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))).sub
      contDiff_const).div_const _)
  have hβ0 : ∀ t, c t ≤ k₁ → β t = 0 := fun t h =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hβ1 : ∀ t, k₀ ≤ c t → β t = 1 := fun t h =>
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
  have hcper : Periodic c 1 := fun t => by
    show Real.cos (2 * π * (t + 1 - m)) = _
    rw [show 2 * π * (t + 1 - m) = 2 * π * (t - m) + 2 * π by ring, Real.cos_add_two_pi]
  -- the tube inside the chart
  set comb : ℝ × ℝ × ℝ → ℝ → E := fun z w =>
    (1 - w) • φ (G z) + w • φ (e' z.2)
  have htube : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (m - r) (m + r),
      q.2.1 ∈ Icc (0 : ℝ) 1 → G (q.1, q.2.2, s) ∈ φ.source ∧ e' (q.2.2, s) ∈ φ.source ∧
        comb (q.1, q.2.2, s) q.2.1 ∈ φ.target := by
    refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
      ).eventually_forall_of_forall_eventually fun q hq => ?_
    obtain ⟨u, w, t⟩ := q
    obtain ⟨-, -, ht⟩ := hq
    have hp : G (u, t, 0) = (b t).proj := hG.middle u t
    have hp' : e' (t, 0) = (b t).proj := he'.middle u t
    have hz : Continuous fun z : ℝ × ℝ × ℝ × ℝ => (z.2.1, z.2.2.2, z.1) := by fun_prop
    have k1 : ∀ᶠ z : ℝ × ℝ × ℝ × ℝ in 𝓝 (0, u, w, t), G (z.2.1, z.2.2.2, z.1) ∈ φ.source :=
      ((hG.smooth.continuous.comp hz).continuousAt).eventually_mem
        ((isOpen_extChartAt_source x).mem_nhds (by show G (u, t, 0) ∈ _; rw [hp]; exact hsrc t ht))
    have k2 : ∀ᶠ z : ℝ × ℝ × ℝ × ℝ in 𝓝 (0, u, w, t), e' (z.2.2.2, z.1) ∈ φ.source :=
      ((he'.smooth.continuous.comp hz).continuousAt).eventually_mem
        ((isOpen_extChartAt_source x).mem_nhds (by show e' (t, 0) ∈ _; rw [hp']; exact hsrc t ht))
    have hval : comb (u, t, 0) w = φ (b t).proj := by
      show (1 - w) • φ (G (u, t, 0)) + w • φ (e' (t, 0)) = _
      rw [hp, hp', ← add_smul, sub_add_cancel, one_smul]
    have hcont : ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ => comb (z.2.1, z.2.2.2, z.1) z.2.2.1)
        (0, u, w, t) := by
      have hφ1 : ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ => φ (G (z.2.1, z.2.2.2, z.1))) (0, u, w, t) :=
        ContinuousAt.comp (g := φ) (continuousAt_extChartAt' (by
          show G (u, t, 0) ∈ φ.source; rw [hp]; exact hsrc t ht))
          (hG.smooth.continuous.comp hz).continuousAt
      have hφ2 : ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ => φ (e' (z.2.2.2, z.1))) (0, u, w, t) :=
        ContinuousAt.comp (g := φ) (continuousAt_extChartAt' (by
          show e' (t, 0) ∈ φ.source; rw [hp']; exact hsrc t ht))
          (he'.smooth.continuous.comp hz).continuousAt
      have hw : ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ => z.2.2.1) (0, u, w, t) := by fun_prop
      exact ((continuousAt_const.sub hw).smul hφ1).add (hw.smul hφ2)
    have hwI : ∀ᶠ z : ℝ × ℝ × ℝ × ℝ in 𝓝 (0, u, w, t), G (z.2.1, z.2.2.2, z.1) ∈ φ.source ∧
        e' (z.2.2.2, z.1) ∈ φ.source := k1.and k2
    filter_upwards [hwI, hcont.preimage_mem_nhds (t := {y | y ∈ range I → y ∈ φ.target}) (by
      show {y | y ∈ range I → y ∈ φ.target} ∈ 𝓝 (comb (u, t, 0) w)
      rw [hval]
      exact eventually_nhdsWithin_iff.1
        (extChartAt_target_mem_nhdsWithin_of_mem (φ.map_source (hsrc t ht))))] with z hz hz'
    intro hzw
    refine ⟨hz.1, hz.2, hz' ?_⟩
    exact (I.convex_range) (extChartAt_target_subset_range x (φ.map_source hz.1))
      (extChartAt_target_subset_range x (φ.map_source hz.2)) (by linarith [hzw.2])
      hzw.1 (by ring)
  obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1 htube
  -- the cut off height
  let χ : ContDiffBump (0 : ℝ) := ⟨η / 4, η / 2, by linarith, by linarith⟩
  set ρ : ℝ → ℝ := fun s => s * χ s
  have hρc : ContDiff ℝ ∞ ρ := contDiff_id.mul χ.contDiff
  have hρ : ∀ s, |ρ s| < η := fun s => by
    rcases lt_or_ge |s| (η / 2) with h | h
    · rw [abs_mul, abs_of_nonneg χ.nonneg]
      calc |s| * χ s ≤ |s| * 1 := mul_le_mul_of_nonneg_left χ.le_one (abs_nonneg s)
        _ < η := by linarith
    · rw [show ρ s = s * χ s from rfl, χ.zero_of_le_dist (by rwa [dist_zero_right]), mul_zero,
        abs_zero]
      exact hη
  have hρid : ∀ᶠ s in 𝓝 (0 : ℝ), ρ s = s := by
    filter_upwards [χ.eventuallyEq_one] with s hs
    show s * χ s = s
    rw [hs, Pi.one_apply, mul_one]
  have hρ0 : ρ 0 = 0 := zero_mul _
  -- the new family
  set P : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun z => (τ z.1, z.2.1, ρ z.2.2)
  have hP : ContDiff ℝ ∞ P := (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
    ((contDiff_fst.comp contDiff_snd).prodMk (hρc.comp (contDiff_snd.comp contDiff_snd)))
  set W : ℝ × ℝ × ℝ → ℝ := fun z => τ z.1 * β z.2.1
  have hW : ContDiff ℝ ∞ W := (Real.smoothTransition.contDiff.comp contDiff_fst).mul
    (hβc.comp (contDiff_fst.comp contDiff_snd))
  have hin : ∀ z, k₂ < c z.2.1 → G (P z) ∈ φ.source ∧ e' (P z).2 ∈ φ.source ∧
      comb (P z) (W z) ∈ φ.target := by
    intro z hz
    obtain ⟨k, hk⟩ := exists_int_abs_sub_lt hr hr' hz
    have hd : dist (ρ z.2.2) 0 < η := by rw [dist_zero_right]; exact hρ _
    have h := hη' hd (τ z.1, W z, z.2.1 - k)
      ⟨⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
        ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
          mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
            (Real.smoothTransition.le_one _)⟩,
        by have := abs_lt.1 hk; constructor <;> linarith⟩
      ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
        mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
          (Real.smoothTransition.le_one _)⟩
    have e₁ : G (τ z.1, z.2.1 - k, ρ z.2.2) = G (P z) := by
      have := (hG.periodic (τ z.1) (ρ z.2.2)).sub_int_mul_eq k (x := z.2.1)
      rwa [mul_one] at this
    have e₂ : e' (z.2.1 - k, ρ z.2.2) = e' (P z).2 := by
      have := (he'.periodic (τ z.1) (ρ z.2.2)).sub_int_mul_eq k (x := z.2.1)
      rwa [mul_one] at this
    dsimp only [comb] at h ⊢
    rw [e₁, e₂] at h
    exact h
  set G' : ℝ × ℝ × ℝ → M := fun z =>
    if k₂ < c z.2.1 then φ.symm (comb (P z) (W z)) else G (P z)
  have hGout : ∀ z, c z.2.1 ≤ k₁ → G' z = G (P z) := fun z hz => by
    by_cases h : k₂ < c z.2.1
    · simp only [G', if_pos h]
      have hW0 : W z = 0 := by simp [W, hβ0 _ hz]
      show φ.symm ((1 - W z) • φ (G (P z)) + W z • φ (e' (P z).2)) = _
      rw [hW0, sub_zero, one_smul, zero_smul, add_zero, φ.left_inv (hin z h).1]
    · simp only [G', if_neg h]
  have hsmooth : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ G' := by
    intro z
    by_cases h : k₂ < c z.2.1
    · have hS : IsOpen {z : ℝ × ℝ × ℝ | k₂ < c z.2.1} :=
        isOpen_lt continuous_const (by fun_prop)
      have hA : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) ∞ (fun z => comb (P z) (W z))
          {z | k₂ < c z.2.1} := by
        have h₁ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) ∞ (fun z => φ (G (P z)))
            {z | k₂ < c z.2.1} :=
          (contMDiffOn_extChartAt (n := ∞)).comp (hG.smooth.comp hP.contMDiff).contMDiffOn
            fun z hz => by simpa [φ, extChartAt_source] using (hin z hz).1
        have h₂ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) ∞ (fun z => φ (e' (P z).2))
            {z | k₂ < c z.2.1} :=
          (contMDiffOn_extChartAt (n := ∞)).comp (he'.smooth.comp hP.contMDiff).contMDiffOn
            fun z hz => by simpa [φ, extChartAt_source] using (hin z hz).2.1
        exact ((contDiff_const.sub hW).contMDiff.contMDiffOn.smul h₁).add
          (hW.contMDiff.contMDiffOn.smul h₂)
      refine (((contMDiffOn_extChartAt_symm (n := ∞) x).comp hA fun z hz => (hin z hz).2.2
        ).contMDiffAt (hS.mem_nhds h)).congr_of_eventuallyEq ?_
      filter_upwards [hS.mem_nhds h] with y hy
      simp only [G', if_pos hy]
      rfl
    · refine ((hG.smooth.comp hP.contMDiff) z).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt (by fun_prop : Continuous fun z : ℝ × ℝ × ℝ => c z.2.1)
        continuous_const).mem_nhds (show c z.2.1 < k₁ by linarith [not_lt.1 h])] with y hy
      exact hGout y (le_of_lt hy)
  have hmiddle : ∀ u t, G' (u, t, 0) = (b t).proj := fun u t => by
    have hp : G (τ u, t, 0) = (b t).proj := hG.middle _ t
    have hp' : e' (t, 0) = (b t).proj := he'.middle 0 t
    by_cases h : k₂ < c t
    · have hs := (hin (u, t, 0) h).1
      simp only [G', if_pos h, comb, P, hρ0, hp, hp'] at hs ⊢
      rw [← add_smul, sub_add_cancel, one_smul, φ.left_inv hs]
    · simp only [G', if_neg h, P, hρ0, hp]
  have hG' : IsStripFamily I b G' := by
    refine ⟨hsmooth, fun u s t => ?_, hmiddle, fun u t => ?_⟩
    · show G' (u, t + 1, s) = G' (u, t, s)
      have ha : G (τ u, t + 1, ρ s) = G (τ u, t, ρ s) := hG.periodic _ _ t
      have hb : e' (t + 1, ρ s) = e' (t, ρ s) := he'.periodic 0 _ t
      simp only [G', P, W, β, comb, hcper t, ha, hb]
    · have hev : (fun s => G' (u, t, s)) =ᶠ[𝓝 0] fun s =>
          if k₂ < c t then φ.symm (comb (τ u, t, s) (W (u, t, s))) else G (τ u, t, s) := by
        filter_upwards [hρid] with s hs
        simp only [G', P, hs]
      have hγ : (curveVelocity I (fun s => G (τ u, t, s)) 0 : E) = (b t).2 := hG.across _ t
      by_cases h : k₂ < c t
      · simp only [if_pos h] at hev
        have hs := hin (u, t, 0) h
        simp only [P, hρ0] at hs
        set γ := fun s => G (τ u, t, s) with hγdef
        set γ₂ := fun s => e' (t, s) with hγ₂def
        set γ' := fun s => G' (u, t, s) with hγ'def
        set w := W (u, t, 0)
        have hWs : ∀ s, W (u, t, s) = w := fun s => rfl
        have h1' := hasDerivAt_extChartAt_comp (x := x)
          ((hG.smooth_across (τ u) t).mdifferentiableAt (by simp) (x := 0))
          (show γ 0 ∈ φ.source from hs.1)
        have h2' := hasDerivAt_extChartAt_comp (x := x)
          ((he'.smooth_across 0 t).mdifferentiableAt (by simp) (x := 0))
          (show γ₂ 0 ∈ φ.source from hs.2.1)
        have hd : MDifferentiableAt 𝓘(ℝ) I γ' 0 :=
          (hsmooth.comp (f := fun s : ℝ => (u, t, s))
            (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contMDiff
            ).mdifferentiableAt (by simp)
        have hp' : e' (t, 0) = (b t).proj := he'.middle 0 t
        have hp : γ 0 = (b t).proj := hG.middle (τ u) t
        have hγ'0 : γ' 0 = (b t).proj := hmiddle u t
        have hsrc' : γ' 0 ∈ φ.source := by rw [hγ'0, ← hp]; exact hs.1
        have h3' := hasDerivAt_extChartAt_comp (x := x) hd hsrc'
        let v₁ : E := mfderiv I 𝓘(ℝ, E) φ (γ 0) (curveVelocity I γ 0)
        let v₂ : E := mfderiv I 𝓘(ℝ, E) φ (γ₂ 0) (curveVelocity I γ₂ 0)
        have h4' : HasDerivAt (φ ∘ γ') ((1 - w) • v₁ + w • v₂) 0 := by
          refine HasDerivAt.congr_of_eventuallyEq ((h1'.const_smul (1 - w)).add
            (h2'.const_smul w)) ?_
          filter_upwards [hev, hρid] with s hs' hρs
          have ht' := (hin (u, t, s) h).2.2
          simp only [P, hρs] at ht'
          show φ (γ' s) = _
          rw [show γ' s = _ from hs', φ.right_inv ht']
          rfl
        let D : E →L[ℝ] E := mfderiv I 𝓘(ℝ, E) φ (b t).proj
        have hD : Injective D := by
          obtain ⟨ψ, hψ⟩ := isInvertible_mfderiv_extChartAt (I := I)
            (show (b t).proj ∈ φ.source by rw [← hp]; exact hs.1)
          show Injective (mfderiv I 𝓘(ℝ, E) φ (b t).proj)
          rw [← hψ]
          exact ψ.injective
        have hv : ∀ (γ : ℝ → M), γ 0 = (b t).proj →
            (mfderiv I 𝓘(ℝ, E) φ (γ 0) (curveVelocity I γ 0) : E) =
              D (curveVelocity I γ 0 : E) :=
          fun γ hγ0 => by rw [hγ0]; rfl
        refine hD ?_
        have := h3'.unique h4'
        rw [hv γ' hγ'0, show v₁ = _ from hv γ hp, show v₂ = _ from hv γ₂ hp', show (curveVelocity I γ 0 : E) = (b t).2 from hγ,
          show (curveVelocity I γ₂ 0 : E) = (b t).2 from he'.across 0 t, ← add_smul,
          sub_add_cancel, one_smul] at this
        exact this
      · simp only [if_neg h] at hev
        have : curveVelocity I (fun s => G' (u, t, s)) 0 =
            (curveVelocity I (fun s => G (τ u, t, s)) 0 : E) := by
          simp only [curveVelocity]
          rw [hev.mfderiv_eq]
          rfl
        exact this.trans hγ
  refine ⟨G', hG', ?_, ?_⟩
  · filter_upwards [h0, hρid] with s hs hs' t
    have hP0 : G (P (0, t, s)) = e (t, s) := by
      simp only [P, τ, Real.smoothTransition.zero, hs']; exact hs t
    by_cases h : k₂ < c t
    · have hsrc' := (hin (0, t, s) h).1
      simp only [G', if_pos h, comb, W, τ, Real.smoothTransition.zero, zero_mul, sub_zero, one_smul,
        zero_smul, add_zero]
      rw [φ.left_inv hsrc', hP0]
    · simp only [G', if_neg h, hP0]
  · filter_upwards [h1, hρid] with s hs hs' t ht
    have hP1 : P (1, t, s) = (1, t, s) := by simp [P, τ, hs']
    rcases ht with ht | ht
    · by_cases h : k₂ < c t
      · have hsrc' := (hin (1, t, s) h).1
        simp only [G', if_pos h, comb, hP1, hs t ht] at hsrc' ⊢
        rw [← add_smul, sub_add_cancel, one_smul, φ.left_inv hsrc']
      · simp only [G', if_neg h, hP1, hs t ht]
    · have hc : k₀ ≤ c t := le_of_lt ht
      have h : k₂ < c t := by linarith
      have hsrc' := (hin (1, t, s) h).2.1
      simp only [G', if_pos h, comb, W, τ, Real.smoothTransition.one, one_mul, hβ1 t hc, sub_self,
        zero_smul, one_smul, zero_add, hP1] at hsrc' ⊢
      rw [φ.left_inv hsrc']

/-- Two bands along one framed curve are, near the middle, the ends of a family of bands. -/
theorem IsStripFamily.exists_family {e e' : ℝ × ℝ → M} (he : IsStripFamily I b fun z => e z.2)
    (he' : IsStripFamily I b fun z => e' z.2) :
    ∃ G : ℝ × ℝ × ℝ → M, IsStripFamily I b G ∧ ∃ η > 0, ∀ t s, |s| < η →
      G (0, t, s) = e (t, s) ∧ G (1, t, s) = e' (t, s) := by
  classical
  have hπ := Real.pi_pos
  have hbc : Continuous fun t => (b t).proj := by
    rw [show (fun t => (b t).proj) = fun t => e (t, 0) from funext fun t => (he.middle 0 t).symm]
    exact (he.smooth_slice 0).continuous.comp (by fun_prop)
  have hr : ∀ m : ℝ, ∃ r, 0 < r ∧ r < 1 / 2 ∧
      ∀ t ∈ Icc (m - r) (m + r), (b t).proj ∈ (extChartAt I (b m).proj).source := fun m => by
    obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.1
      (hbc.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) (b m).proj))
    refine ⟨min d (1 / 2) / 2, by positivity, by linarith [min_le_right d (1 / 2)], fun t ht => ?_⟩
    have hpos : 0 < min d (1 / 2) := lt_min hd (by norm_num)
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, min_le_left d (1 / 2)]
  choose r hr0 hr1 hsrc using hr
  let U : ℝ → Set ℝ := fun m =>
    {t | Real.cos (2 * π * (r m / 3)) < Real.cos (2 * π * (t - m))}
  have hU : ∀ m ∈ Icc (0 : ℝ) 1, U m ∈ 𝓝 m := fun m _ => by
    refine (isOpen_lt continuous_const (by fun_prop)).mem_nhds ?_
    show Real.cos (2 * π * (r m / 3)) < Real.cos (2 * π * (m - m))
    rw [sub_self, mul_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by nlinarith [hr1 m])
      (by nlinarith [hr0 m])
  obtain ⟨S, -, hS⟩ := isCompact_Icc.elim_nhds_subcover U hU
  have step : ∀ S : Finset ℝ, ∃ G : ℝ × ℝ × ℝ → M, IsStripFamily I b G ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), ∀ t, G (0, t, s) = e (t, s)) ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ ⋃ m ∈ S, U m, G (1, t, s) = e' (t, s) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨_, he, .of_forall fun s t => rfl, by simp⟩
    | insert m S hm ih =>
      obtain ⟨G, hG, h0, h1⟩ := ih
      obtain ⟨G', hG', h0', h1'⟩ := he'.exists_step (hr0 m) (hr1 m) (hsrc m) hG h0 h1
      refine ⟨G', hG', h0', ?_⟩
      filter_upwards [h1'] with s hs t ht
      rw [Finset.set_biUnion_insert] at ht
      exact hs t ht.symm
  obtain ⟨G, hG, h0, h1⟩ := step S
  obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1 (h0.and h1)
  refine ⟨G, hG, η, hη, fun t s hs => ?_⟩
  have hd : dist s 0 < η := by rwa [dist_zero_right]
  refine ⟨(hη' hd).1 t, ?_⟩
  obtain ⟨m, hm, ht⟩ := mem_iUnion₂.1 (hS ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩)
  have := (hη' hd).2 (Int.fract t) (mem_iUnion₂.2 ⟨m, hm, ht⟩)
  have e₁ : G (1, Int.fract t, s) = G (1, t, s) := by
    have h := (hG.periodic 1 s).sub_int_mul_eq ⌊t⌋ (x := t)
    rwa [mul_one] at h
  have e₂ : e' (Int.fract t, s) = e' (t, s) := by
    have h := (he'.periodic 0 s).sub_int_mul_eq ⌊t⌋ (x := t)
    rwa [mul_one] at h
  rwa [e₁, e₂] at this

end Canon

end
