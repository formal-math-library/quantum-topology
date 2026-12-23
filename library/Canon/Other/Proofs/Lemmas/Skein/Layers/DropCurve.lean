import Canon.Other.Proofs.Lemmas.Skein.BandModel.PlaneChart
import Canon.Other.Proofs.Lemmas.Skein.Layers.DropKnot
import Canon.Other.Proofs.Lemmas.Skein.Layers.ParameterGerm
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Straightening a simple closed curve at one point

A simple closed curve through the middle of a plane chart is isotopic to one that runs along a
given straight segment there, so it is a drop path.
-/

noncomputable section

open Set Function Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.Skein

open BandModel (Plane IsPlaneChart)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {o : ManifoldOrientation I F} {φ : OpenPartialHomeomorph Plane F}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] in
/-- A closed set missing the middle of a chart misses a closed ball around it. -/
lemma exists_closedBall_notMem (hsrc : φ.source = univ) {K : Set F} (hK : IsClosed K)
    (h0 : φ 0 ∉ K) : ∃ ρ > 0, ∀ p ∈ closedBall (0 : Plane) ρ, φ p ∉ K := by
  have hc : Continuous φ := continuousOn_univ.1 (hsrc ▸ φ.continuousOn)
  obtain ⟨ρ, hρ, h⟩ := nhds_basis_closedBall.mem_iff.1
    ((hK.isOpen_compl.preimage hc).mem_nhds h0)
  exact ⟨ρ, hρ, fun p hp => h hp⟩

omit [T2Space F] in
/-- The velocity of a curve read in a plane chart is non-zero only if that of the curve is. -/
lemma curveVelocity_ne_zero_of_symm (hφ : IsPlaneChart o φ) {γ : ℝ → F} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) I γ t) (ht : γ t ∈ φ.target)
    (h : deriv (φ.symm ∘ γ) t ≠ 0) : curveVelocity I γ t ≠ 0 := by
  intro h0
  refine h ?_
  rw [← curveVelocity_eq_deriv]
  show mfderiv 𝓘(ℝ) (𝓡 2) (φ.symm ∘ γ) t (1 : ℝ) = _
  rw [mfderiv_comp t ((hφ.smooth_symm.contMDiffAt
    (φ.open_target.mem_nhds ht)).mdifferentiableAt (by simp)) hγ]
  show mfderiv I (𝓡 2) φ.symm (γ t) (curveVelocity I γ t) = _
  rw [h0]
  exact map_zero _

/-- A simple closed curve through the middle of a chart with velocity of value one under a linear
form that is one on `e` is isotopic to a drop path along `e`. -/
theorem exists_isIsotopic_isDropPath_of_eq_one (hφ : IsPlaneChart o φ) (hsrc : φ.source = univ)
    {e : Plane} (he : ‖e‖ = 1) (l : Plane →L[ℝ] ℝ) (hle : l e = 1) (γ : SimpleClosedCurve I F)
    (hγ : γ 0 = φ 0) (hv : l (deriv (φ.symm ∘ γ) 0) = 1) :
    ∃ δ : SimpleClosedCurve I F, γ.IsIsotopic δ ∧ ∃ s, IsDropPath I φ e s δ := by
  have hφc : Continuous φ := continuousOn_univ.1 (hsrc ▸ φ.continuousOn)
  have hφinj : Injective φ := fun a b h => φ.injOn (hsrc ▸ mem_univ a) (hsrc ▸ mem_univ b) h
  have hφs : ContMDiff (𝓡 2) I ∞ φ := contMDiffOn_univ.1 (hsrc ▸ hφ.smooth)
  have hφtar : ∀ p, φ p ∈ φ.target := fun p => φ.map_source (hsrc ▸ mem_univ p)
  have hφl : ∀ p, φ.symm (φ p) = p := fun p => φ.left_inv (hsrc ▸ mem_univ p)
  have hγc : Continuous γ := γ.contMDiff_toFun.continuous
  set T : Set ℝ := γ ⁻¹' φ.target
  have hT : IsOpen T := φ.open_target.preimage hγc
  set w : ℝ → Plane := φ.symm ∘ γ with hwdef
  have hw : ContDiffOn ℝ ∞ w T := contMDiffOn_iff_contDiffOn.1
    (hφ.smooth_symm.comp γ.contMDiff_toFun.contMDiffOn fun t ht => ht)
  have hφw : ∀ t ∈ T, φ (w t) = γ t := fun t ht => φ.right_inv ht
  have h0T : (0 : ℝ) ∈ T := by show γ 0 ∈ φ.target; rw [hγ]; exact hφtar 0
  have hw0 : w 0 = 0 := by simp [hwdef, hγ, hφl]
  -- the bound of the slope of the bump
  let B : ContDiffBump (0 : ℝ) := ⟨1, 3 / 2, one_pos, by norm_num⟩
  have hB : ContDiff ℝ ∞ (⇑B) := B.contDiff
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (hB.continuous_deriv (by simp)).continuousOn
  set ε := 1 / (4 * (|C| + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hε4 : ε ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [abs_nonneg C])
  -- where the form increases along the curve at speed nearly one
  have hwd : ∀ t ∈ T, HasDerivAt (fun u => l (w u)) (l (deriv w t)) t := fun t ht =>
    l.hasFDerivAt.comp_hasDerivAt t
      (((hw.differentiableOn (by simp)).differentiableAt (hT.mem_nhds ht)).hasDerivAt)
  have hev : ∀ᶠ t in 𝓝 0, t ∈ T ∧ |l (deriv w t) - 1| < ε := by
    refine (hT.eventually_mem h0T).and ?_
    have hcont : ContinuousAt (fun t => |l (deriv w t) - 1|) 0 :=
      ((l.continuous.continuousAt.comp ((hw.continuousOn_deriv_of_isOpen hT
        (by simp)).continuousAt (hT.mem_nhds h0T))).sub continuousAt_const).abs
    exact hcont.eventually (Iio_mem_nhds (by simpa [hv] using hε0))
  obtain ⟨η₀, hη₀, hη₀'⟩ := nhds_basis_closedBall.mem_iff.1 hev
  set η := min η₀ (1 / 4)
  have hη : 0 < η := lt_min hη₀ (by norm_num)
  have hη4 : η ≤ 1 / 4 := min_le_right _ _
  have hnear : ∀ t, |t| ≤ η → t ∈ T ∧ |l (deriv w t) - 1| < ε := fun t ht =>
    hη₀' (by simpa using ht.trans (min_le_left _ _))
  have hmono : StrictMonoOn (fun t => l (w t)) (Icc (-η) η) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (hwd t (hnear t (abs_le.2 ht)).1).continuousAt.continuousWithinAt)
      fun t ht => by
        rw [interior_Icc] at ht
        have h := hnear t (abs_le.2 ⟨ht.1.le, ht.2.le⟩)
        rw [(hwd t h.1).deriv]
        linarith [(abs_lt.1 h.2).1]
  have hlin : ∀ t, |t| ≤ η → |l (w t) - t| ≤ ε * |t| := by
    intro t ht
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := ε) (s := uIcc 0 t)
      (f := fun u => l (w u) - u) (f' := fun u => l (deriv w u) - 1)
      (fun u hu => ?_) (fun u hu => ?_) (convex_uIcc 0 t) left_mem_uIcc right_mem_uIcc
    · simpa [hw0] using h
    all_goals
      have hu' : |u| ≤ η := by
        rw [mem_uIcc] at hu
        rcases hu with hu | hu <;>
          exact abs_le.2 ⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩
    · exact ((hwd u (hnear u hu').1).sub (hasDerivAt_id u)).hasDerivWithinAt
    · exact (hnear u hu').2.le
  -- the rest of the curve keeps away from a ball
  obtain ⟨ρ, hρ, hρK⟩ := exists_closedBall_notMem hsrc
    ((isCompact_Icc.image hγc).isClosed : IsClosed (γ '' Icc η (1 - η)))
    (by rintro ⟨t, ht, ht'⟩
        obtain ⟨n, hn⟩ := γ.injective_mod t 0 (ht'.trans hγ.symm)
        have h1 : (-1 : ℝ) < n := by linarith [ht.2]
        have h2 : (n : ℝ) < 0 := by linarith [ht.1]
        norm_cast at h1 h2
        omega)
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), w t ∈ closedBall 0 ρ ∧ t • e ∈ closedBall 0 ρ := by
    refine .and ?_ ?_
    · exact (hw.continuousOn.continuousAt (hT.mem_nhds h0T)).eventually
        (hw0.symm ▸ closedBall_mem_nhds 0 hρ)
    · exact (Continuous.continuousAt (by fun_prop : Continuous fun t : ℝ => t • e)).eventually
        (show closedBall (0 : Plane) ρ ∈ 𝓝 ((0 : ℝ) • e) by
          rw [zero_smul]; exact closedBall_mem_nhds 0 hρ)
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ := nhds_basis_closedBall.mem_iff.1 hsmall
  set δ := min (η / 2) (δ₀ / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδη : 2 * δ ≤ η := by linarith [min_le_left (η / 2) (δ₀ / 2)]
  have hδρ : ∀ t, |t| ≤ 2 * δ → w t ∈ closedBall 0 ρ ∧ t • e ∈ closedBall 0 ρ := fun t ht =>
    hδ₀' (by simpa using ht.trans (by linarith [min_le_right (η / 2) (δ₀ / 2)]))
  -- the straightened coordinates
  let χ : ℝ → ℝ := fun t => B (t / δ)
  have hχ : ContDiff ℝ ∞ χ := hB.comp (contDiff_id.div_const δ)
  have hχout : ∀ t, 3 / 2 * δ ≤ |t| → χ t = 0 := fun t ht => B.zero_of_le_dist (by
    rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hδ, le_div_iff₀ hδ]
    exact ht)
  have hχin : ∀ t, |t| ≤ δ → χ t = 1 := fun t ht => B.one_of_mem_closedBall (by
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hδ,
      div_le_one hδ]
    exact ht)
  let σ := Real.smoothTransition
  have hσ0 : ∀ r, 0 ≤ σ r := Real.smoothTransition.nonneg
  have hσ1 : ∀ r, σ r ≤ 1 := Real.smoothTransition.le_one
  let c : ℝ → ℝ → Plane := fun r t => (1 - σ r * χ t) • w t + (σ r * χ t) • t • e
  have hc : ∀ r t, |t| ≤ 2 * δ → c r t ∈ closedBall 0 ρ := fun r t ht =>
    (convex_closedBall 0 ρ).segment_subset (hδρ t ht).1 (hδρ t ht).2
      ⟨1 - σ r * χ t, σ r * χ t, sub_nonneg.2 (mul_le_one₀ (hσ1 r) B.nonneg B.le_one),
        mul_nonneg (hσ0 r) B.nonneg, by ring, rfl⟩
  have hcout : ∀ r t, 3 / 2 * δ ≤ |t| → c r t = w t := fun r t ht => by simp [c, hχout t ht]
  have hlc : ∀ r t, |t| ≤ 2 * δ →
      ∃ d, 0 < d ∧ HasDerivAt (fun u => l (c r u)) d t := by
    intro r t ht
    have htη : |t| ≤ η := ht.trans hδη
    obtain ⟨htT, hta⟩ := hnear t htη
    have hχd : HasDerivAt χ (deriv B (t / δ) * (1 / δ)) t := by
      have h1 : HasDerivAt (fun u => u / δ) (1 / δ) t := by
        simpa using (hasDerivAt_id t).div_const δ
      exact ((hB.differentiable (by simp) _).hasDerivAt).comp t h1
    have hf : HasDerivAt (fun u => l (c r u)) (l (deriv w t) - σ r * χ t * (l (deriv w t) - 1) -
        σ r * (deriv B (t / δ) * (1 / δ)) * (l (w t) - t)) t := by
      have h : HasDerivAt (fun u => l (w u) - σ r * χ u * (l (w u) - u))
          (l (deriv w t) - σ r * χ t * (l (deriv w t) - 1) -
            σ r * (deriv B (t / δ) * (1 / δ)) * (l (w t) - t)) t :=
        (((hwd t htT).fun_sub (HasDerivAt.fun_mul (hχd.const_mul (σ r))
          ((hwd t htT).fun_sub (hasDerivAt_id t)))).congr_deriv (by simp only [id]; ring))
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
      simp [c, hle]
      ring
    refine ⟨_, ?_, hf⟩
    have hb : |deriv B (t / δ)| ≤ |C| + 1 := by
      have := hC (t / δ) (by
        rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hδ, div_le_iff₀ hδ]; exact ht)
      rw [Real.norm_eq_abs] at this
      linarith [le_abs_self C]
    have h3 : |σ r * (deriv B (t / δ) * (1 / δ)) * (l (w t) - t)| ≤ 1 / 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hσ0 r), abs_of_pos (by positivity : 0 < 1 / δ)]
      calc σ r * (|deriv B (t / δ)| * (1 / δ)) * |l (w t) - t|
          ≤ 1 * ((|C| + 1) * (1 / δ)) * (ε * (2 * δ)) := by
            gcongr
            · exact hσ1 r
            · exact (hlin t htη).trans (mul_le_mul_of_nonneg_left ht hε0.le)
        _ = 1 / 2 := by
          rw [hε]
          field_simp
          ring
    have h4 : |(1 - σ r * χ t) * (l (deriv w t) - 1)| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (mul_le_one₀ (hσ1 r) B.nonneg B.le_one))]
      exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _
        (mul_nonneg (hσ0 r) B.nonneg))).trans (hta.le.trans hε4)
    linarith [(abs_le.1 h3).2, (abs_le.1 h4).1]
  have hcmono : ∀ r, StrictMonoOn (fun u => l (c r u)) (Icc (-(2 * δ)) (2 * δ)) := fun r =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => by
        obtain ⟨d, -, hd⟩ := hlc r t (abs_le.2 ht)
        exact hd.continuousAt.continuousWithinAt)
      fun t ht => by
        rw [interior_Icc] at ht
        obtain ⟨d, hd0, hd⟩ := hlc r t (abs_le.2 ⟨ht.1.le, ht.2.le⟩)
        rwa [hd.deriv]
  -- the family
  let g : ℝ → ℝ → F := fun r t =>
    if |t - round t| < 2 * δ then φ (c r (t - round t)) else γ t
  have hround : ∀ {t : ℝ} {k : ℤ}, |t - k| < 1 / 2 → round t = k := fun {t k} h => by
    rw [round_eq, Int.floor_eq_iff]
    exact ⟨by linarith [(abs_lt.1 h).1], by linarith [(abs_lt.1 h).2]⟩
  have hperk : ∀ (t : ℝ) (k : ℤ), γ (t - k) = γ t := fun t k => by
    simpa using γ.periodic.sub_int_mul_eq (x := t) k
  have hfar : ∀ r t : ℝ, 3 / 2 * δ ≤ |t - round t| → g r t = γ t := fun r t ht => by
    simp only [g]
    split_ifs with h
    · rw [hcout r _ ht, hφw _ (hnear _ (h.le.trans hδη)).1, hperk]
    · rfl
  have hgsm : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) I ∞ fun p : ℝ × ℝ => g p.1 p.2 := by
    rintro ⟨r₀, t₀⟩
    by_cases h : |t₀ - round t₀| < 2 * δ
    · set k := round t₀
      have hc' : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => c p.1 (p.2 - k)) (r₀, t₀) := by
        have hsnd : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => p.2 - k) (r₀, t₀) :=
          contDiffAt_snd.sub contDiffAt_const
        have hw' : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => w (p.2 - k)) (r₀, t₀) :=
          ContDiffAt.comp (g := w) (f := fun p : ℝ × ℝ => p.2 - k) (r₀, t₀)
            (hw.contDiffAt (hT.mem_nhds (hnear _ (h.le.trans hδη)).1)) hsnd
        have hm : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => σ p.1 * χ (p.2 - k)) (r₀, t₀) :=
          (Real.smoothTransition.contDiff.contDiffAt.comp (r₀, t₀) contDiffAt_fst).mul
            (hχ.contDiffAt.comp (r₀, t₀) hsnd)
        exact ((contDiffAt_const.sub hm).smul hw').add
          (hm.smul (hsnd.smul contDiffAt_const))
      refine ((hφs _).comp _ ?_).congr_of_eventuallyEq (f := φ ∘ fun p : ℝ × ℝ => c p.1 (p.2 - k))
          ?_
      · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact hc'.contMDiffAt
      · have hk : ∀ᶠ p in 𝓝 (r₀, t₀), |p.2 - (k : ℝ)| < 2 * δ :=
          (Continuous.continuousAt (by fun_prop : Continuous fun p : ℝ × ℝ => |p.2 - (k : ℝ)|)
            ).eventually (Iio_mem_nhds h)
        filter_upwards [hk] with p hp
        have : round p.2 = k := hround (hp.trans_le (by linarith))
        simp only [g, comp_apply, this, if_pos hp]
    · push Not at h
      refine ((γ.contMDiff_toFun _).comp _ contMDiffAt_snd).congr_of_eventuallyEq
        (f := γ.toFun ∘ Prod.snd) ?_
      filter_upwards [(continuous_snd.continuousAt (x := (r₀, t₀))).eventually
        (ball_mem_nhds t₀ (half_pos hδ))] with p hp
      refine hfar p.1 p.2 ?_
      have h1 := round_le t₀ (round p.2)
      rw [Real.dist_eq] at hp
      have h2 : |t₀ - round p.2| ≤ |t₀ - p.2| + |p.2 - round p.2| := abs_sub_le _ _ _
      rw [abs_sub_comm t₀ p.2] at h2
      linarith
  have hper : ∀ r, Periodic (g r) 1 := fun r t => by
    simp only [g, round_add_one, Int.cast_add, Int.cast_one, add_sub_add_right_eq_sub]
    split_ifs
    · rfl
    · exact γ.periodic t
  have hgval : ∀ r t : ℝ, |t - round t| ≤ 2 * δ → g r t = φ (c r (t - round t)) := fun r t ht => by
    rcases ht.lt_or_eq with h | h
    · simp only [g, if_pos h]
    · rw [hfar r t (by rw [h]; linarith), hcout r _ (by rw [h]; linarith),
        hφw _ (hnear _ (ht.trans hδη)).1, hperk]
  have hsep : ∀ r t t' : ℝ, |t - round t| ≤ 2 * δ → 2 * δ < |t' - round t'| → g r t ≠ g r t' := by
    intro r t t' ht ht' heq
    rw [hgval r t ht, hfar r t' (by linarith)] at heq
    set x := t - round t
    set x' := t' - round t'
    have hx'η : |x'| ≤ η := by
      by_contra hlt
      push Not at hlt
      obtain ⟨v, hv, hvK⟩ : ∃ v ∈ Icc η (1 - η), γ v = γ t' := by
        have hab := abs_sub_round t'
        rcases le_total 0 x' with hx | hx
        · rw [abs_of_nonneg hx] at hlt hab
          exact ⟨x', ⟨hlt.le, by linarith⟩, hperk t' _⟩
        · rw [abs_of_nonpos hx] at hlt hab
          exact ⟨x' + 1, ⟨by linarith, by linarith⟩, (γ.periodic x').trans (hperk t' _)⟩
      exact hρK _ (hc r x ht) ⟨v, hv, hvK.trans heq.symm⟩
    rw [← hperk t' (round t'), ← hφw x' (hnear x' hx'η).1] at heq
    have hlx : l (c r x) = l (w x') := by rw [hφinj heq]
    rcases lt_abs.1 ht' with hx | hx
    · have h1 := hmono ⟨by linarith, hδη⟩ ⟨by linarith, (abs_le.1 hx'η).2⟩ hx
      have h2 := (hcmono r).monotoneOn (abs_le.1 ht) ⟨by linarith, le_rfl⟩ (abs_le.1 ht).2
      simp only [hcout r (2 * δ) (by rw [abs_of_pos (by linarith)]; linarith)] at h2
      simp only at h1
      linarith
    · have h1 := hmono ⟨(abs_le.1 hx'η).1, by linarith⟩ ⟨by linarith, by linarith⟩
        (show x' < -(2 * δ) by linarith)
      have h2 := (hcmono r).monotoneOn ⟨le_rfl, by linarith⟩ (abs_le.1 ht) (abs_le.1 ht).1
      simp only [hcout r (-(2 * δ)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)] at h2
      simp only at h1
      linarith
  have hinj : ∀ r t t' : ℝ, g r t = g r t' → ∃ n : ℤ, t' = t + n := by
    intro r t t' heq
    rcases le_or_gt |t - round t| (2 * δ) with ht | ht <;>
      rcases le_or_gt |t' - round t'| (2 * δ) with ht' | ht'
    · rw [hgval r t ht, hgval r t' ht'] at heq
      have hlx : l (c r (t - round t)) = l (c r (t' - round t')) := by rw [hφinj heq]
      have := (hcmono r).injOn (abs_le.1 ht) (abs_le.1 ht') hlx
      exact ⟨round t' - round t, by push_cast; linarith⟩
    · exact absurd heq (hsep r t t' ht ht')
    · exact absurd heq.symm (hsep r t' t ht' ht)
    · rw [hfar r t (by linarith), hfar r t' (by linarith)] at heq
      exact γ.injective_mod t t' heq
  have hgr : ∀ r, ContMDiff 𝓘(ℝ) I ∞ (g r) := fun r =>
    hgsm.comp (contMDiff_const.prodMk contMDiff_id)
  have himm : ∀ r t, curveVelocity I (g r) t ≠ 0 := by
    intro r t
    by_cases ht : |t - round t| < 2 * δ
    · set k := round t
      have hev' : g r =ᶠ[𝓝 t] fun u => φ (c r (u - k)) := by
        filter_upwards [(Continuous.continuousAt (by fun_prop : Continuous fun u : ℝ =>
          |u - (k : ℝ)|)).eventually (Iio_mem_nhds ht)] with u hu
        have : round u = k := hround (hu.trans_le (by linarith))
        simp only [g, this, if_pos hu]
      refine curveVelocity_ne_zero_of_symm hφ ((hgr r).mdifferentiableAt (by simp))
        (hev'.eq_of_nhds ▸ hφtar _) fun h0 => ?_
      obtain ⟨d, hd0, hd⟩ := hlc r (t - k) ht.le
      have hd' : HasDerivAt (fun u => l ((φ.symm ∘ g r) u)) d t :=
        (hd.comp_sub_const t k).congr_of_eventuallyEq (hev'.mono fun u hu => by
          simp only [comp_apply, hu, hφl])
      have hdd : DifferentiableAt ℝ (φ.symm ∘ g r) t :=
        mdifferentiableAt_iff_differentiableAt.1
          (((hφ.smooth_symm.contMDiffAt (φ.open_target.mem_nhds
            (hev'.eq_of_nhds ▸ hφtar _))).comp t (hgr r t)).mdifferentiableAt (by simp))
      have := hd'.unique (l.hasFDerivAt.comp_hasDerivAt t hdd.hasDerivAt)
      rw [h0, map_zero] at this
      exact hd0.ne' this
    · push Not at ht
      have hev' : g r =ᶠ[𝓝 t] γ.toFun := by
        filter_upwards [ball_mem_nhds t (half_pos hδ)] with u hu
        refine hfar r u ?_
        rw [mem_ball, Real.dist_eq, abs_sub_comm] at hu
        linarith [round_le t (round u), abs_sub_le t u (round u : ℝ)]
      show mfderiv 𝓘(ℝ) I (g r) t (1 : ℝ) ≠ 0
      rw [hev'.mfderiv_eq]
      exact γ.immersion t
  let Φ : ℝ → SimpleClosedCurve I F := fun r =>
    ⟨g r, hgr r, hper r, hinj r, himm r⟩
  have hΦ0 : (Φ 0).toFun = γ.toFun := funext fun t => by
    show g 0 t = γ t
    simp only [g]
    split_ifs with h
    · simp only [c, σ, Real.smoothTransition.zero, zero_mul, sub_zero, one_smul, zero_smul,
        add_zero]
      rw [hφw _ (hnear _ (h.le.trans hδη)).1, hperk]
    · rfl
  refine ⟨Φ 1, ⟨Φ, hgsm, hΦ0, rfl⟩, ?_⟩
  have hstraight : ∀ t, |t| ≤ δ → g 1 t = φ (t • e) := fun t ht => by
    have hr : round t = 0 := hround (k := 0) (by push_cast; rw [sub_zero]; linarith)
    rw [hgval 1 t (by rw [hr]; push_cast; rw [sub_zero]; linarith)]
    simp [c, σ, hr, hχin t ht, Real.smoothTransition.one]
  obtain ⟨τ, hτ, hτK⟩ := exists_closedBall_notMem hsrc
    ((isCompact_Icc.image (hgr 1).continuous).isClosed : IsClosed (g 1 '' Icc δ (1 - δ)))
    (by rintro ⟨t, ht, ht'⟩
        rw [show φ 0 = g 1 0 by rw [hstraight 0 (by simp [hδ.le]), zero_smul]] at ht'
        obtain ⟨n, hn⟩ := hinj 1 t 0 ht'
        have h1 : (-1 : ℝ) < n := by linarith [ht.2]
        have h2 : (n : ℝ) < 0 := by linarith [ht.1]
        norm_cast at h1 h2
        omega)
  refine ⟨min δ τ, hgr 1, hper 1, lt_min hδ hτ, (min_le_left _ _).trans_lt (by linarith), he,
    fun t ht => hstraight t (ht.trans (min_le_left _ _)), fun t ht => ?_,
    fun t _ => himm 1 t⟩
  have hmem : ∀ x, |x| ≤ δ → min δ τ ≤ |x| → φ (x • e) ∉ φ '' ball 0 (min δ τ) := fun x _ hx => by
    rw [hφinj.mem_set_image, mem_ball, dist_zero_right, norm_smul, he, mul_one,
      Real.norm_eq_abs, not_lt]
    exact hx
  show g 1 t ∉ _
  rcases le_or_gt t δ with htl | htl
  · rw [hstraight t (abs_le.2 ⟨by linarith [ht.1, lt_min hδ hτ], htl⟩)]
    exact hmem t (abs_le.2 ⟨by linarith [ht.1, lt_min hδ hτ], htl⟩) (ht.1.trans (le_abs_self t))
  rcases le_or_gt t (1 - δ) with htr | htr
  · rintro ⟨p, hp, hp'⟩
    exact hτK p ((ball_subset_closedBall.trans (closedBall_subset_closedBall
      (min_le_right _ _))) hp) ⟨t, ⟨htl.le, htr⟩, hp'.symm⟩
  · have hab : |t - 1| ≤ δ := abs_le.2 ⟨by linarith, by linarith [ht.2, lt_min hδ hτ]⟩
    rw [← (hper 1).sub_eq t, hstraight _ hab]
    exact hmem _ hab (le_trans (by linarith [ht.2]) (neg_le_abs _))

/-- A simple closed curve through the middle of a chart is isotopic to a drop path along any unit
vector. -/
theorem exists_isIsotopic_isDropPath (hφ : IsPlaneChart o φ) (hsrc : φ.source = univ)
    {e : Plane} (he : ‖e‖ = 1) (γ : SimpleClosedCurve I F) (hγ : γ 0 = φ 0) :
    ∃ δ : SimpleClosedCurve I F, γ.IsIsotopic δ ∧ ∃ s, IsDropPath I φ e s δ := by
  have hγT : γ 0 ∈ φ.target := by rw [hγ]; exact φ.map_source (hsrc ▸ mem_univ _)
  have hsymm : DifferentiableAt ℝ (φ.symm ∘ γ) 0 :=
    mdifferentiableAt_iff_differentiableAt.1 (((hφ.smooth_symm.contMDiffAt
      (φ.open_target.mem_nhds hγT)).comp 0 (γ.contMDiff_toFun 0)).mdifferentiableAt (by simp))
  set v := deriv (φ.symm ∘ γ) 0 with hvdef
  have hφs : ContMDiff (𝓡 2) I ∞ φ := contMDiffOn_univ.1 (hsrc ▸ hφ.smooth)
  have hv : v ≠ 0 := by
    intro h0
    have hev : γ.toFun =ᶠ[𝓝 0] φ ∘ (φ.symm ∘ γ) :=
      ((γ.contMDiff_toFun.continuous.continuousAt.preimage_mem_nhds
        (φ.open_target.mem_nhds hγT)) |> mem_of_superset) fun t ht => (φ.right_inv ht).symm
    refine γ.immersion 0 ?_
    rw [hev.mfderiv_eq, mfderiv_comp 0 ((hφs _).mdifferentiableAt (by simp))
      hsymm.mdifferentiableAt]
    show mfderiv (𝓡 2) I φ _ (curveVelocity (𝓡 2) (φ.symm ∘ γ) 0) = _
    rw [curveVelocity_eq_deriv, ← hvdef, h0]
    exact map_zero _
  -- a linear form, one on `e`, not zero on the velocity
  obtain ⟨l, hle, hlv⟩ : ∃ l : Plane →L[ℝ] ℝ, l e = 1 ∧ l v ≠ 0 := by
    obtain ⟨l₁, -, hl₁⟩ := exists_dual_vector ℝ e (by rw [he]; simp)
    replace hl₁ : l₁ e = 1 := by simpa [he] using hl₁
    by_cases h1 : l₁ v = 0
    · obtain ⟨l₂, -, hl₂⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.2 hv)
      obtain ⟨a, ha, ha'⟩ : ∃ a : ℝ, a ≠ 0 ∧ 1 + a * l₂ e ≠ 0 := by
        by_cases h2 : 1 + l₂ e = 0
        · exact ⟨2, by norm_num, fun h => by linarith⟩
        · exact ⟨1, one_ne_zero, by rwa [one_mul]⟩
      refine ⟨(1 + a * l₂ e)⁻¹ • (l₁ + a • l₂), by simp [hl₁]; field_simp, ?_⟩
      simp [h1, hl₂, ha, ha', hv]
    · exact ⟨l₁, hl₁, h1⟩
  -- a parameter in which the form has speed one
  have hu' : ∃ u : ℝ → ℝ, SimpleClosedCurve.IsParameterChange u ∧ u 0 = 0 ∧
      HasDerivAt u (l v)⁻¹ 0 := by
    have habs : 0 < |l v|⁻¹ := inv_pos.2 (abs_pos.2 hlv)
    obtain ⟨u, hu, hshift, hpos, hgerm⟩ := exists_isParameterChange_eventuallyEq
      (f := fun t => |l v|⁻¹ * t) (by fun_prop) (mul_zero _) (by simpa using habs)
    have hd : HasDerivAt u |l v|⁻¹ 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_mul |l v|⁻¹).congr_deriv (mul_one _)).congr_of_eventuallyEq
        hgerm
    have hu0 : u 0 = 0 := by simpa using hgerm.eq_of_nhds
    rcases lt_or_gt_of_ne hlv with hneg | hpos'
    · refine ⟨fun t => -u t, ⟨hu.contDiff.neg, fun t => ?_, -1, .inr rfl, fun t => ?_⟩,
        by simp [hu0], by simpa [abs_of_neg hneg] using hd.fun_neg⟩
      · simpa [deriv.neg] using hu.deriv_ne_zero t
      · rw [hshift]; push_cast; ring
    · exact ⟨u, hu, hu0, by rwa [abs_of_pos hpos'] at hd⟩
  obtain ⟨u, hu, hu0, hud⟩ := hu'
  have h₁ : (γ.reparam u hu) 0 = φ 0 := by show γ (u 0) = φ 0; rw [hu0, hγ]
  have h₂ : l (deriv (φ.symm ∘ (γ.reparam u hu).toFun) 0) = 1 := by
    show l (deriv ((φ.symm ∘ γ) ∘ u) 0) = 1
    rw [((hu0.symm ▸ hsymm.hasDerivAt : HasDerivAt (φ.symm ∘ γ) v (u 0)).scomp 0 hud).deriv,
      map_smul, smul_eq_mul, inv_mul_cancel₀ hlv]
  obtain ⟨δ, hδ, hδ'⟩ := exists_isIsotopic_isDropPath_of_eq_one hφ hsrc he l hle _ h₁ h₂
  refine ⟨δ, .trans ⟨fun _ => γ, γ.contMDiff_toFun.comp contMDiff_snd, rfl,
    (SimpleClosedCurve.range_reparam γ hu).symm⟩ hδ, hδ'⟩

end Canon.Skein
