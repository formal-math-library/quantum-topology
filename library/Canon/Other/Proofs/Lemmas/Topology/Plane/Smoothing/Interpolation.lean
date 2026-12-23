import Canon.Other.Proofs.Lemmas.Topology.Plane.Smoothing.DiscBijection
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Interpolation to the identity inside the disc

A self map of the closed disc that fixes an open piece of the circle and is regular up to it is
changed into the identity away from a compact part of this piece, through maps regular in the open
disc: the weight of the map falls off logarithmically in the distance from the circle, so that
the variation of the weight times the displacement is small.

## Main results

* `Canon.exists_interpolation`: the interpolated bijection of the closed disc.
-/

noncomputable section

open Complex Set Filter Metric Function
open scoped Topology ContDiff ComplexConjugate

namespace Canon

/-- The weights of a fall from one to nought below `δ`, slow on a logarithmic scale. -/
lemma exists_logarithmic_weight : ∃ C : ℝ, ∀ δ > 0, ∀ L > 0, ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
    (∀ y, χ y ∈ Icc (0 : ℝ) 1) ∧ (∀ y, δ ≤ y → χ y = 0) ∧
    (∀ y, y ≤ δ * Real.exp (-L) → χ y = 1) ∧ ∀ y > 0, |deriv χ y| ≤ C / (L * y) := by
  have hd : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hd.continuousOn
  have hC' : ∀ x, |deriv Real.smoothTransition x| ≤ C := fun x => by
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · exact hC x hx
    · have h0 : deriv Real.smoothTransition x = 0 := by
        rcases not_and_or.1 hx with h | h
        · exact ((EventuallyEq.deriv_eq (eventually_of_mem (Iio_mem_nhds (not_le.1 h)) fun y hy =>
            Real.smoothTransition.zero_of_nonpos (le_of_lt hy))).trans (deriv_const _ _))
        · exact ((EventuallyEq.deriv_eq (eventually_of_mem (Ioi_mem_nhds (not_le.1 h)) fun y hy =>
            Real.smoothTransition.one_of_one_le (le_of_lt hy))).trans (deriv_const _ _))
      rw [h0, abs_zero]
      exact (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨C, fun δ hδ L hL => ?_⟩
  let χ : ℝ → ℝ := fun y =>
    if y ≤ 0 then 1 else Real.smoothTransition ((Real.log δ - Real.log y) / L)
  have hpos : ∀ y > 0, χ y = Real.smoothTransition ((Real.log δ - Real.log y) / L) :=
    fun y hy => if_neg hy.not_ge
  have hone : ∀ y, y ≤ δ * Real.exp (-L) → χ y = 1 := fun y hy => by
    rcases le_or_gt y 0 with h | h
    · exact if_pos h
    rw [hpos y h]
    refine Real.smoothTransition.one_of_one_le ((le_div_iff₀ hL).2 ?_)
    have := Real.log_le_log h hy
    rw [Real.log_mul hδ.ne' (Real.exp_pos _).ne', Real.log_exp] at this
    linarith
  refine ⟨χ, ?_, fun y => ?_, fun y hy => ?_, hone, fun y hy => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun y => ?_
    rcases lt_or_ge y (δ * Real.exp (-L)) with h | h
    · exact contDiffAt_const.congr_of_eventuallyEq
        (eventually_of_mem (Iio_mem_nhds h) fun z hz => hone z (le_of_lt hz))
    · have hy : 0 < y := lt_of_lt_of_le (by positivity) h
      refine (Real.smoothTransition.contDiffAt.comp y
        (((contDiffAt_const (c := Real.log δ)).sub
          (Real.contDiffAt_log.2 hy.ne')).div_const L)).congr_of_eventuallyEq ?_
      exact eventually_of_mem (Ioi_mem_nhds hy) hpos
  · by_cases h : y ≤ 0
    · simp [χ, h]
    · rw [hpos y (not_le.1 h)]
      exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · rw [hpos y (hδ.trans_le hy)]
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith [Real.log_le_log hδ hy]) hL.le)
  · have h1 : HasDerivAt (fun z => (Real.log δ - Real.log z) / L) (-y⁻¹ / L) y :=
      ((Real.hasDerivAt_log hy.ne').const_sub _).div_const L
    have h2 := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
      _).hasDerivAt.comp y h1
    rw [EventuallyEq.deriv_eq (eventually_of_mem (Ioi_mem_nhds hy) hpos)]
    rw [show deriv (fun z => Real.smoothTransition ((Real.log δ - Real.log z) / L)) y = _ from
      h2.deriv, abs_mul, abs_div, abs_neg, abs_inv, abs_of_pos hy, abs_of_pos hL]
    calc |deriv Real.smoothTransition ((Real.log δ - Real.log y) / L)| * (y⁻¹ / L)
        ≤ C * (y⁻¹ / L) := mul_le_mul_of_nonneg_right (hC' _) (by positivity)
      _ = C / (L * y) := by field_simp

/-- A map which near a point of the circle maps the disc into itself, fixes the circle and is
regular, is joined to the identity by maps with injective differential there. -/
lemma injective_convex_fderiv {f : ℂ → ℂ} {p : ℂ} (hp : ‖p‖ = 1) (hf : IsRegularAt f p)
    (hfix : ∀ᶠ z in 𝓝 p, ‖z‖ = 1 → f z = z) (hin : ∀ᶠ z in 𝓝 p, ‖z‖ ≤ 1 → ‖f z‖ ≤ 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Injective ⇑((1 : (ℂ →L[ℝ] ℂ)) + t • (fderiv ℝ f p - 1)) := by
  have hd : HasFDerivAt f (fderiv ℝ f p) p := hf.differentiableAt.hasFDerivAt
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp
  have hfp : f p = p := hfix.self_of_nhds hp
  have hpp : conj p * p = 1 := by
    rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq, hp]; norm_num
  -- along the circle
  have htan : fderiv ℝ f p (I * p) = I * p := by
    let c : ℝ → ℂ := fun θ => exp ((θ : ℂ) * I) * p
    have hc : HasDerivAt c (I * p) 0 := by
      have h1 : HasDerivAt (fun θ : ℝ => (θ : ℂ) * I) I 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const I
      simpa [c] using h1.cexp.mul_const p
    have hc0 : c 0 = p := by simp [c]
    have h1 : HasDerivAt (f ∘ c) (fderiv ℝ f p (I * p)) 0 :=
      (hc0.symm ▸ hd : HasFDerivAt f (fderiv ℝ f p) (c 0)).comp_hasDerivAt 0 hc
    refine h1.unique (hc.congr_of_eventuallyEq ?_)
    have hct : Tendsto c (𝓝 0) (𝓝 p) := by
      have := hc.continuousAt.tendsto
      rwa [hc0] at this
    filter_upwards [hct.eventually hfix] with θ hθ
    exact hθ (by simp [c, Complex.norm_exp, hp])
  -- across it
  set w : ℝ := (conj p * fderiv ℝ f p p).re
  have hw0 : 0 ≤ w := by
    let c : ℝ → ℂ := fun s => p - (s : ℂ) * p
    have hc : HasDerivAt c (-p) 0 := by
      simpa [c] using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const p).const_sub p
    have hc0 : c 0 = p := by simp [c]
    have h1 : HasDerivAt (f ∘ c) (fderiv ℝ f p (-p)) 0 :=
      (hc0.symm ▸ hd : HasFDerivAt f (fderiv ℝ f p) (c 0)).comp_hasDerivAt 0 hc
    let L : ℂ →L[ℝ] ℝ := reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (conj p))
    have h2 : HasDerivAt (fun s => L (f (c s))) (-w) 0 := by
      exact (L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1).congr_deriv (by simp [L, w])
    have hct : Tendsto c (𝓝 0) (𝓝 p) := by
      have := hc.continuousAt.tendsto
      rwa [hc0] at this
    have hle : ∀ᶠ s in 𝓝[>] (0 : ℝ), slope (fun s => L (f (c s))) 0 s ≤ 0 := by
      filter_upwards [nhdsWithin_le_nhds (hct.eventually hin),
        Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs hs'
      have hn : ‖c s‖ ≤ 1 := by
        rw [show c s = ((1 - s : ℝ) : ℂ) * p by simp [c]; ring, norm_mul, norm_real, hp, mul_one,
          Real.norm_of_nonneg (by linarith [hs'.2])]
        linarith [hs'.1]
      have e0 : L (f (c 0)) = 1 := by simp [L, hc0, hfp, hpp]
      have e1 : L (f (c s)) ≤ 1 := by
        show (conj p * f (c s)).re ≤ 1
        refine (re_le_norm _).trans ?_
        rw [norm_mul, norm_conj, hp, one_mul]
        exact hs hn
      rw [slope_def_field]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hs'.1])
    have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun s hs => ne_of_gt hs
    linarith [le_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 h2).mono_left hmono) hle]
  have hw : 0 < w := by
    refine hw0.lt_of_ne fun h => ?_
    have e : fderiv ℝ f p (((conj p * fderiv ℝ f p p).im) • (I * p)) = fderiv ℝ f p p := by
      rw [map_smul, htan, real_smul]
      have : conj p * fderiv ℝ f p p = ((conj p * fderiv ℝ f p p).im : ℂ) * I :=
        Complex.ext (by simpa [w] using h.symm) (by simp)
      linear_combination (-p) * this + fderiv ℝ f p p * hpp
    have e' := congrArg (fun z => (conj p * z).re) (hf.bijective.1 e)
    rw [show conj p * p = 1 from hpp, real_smul] at e'
    rw [show conj p * ((((conj p * fderiv ℝ f p p).im : ℝ) : ℂ) * (I * p)) =
      (((conj p * fderiv ℝ f p p).im : ℝ) : ℂ) * I by linear_combination (((conj p *
        fderiv ℝ f p p).im : ℝ) : ℂ) * I * hpp] at e'
    simp at e'
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  set a := (conj p * v).im
  set b := (conj p * v).re
  have hv' : v = a • (I * p) + b • p := by
    have : conj p * v = (b : ℂ) + (a : ℂ) * I := (re_add_im _).symm
    rw [real_smul, real_smul]
    linear_combination p * this - v * hpp
  simp only [add_apply, smul_apply, sub_apply, one_apply_eq_self] at hv
  rw [hv', map_add, map_smul, map_smul, htan] at hv
  -- radial part first
  have hb := congrArg (fun z => (conj p * z).re) hv
  simp only [real_smul, mul_add, mul_sub, mul_zero, zero_re, add_re, sub_re,
    mul_left_comm (conj p), re_ofReal_mul] at hb
  simp only [hpp, one_re, I_re, mul_one, mul_zero, zero_add] at hb
  have hb0 : b = 0 := by
    have h1 : b * (1 + t * (w - 1)) = 0 := by linear_combination hb
    refine (mul_eq_zero.1 h1).resolve_right (ne_of_gt ?_)
    rcases ht.1.eq_or_lt with e | e
    · simp [← e]
    · nlinarith [ht.2, mul_pos e hw]
  simp only [hb0, zero_smul, add_zero, sub_self, smul_zero] at hv
  rw [hv', hb0, zero_smul, add_zero, hv]

/-- The bounds used near a point of the circle. -/
lemma exists_local_bounds {k : ℂ → ℂ} {A : Set ℂ} {p : ℂ} (hA : IsOpen A) (hpA : p ∈ A)
    (hp : ‖p‖ = 1) (hkb : MapsTo k (closedBall 0 1) (closedBall 0 1))
    (hfix : ∀ q ∈ A, ‖q‖ = 1 → k q = q)
    (hext : ∃ k', IsRegularAt k' p ∧ k' =ᶠ[𝓝[closedBall 0 1] p] k) :
    ∃ C ε, 0 ≤ C ∧ 0 < ε ∧ ∀ᶠ z in 𝓝 p, ‖z‖ < 1 → ‖k z - z‖ ≤ C * (1 - ‖z‖) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ E : (ℂ →L[ℝ] ℂ), ‖E‖ < ε →
        Injective ⇑((1 : (ℂ →L[ℝ] ℂ)) + t • (fderiv ℝ k z - 1) + E) := by
  obtain ⟨f, hf, hfk⟩ := hext
  have hfk' : ∀ᶠ z in 𝓝 p, z ∈ closedBall (0 : ℂ) 1 → f z = k z :=
    eventually_nhdsWithin_iff.1 hfk
  have hfin : ∀ᶠ z in 𝓝 p, ‖z‖ ≤ 1 → ‖f z‖ ≤ 1 := hfk'.mono fun z hz h => by
    rw [hz (mem_closedBall_zero_iff.2 h)]
    exact mem_closedBall_zero_iff.1 (hkb (mem_closedBall_zero_iff.2 h))
  have hffix : ∀ᶠ z in 𝓝 p, ‖z‖ = 1 → f z = z := by
    filter_upwards [hfk', hA.mem_nhds hpA] with z hz hzA h
    rw [hz (mem_closedBall_zero_iff.2 h.le), hfix z hzA h]
  have hf1 : ContDiffAt ℝ 1 f p := hf.contDiffAt.of_le (by simp)
  have hDc : ContinuousAt (fderiv ℝ f) p := (hf1.fderiv_right (m := 0) le_rfl).continuousAt
  have hev : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ f z ∧ ‖fderiv ℝ f z‖ < ‖fderiv ℝ f p‖ + 1 :=
    ((hf1.eventually (by simp)).mono fun z hz => hz.differentiableAt one_ne_zero).and
      (hDc.norm.eventually_lt continuousAt_const (lt_add_one _))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((hev.and hfk').and hffix)
  have hU : IsOpen {T : (ℂ →L[ℝ] ℂ) | IsUnit T} := Units.isOpen
  have hinj : ∀ T : (ℂ →L[ℝ] ℂ), IsUnit T → Injective T := fun T ⟨u, hu⟩ => hu ▸
    (ContinuousLinearEquiv.unitsEquiv ℝ ℂ u).injective
  have hunit : ∀ T : (ℂ →L[ℝ] ℂ), Injective T → IsUnit T := fun T hT =>
    ⟨(ContinuousLinearEquiv.unitsEquiv ℝ ℂ).symm (LinearEquiv.ofBijective T.toLinearMap
      ⟨hT, T.toLinearMap.injective_iff_surjective.1 hT⟩).toContinuousLinearEquiv, by ext v; rfl⟩
  have htube : ∀ᶠ x : ℂ × (ℂ →L[ℝ] ℂ) in 𝓝 (p, 0), ∀ t ∈ Icc (0 : ℝ) 1,
      IsUnit ((1 : (ℂ →L[ℝ] ℂ)) + t • (fderiv ℝ f x.1 - 1) + x.2) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have hc : ContinuousAt (fun z : (ℂ × (ℂ →L[ℝ] ℂ)) × ℝ =>
        (1 : (ℂ →L[ℝ] ℂ)) + z.2 • (fderiv ℝ f z.1.1 - 1) + z.1.2) ((p, 0), t) :=
      (continuousAt_const.add (continuousAt_snd.smul
        ((hDc.comp_of_eq continuousAt_fst.fst rfl).sub continuousAt_const))).add
        continuousAt_fst.snd
    refine hc.eventually_mem (hU.mem_nhds ?_)
    simpa using hunit _ (injective_convex_fderiv hp hf hffix hfin ht)
  rw [nhds_prod_eq] at htube
  obtain ⟨P₁, hP₁, P₂, hP₂, hP⟩ := Filter.eventually_prod_iff.1 htube
  obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff_ball.1 hP₂
  refine ⟨‖fderiv ℝ f p‖ + 1 + 1, ε, by positivity, hε, ?_⟩
  filter_upwards [hP₁, ball_mem_nhds p (half_pos hr)] with z hzP hz hz1
  have hzr : z ∈ ball p r := ball_subset_ball (half_le_self hr.le) hz
  have hzk : ∀ᶠ y in 𝓝 z, k y = f y := by
    filter_upwards [isOpen_ball.mem_nhds hzr,
      isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz1)] with y hy hy'
    exact ((hball y hy).1.2 (ball_subset_closedBall hy')).symm
  refine ⟨?_, fun t ht E hE => hinj _ ?_⟩
  · rw [mem_ball, dist_eq] at hz
    have hdist : 1 - ‖z‖ ≤ ‖z - p‖ := by
      rw [← hp, norm_sub_rev]; exact norm_sub_norm_le p z
    rcases eq_or_ne z 0 with rfl | hz0
    · have := mem_closedBall_zero_iff.1 (hkb (mem_closedBall_self zero_le_one))
      simp only [sub_zero, norm_zero, mul_one]
      linarith [norm_nonneg (fderiv ℝ f p)]
    set q : ℂ := (‖z‖⁻¹ : ℝ) • z
    have hq : ‖q‖ = 1 := by simp [q, hz0]
    have hqz : ‖q - z‖ = 1 - ‖z‖ := by
      rw [show q - z = ((‖z‖⁻¹ : ℝ) - 1) • z by rw [sub_smul, one_smul], norm_smul,
        Real.norm_of_nonneg]
      · field_simp
      · linarith [(one_le_inv₀ (norm_pos_iff.2 hz0)).2 hz1.le]
    have hqr : q ∈ ball p r := by
      rw [mem_ball, dist_eq]
      linarith [norm_sub_le_norm_sub_add_norm_sub q z p]
    have h1 := (convex_ball p r).norm_image_sub_le_of_norm_fderiv_le
      (f := f) (fun y hy => (hball y hy).1.1.1) (fun y hy => (hball y hy).1.1.2.le) hqr hzr
    rw [(hball q hqr).2 hq, (hball z hzr).1.2 (mem_closedBall_zero_iff.2 hz1.le),
      norm_sub_rev z q, hqz] at h1
    linarith [norm_sub_le_norm_sub_add_norm_sub (k z) q z,
      mul_comm (‖fderiv ℝ f p‖ + 1 + 1) (1 - ‖z‖)]
  · rw [EventuallyEq.fderiv_eq hzk]
    exact hP hzP (hεP E (by simpa using hE)) t ht

/-- **Interpolation.** A self map of the closed disc, regular up to an open piece of the circle
fixed by it, agrees near a compact part of the piece with a bijection of the closed disc that is
regular inside and fixes the whole circle. -/
theorem exists_interpolation {k : ℂ → ℂ} {A P : Set ℂ} (hA : IsOpen A)
    (hk : ContinuousOn k (closedBall 0 1)) (hkc : MapsTo k (closedBall 0 1) (closedBall 0 1))
    (hkb : MapsTo k (ball 0 1) (ball 0 1)) (hfix : ∀ q ∈ A, ‖q‖ = 1 → k q = q)
    (hext : ∀ q ∈ A, ‖q‖ = 1 → ∃ k', IsRegularAt k' q ∧ k' =ᶠ[𝓝[closedBall 0 1] q] k)
    (hsm : ∀ z ∈ A ∩ ball 0 1, ContDiffAt ℝ ∞ k z) (hP : IsCompact P) (hPA : P ⊆ A)
    (hP1 : P ⊆ sphere 0 1) :
    ∃ Ψ : ℂ → ℂ, ContinuousOn Ψ (closedBall 0 1) ∧ BijOn Ψ (closedBall 0 1) (closedBall 0 1) ∧
      MapsTo Ψ (ball 0 1) (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ) 1, IsRegularAt Ψ z) ∧
      (∀ z, ‖z‖ = 1 → Ψ z = z) ∧ ∀ p ∈ P, Ψ =ᶠ[𝓝[closedBall 0 1] p] k := by
  obtain ⟨δ₀, hδ₀, hδA⟩ := hP.exists_cthickening_subset_open hA hPA
  set S := cthickening δ₀ P
  have hS : IsCompact S := hP.cthickening
  obtain ⟨α₀, hα1, hα0, hα01⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (I := modelWithCornersSelf ℝ ℂ) (n := (⊤ : ℕ∞)) hP.isClosed (t := S)
    ((self_subset_thickening hδ₀ P).trans
      (interior_maximal (thickening_subset_cthickening δ₀ P) isOpen_thickening))
  set α : ℂ → ℝ := fun z => α₀ z
  have hαs : ContDiff ℝ ∞ α := contMDiff_iff_contDiff.1 α₀.contMDiff
  obtain ⟨Cα, hCα⟩ := hS.exists_bound_of_continuousOn
    (hαs.continuous_fderiv (by simp)).continuousOn
  have hα' : ∀ z, fderiv ℝ α z ≠ 0 → z ∈ S := fun z hz => by_contra fun h => hz <| by
    rw [EventuallyEq.fderiv_eq (eventually_of_mem (hS.isClosed.isOpen_compl.mem_nhds h) fun y hy =>
      hα0 y hy)]
    simp
  -- uniform bounds near the part of the circle in `S`
  let Q : Set ℂ → Prop := fun s => ∃ C ε, 0 ≤ C ∧ 0 < ε ∧ ∃ W, IsOpen W ∧ s ⊆ W ∧ W ⊆ A ∧
    ∀ z ∈ W, ‖z‖ < 1 → ‖k z - z‖ ≤ C * (1 - ‖z‖) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ E : (ℂ →L[ℝ] ℂ), ‖E‖ < ε →
        Injective ⇑((1 : (ℂ →L[ℝ] ℂ)) + t • (fderiv ℝ k z - 1) + E)
  obtain ⟨C, ε, hC, hε, W, hW, hSW, hWA, hWb⟩ : Q (S ∩ sphere 0 1) := by
    refine (hS.inter_right isClosed_sphere).induction_on ?_ ?_ ?_ fun p hp => ?_
    · exact ⟨0, 1, le_rfl, one_pos, ∅, isOpen_empty, subset_rfl, empty_subset _,
        fun z hz => absurd hz (notMem_empty z)⟩
    · rintro s t hst ⟨C, ε, hC, hε, W, hW, hs, h⟩
      exact ⟨C, ε, hC, hε, W, hW, hst.trans hs, h⟩
    · rintro s t ⟨C, ε, hC, hε, W, hW, hs, hWA, h⟩ ⟨C', ε', hC', hε', W', hW', ht, hWA', h'⟩
      refine ⟨max C C', min ε ε', le_max_of_le_left hC, lt_min hε hε', W ∪ W', hW.union hW',
        union_subset_union hs ht, union_subset hWA hWA', fun z hz hz1 => ?_⟩
      rcases hz with hz | hz
      · exact ⟨(h z hz hz1).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)),
          fun t ht E hE => (h z hz hz1).2 t ht E (hE.trans_le (min_le_left _ _))⟩
      · exact ⟨(h' z hz hz1).1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)),
          fun t ht E hE => (h' z hz hz1).2 t ht E (hE.trans_le (min_le_right _ _))⟩
    · have hp1 := mem_sphere_zero_iff_norm.1 hp.2
      obtain ⟨C, ε, hC, hε, h⟩ := exists_local_bounds hA (hδA hp.1) hp1 hkc hfix
        (hext p (hδA hp.1) hp1)
      obtain ⟨V, hV, hVo, hpV⟩ := _root_.eventually_nhds_iff.1 h
      exact ⟨V ∩ A, mem_nhdsWithin_of_mem_nhds ((hVo.inter hA).mem_nhds ⟨hpV, hδA hp.1⟩),
        C, ε, hC, hε, V ∩ A, hVo.inter hA, Subset.rfl, inter_subset_right,
        fun z hz => hV z hz.1⟩
  -- a collar of the circle inside this neighbourhood
  obtain ⟨η, hη, hηW⟩ : ∃ η > 0, ∀ z ∈ S, ‖z‖ < 1 → 1 - ‖z‖ < η → z ∈ W := by
    let R : Set ℂ := (S ∩ closedBall 0 1) \ W
    have hR : IsCompact R := (hS.inter_right isClosed_closedBall).diff hW
    rcases R.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun z hz hz1 _ => by_contra fun hzW =>
        h.le ⟨⟨hz, mem_closedBall_zero_iff.2 hz1.le⟩, hzW⟩⟩
    · obtain ⟨z₀, hz₀, hmax⟩ := hR.exists_isMaxOn h continuous_norm.continuousOn
      have hlt : ‖z₀‖ < 1 := (mem_closedBall_zero_iff.1 hz₀.1.2).lt_of_ne fun e =>
        hz₀.2 (hSW ⟨hz₀.1.1, mem_sphere_zero_iff_norm.2 e⟩)
      exact ⟨1 - ‖z₀‖, by linarith, fun z hz hz1 hzη => by_contra fun hzW => by
        linarith [show ‖z‖ ≤ ‖z₀‖ from hmax ⟨⟨hz, mem_closedBall_zero_iff.2 hz1.le⟩, hzW⟩]⟩
  obtain ⟨C₁, hC₁⟩ := exists_logarithmic_weight
  set δ := min (min (η / 2) (1 / 2)) (min (ε / (3 * (|Cα| + 1) * (C + 1))) (1 / (4 * (C + 1))))
  have hδ : 0 < δ := by positivity
  set L := 3 * (|C₁| + 1) * (C + 1) / ε
  have hL : 0 < L := by positivity
  obtain ⟨χ, hχs, hχ01, hχ0, hχ1, hχ'⟩ := hC₁ δ hδ L hL
  set μ : ℂ → ℝ := fun z => α z * χ (1 - ‖z‖)
  set Ψ : ℂ → ℂ := fun z => z + μ z • (k z - z)
  have hδη : δ < η :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hη)
  have hδ2 : δ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  -- off the collar the weight vanishes
  have hmem : ∀ z, ‖z‖ < 1 → μ z ≠ 0 → z ∈ W ∧ 1 - ‖z‖ < δ := fun z hz h => by
    have hS' : z ∈ S := by_contra fun hzS =>
      h (by show α₀ z * χ (1 - ‖z‖) = 0; rw [hα0 z hzS, zero_mul])
    have hlt : 1 - ‖z‖ < δ := lt_of_not_ge fun hge => h (by simp [μ, hχ0 _ hge])
    exact ⟨hηW z hS' hz (hlt.trans hδη), hlt⟩
  have hμ0 : ∀ z : ℂ, ‖z‖ < 1 → ¬(z ∈ S ∧ 1 - ‖z‖ ≤ δ) → μ =ᶠ[𝓝 z] 0 := fun z hz h => by
    rcases not_and_or.1 h with h | h
    · filter_upwards [hS.isClosed.isOpen_compl.mem_nhds h] with y hy
      show α₀ y * χ (1 - ‖y‖) = 0
      rw [hα0 y hy, zero_mul]
    · filter_upwards [(show Continuous fun y : ℂ => 1 - ‖y‖ by
        fun_prop).continuousAt.eventually_const_lt (not_le.1 h)] with y hy
      simp [μ, hχ0 _ hy.le]
  have hμc : Continuous μ :=
    hαs.continuous.mul (hχs.continuous.comp (continuous_const.sub continuous_norm))
  have hreg : ∀ z ∈ ball (0 : ℂ) 1, IsRegularAt Ψ z := by
    intro z hzb
    have hz : ‖z‖ < 1 := mem_ball_zero_iff.1 hzb
    by_cases h : z ∈ S ∧ 1 - ‖z‖ ≤ δ
    swap
    · exact IsRegularAt.id.congr_of_eventuallyEq
        ((hμ0 z hz h).mono fun y hy => by simp [Ψ, show μ y = 0 from hy])
    have hzW : z ∈ W := hηW z h.1 hz (h.2.trans_lt hδη)
    have hz0 : z ≠ 0 := fun e => by rw [e, norm_zero] at h; linarith [h.2]
    set y := 1 - ‖z‖
    have hy : 0 < y := sub_pos.2 hz
    obtain ⟨hlip, hinj⟩ := hWb z hzW hz
    have hnd : DifferentiableAt ℝ (‖·‖) z := 
      (contDiffAt_norm ℝ hz0).differentiableAt (n := 1) (by simp)
    have hχd : HasFDerivAt (fun z : ℂ => χ (1 - ‖z‖)) (deriv χ y • -fderiv ℝ (‖·‖) z) z :=
      (hχs.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt z
        (hnd.hasFDerivAt.const_sub 1)
    have hμd : HasFDerivAt μ
        (α z • (deriv χ y • -fderiv ℝ (‖·‖) z) + χ y • fderiv ℝ α z) z :=
      (hαs.differentiable (by simp) z).hasFDerivAt.mul hχd
    set D := α z • (deriv χ y • -fderiv ℝ (‖·‖) z) + χ y • fderiv ℝ α z
    have hks := hsm z ⟨hWA hzW, hzb⟩
    have hkd : HasFDerivAt k (fderiv ℝ k z) z := (hks.differentiableAt (by simp)).hasFDerivAt
    have hΨs : ContDiffAt ℝ ∞ Ψ z :=
      contDiffAt_id.add ((hαs.contDiffAt.mul (hχs.contDiffAt.comp z
        (contDiffAt_const.sub (contDiffAt_norm ℝ hz0)))).smul (hks.sub contDiffAt_id))
    have hΨd : HasFDerivAt Ψ
        ((1 : (ℂ →L[ℝ] ℂ)) + μ z • (fderiv ℝ k z - 1) + D.smulRight (k z - z)) z := by
      rw [add_assoc]
      exact (hasFDerivAt_id z).add (hμd.smul (hkd.sub (hasFDerivAt_id z)))
    have hDn : ‖D‖ ≤ |C₁| / (L * y) + |Cα| := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, norm_smul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (hα01 z).1]
        calc α z * (|deriv χ y| * ‖fderiv ℝ (‖·‖) z‖)
            ≤ 1 * (|C₁| / (L * y) * 1) := by
              refine mul_le_mul (hα01 z).2 (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
                (by positivity) zero_le_one
              · exact (hχ' y hy).trans (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))
              · simpa using norm_fderiv_le_of_lipschitz (𝕜 := ℝ)
                  (lipschitzWith_one_norm : LipschitzWith 1 (‖·‖ : ℂ → ℝ))
          _ = |C₁| / (L * y) := by ring
      · rw [norm_smul, Real.norm_of_nonneg (hχ01 y).1]
        refine (mul_le_of_le_one_left (norm_nonneg _) (hχ01 y).2).trans ?_
        by_cases h0 : fderiv ℝ α z = 0
        · simp [h0]
        · exact (hCα z (hα' z h0)).trans (le_abs_self _)
    have hEn : ‖D.smulRight (k z - z)‖ < ε := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      calc ‖D‖ * ‖k z - z‖ ≤ (|C₁| / (L * y) + |Cα|) * (C * y) :=
            mul_le_mul hDn hlip (norm_nonneg _) (by positivity)
        _ = |C₁| * C / L + |Cα| * C * y := by field_simp
        _ ≤ ε / 3 + ε / 3 := by
            refine add_le_add ?_ ?_
            · rw [div_le_iff₀ hL, show ε / 3 * L = (|C₁| + 1) * (C + 1) by
                simp only [L]; field_simp]
              nlinarith [abs_nonneg C₁]
            · have h1 : y ≤ ε / (3 * (|Cα| + 1) * (C + 1)) :=
                h.2.trans ((min_le_right _ _).trans (min_le_left _ _))
              rw [le_div_iff₀ (by positivity)] at h1
              nlinarith [abs_nonneg Cα, mul_nonneg hy.le hC, hy]
        _ < ε := by linarith
    refine .of_injective rfl hΨs ?_
    rw [hΨd.fderiv]
    exact hinj _ ⟨mul_nonneg (hα01 z).1 (hχ01 y).1,
      mul_le_one₀ (hα01 z).2 (hχ01 y).1 (hχ01 y).2⟩ _ hEn
  have hfixΨ : ∀ z, ‖z‖ = 1 → Ψ z = z := fun z hz => by
    by_cases h : z ∈ S
    · simp [Ψ, hfix z (hδA h) hz]
    · simp [Ψ, μ, α, hα0 z h]
  have hμ01 : ∀ z, μ z ∈ Icc (0 : ℝ) 1 := fun z =>
    ⟨mul_nonneg (hα01 z).1 (hχ01 _).1, mul_le_one₀ (hα01 z).2 (hχ01 _).1 (hχ01 _).2⟩
  have hball : MapsTo Ψ (ball 0 1) (ball 0 1) := fun z hz => by
    have h1 := (convex_ball (0 : ℂ) 1) hz (hkb hz) (sub_nonneg.2 (hμ01 z).2) (hμ01 z).1
      (sub_add_cancel 1 (μ z))
    convert h1 using 1
    simp only [Ψ, smul_sub, sub_smul, one_smul]
    abel
  have hΨ0 : Ψ 0 = 0 := by
    have : μ 0 = 0 := by simp [μ, hχ0 1 (by linarith)]
    simp [Ψ, this]
  have hone : ∀ z ∈ ball (0 : ℂ) 1, Ψ z = 0 → z = 0 := fun z hz h0 => by
    have hz1 := mem_ball_zero_iff.1 hz
    by_contra hz0
    by_cases hμ : μ z = 0
    · exact hz0 (by simpa [Ψ, hμ] using h0)
    obtain ⟨hzW, hy⟩ := hmem z hz1 hμ
    have h2 : C * δ ≤ 1 / 4 := by
      have h3 : δ ≤ 1 / (4 * (C + 1)) := (min_le_right _ _).trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h3
      nlinarith
    have h1 : ‖μ z • (k z - z)‖ ≤ C * δ := by
      rw [norm_smul, Real.norm_of_nonneg (hμ01 z).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hμ01 z).2).trans
        ((hWb z hzW hz1).1.trans (mul_le_mul_of_nonneg_left hy.le hC))
    have e : ‖z‖ = ‖μ z • (k z - z)‖ := by
      have h3 := congrArg norm (eq_neg_of_add_eq_zero_left (show z + μ z • (k z - z) = 0 from h0))
      rwa [norm_neg] at h3
    linarith
  have hΨc : ContinuousOn Ψ (closedBall 0 1) :=
    continuousOn_id.add (hμc.continuousOn.smul (hk.sub continuousOn_id))
  refine ⟨Ψ, hΨc, bijOn_closedBall_of_isRegularAt hΨc hball hfixΨ hreg hΨ0 hone, hball, hreg,
    hfixΨ, fun p hp => nhdsWithin_le_nhds ?_⟩
  have hp1 := mem_sphere_zero_iff_norm.1 (hP1 hp)
  filter_upwards [eventually_nhdsSet_iff_forall.1 hα1 p hp,
    (show Continuous fun y : ℂ => 1 - ‖y‖ by fun_prop).continuousAt.eventually_lt_const
      (show 1 - ‖p‖ < δ * Real.exp (-L) by rw [hp1, sub_self]; positivity)] with z hz hz'
  simp [Ψ, μ, α, hz, hχ1 _ hz'.le]

end Canon
