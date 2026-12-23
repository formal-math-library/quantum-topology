import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy
import Canon.Other.Proofs.Lemmas.Skein.Peripheral.Chart
import Canon.Other.Proofs.Lemmas.Skein.Peripheral.TangentParameter
import Canon.Other.Proofs.Skein.Curves
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# A plane chart along an arc of a simple closed curve

A simple closed curve in an open set of a surface has a plane chart at the point of parameter `0`
whose real axis runs along the curve with the parameter `slowParameter ε` and which meets the
curve only there.
-/

noncomputable section

open Set Function Filter Topology Metric Complex
open scoped Manifold ContDiff

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

omit [IsManifold I ∞ S] in
/-- The differentials of a plane chart of a surface are bijective. -/
lemma IsPlaneChartAt.bijective_mfderiv {e : ℂ → S} {v : S} (h : IsPlaneChartAt I e v)
    (hE : Module.finrank ℝ E = 2) (z : ℂ) : Bijective (mfderiv 𝓘(ℝ, ℂ) I e z) :=
  let f : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) I e z
  ⟨h.injective_mfderiv z, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := f.toLinearMap) (Complex.finrank_real_complex.trans hE.symm)).1 (h.injective_mfderiv z)⟩

/-- The squeeze of the plane into a small box which follows the parameter `slowParameter ε` on
the axis. -/
def squeeze (ε : ℝ) (z : ℂ) : ℂ :=
  slowParameter ε z.re + (ε * Real.arctan z.im : ℝ) * Complex.I

@[simp] lemma re_squeeze (ε : ℝ) (z : ℂ) : (squeeze ε z).re = slowParameter ε z.re := by
  simp [squeeze]

@[simp] lemma im_squeeze (ε : ℝ) (z : ℂ) : (squeeze ε z).im = ε * Real.arctan z.im := by
  simp [squeeze]

lemma contDiff_squeeze (ε : ℝ) : ContDiff ℝ ∞ (squeeze ε) :=
  (ofRealCLM.contDiff.comp ((contDiff_slowParameter ε).comp reCLM.contDiff)).add
    ((ofRealCLM.contDiff.comp (contDiff_const.mul
      (Real.contDiff_arctan.comp imCLM.contDiff))).mul contDiff_const)

lemma injective_squeeze {ε : ℝ} (hε : 0 < ε) : Injective (squeeze ε) := fun z w h => by
  have hs : StrictMono (slowParameter ε) := strictMono_of_deriv_pos (deriv_slowParameter_pos hε)
  refine Complex.ext (hs.injective ?_) (Real.arctan_injective (mul_left_cancel₀ hε.ne' ?_))
  · simpa using congrArg Complex.re h
  · simpa using congrArg Complex.im h

lemma injective_fderiv_squeeze {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    Injective (fderiv ℝ (squeeze ε) z) := by
  have h : HasFDerivAt (squeeze ε) (fderiv ℝ (squeeze ε) z) z :=
    ((contDiff_squeeze ε).differentiable (by simp) z).hasFDerivAt
  have hd : DifferentiableAt ℝ (slowParameter ε) z.re :=
    (contDiff_slowParameter ε).differentiable (by simp) z.re
  have hre : reCLM.comp (fderiv ℝ (squeeze ε) z) =
      deriv (slowParameter ε) z.re • reCLM := by
    refine HasFDerivAt.unique (f := fun w => (squeeze ε w).re) (reCLM.hasFDerivAt.comp z h) ?_
    simp only [re_squeeze]
    exact hd.hasDerivAt.comp_hasFDerivAt z reCLM.hasFDerivAt
  have him : imCLM.comp (fderiv ℝ (squeeze ε) z) = (ε * (1 / (1 + z.im ^ 2))) • imCLM := by
    refine HasFDerivAt.unique (f := fun w => (squeeze ε w).im) (imCLM.hasFDerivAt.comp z h) ?_
    simp only [im_squeeze]
    exact ((Real.hasDerivAt_arctan z.im).const_mul ε).comp_hasFDerivAt z imCLM.hasFDerivAt
  intro a b hab
  refine Complex.ext (mul_left_cancel₀ (deriv_slowParameter_pos hε z.re).ne' ?_)
    (mul_left_cancel₀ (show ε * (1 / (1 + z.im ^ 2)) ≠ 0 by positivity) ?_)
  · exact (DFunLike.congr_fun hre a).symm.trans
      ((congrArg Complex.re hab).trans (DFunLike.congr_fun hre b))
  · exact (DFunLike.congr_fun him a).symm.trans
      ((congrArg Complex.im hab).trans (DFunLike.congr_fun him b))

lemma norm_squeeze_lt {ε : ℝ} (hε : 0 < ε) (z : ℂ) : ‖squeeze ε z‖ < 3 * ε := by
  refine lt_of_le_of_lt (norm_le_abs_re_add_abs_im _) ?_
  rw [re_squeeze, im_squeeze, abs_mul, abs_of_pos hε]
  have h1 := abs_slowParameter_lt hε z.re
  have h2 : |Real.arctan z.im| ≤ 2 := abs_le.2
    ⟨by linarith [Real.neg_pi_div_two_lt_arctan z.im, Real.pi_le_four],
      by linarith [Real.arctan_lt_pi_div_two z.im, Real.pi_le_four]⟩
  nlinarith

variable [T2Space S]

/-- A plane chart at the point of parameter `0` of a curve, along the axis of which the curve runs
with the parameter `slowParameter ε`, and which meets the curve only on the axis. -/
theorem exists_tangentChart (hE : Module.finrank ℝ E = 2) {U : TopologicalSpace.Opens S}
    (γ : SimpleClosedCurve I U) (hint : I.IsInteriorPoint (γ 0 : S)) :
    ∃ (ε : ℝ) (Ψ : ℂ → S), 0 < ε ∧ ε ≤ 1 / 2 ∧ IsPlaneChartAt I Ψ (γ 0 : S) ∧ range Ψ ⊆ U ∧
      (∀ x : ℝ, Ψ x = γ (slowParameter ε x)) ∧
      ∀ z : ℂ, Ψ z ∈ Subtype.val '' γ.range → z.im = 0 := by
  set γ' : ℝ → S := fun t => γ t with hγ'
  have hγs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ' :=
    (ContMDiff.subtypeVal_comp_iff U _).2 γ.contMDiff_toFun
  obtain ⟨e₀, he, hsub⟩ := exists_isPlaneChartAt hE I (γ' 0) hint (U.2.mem_nhds (γ 0).2)
  have hbij := he.bijective_mfderiv hE
  set c : ℝ → ℂ := fun t => invFun e₀ (γ' t) with hc
  obtain ⟨T, hT, hTsub⟩ : ∃ T : Set ℝ, IsOpen T ∧ 0 ∈ T ∧ T ⊆ γ' ⁻¹' range e₀ :=
    ⟨_, he.isOpenEmbedding.isOpen_range.preimage hγs.continuous, ⟨0, he.apply_zero⟩, subset_rfl⟩
  have hec : ∀ t ∈ T, e₀ (c t) = γ' t := fun t ht => invFun_eq (hTsub.2 ht)
  have hcs : ContDiffOn ℝ ∞ c T := fun t ht => by
    have h := contMDiffAt_invFun he.contMDiff he.isOpenEmbedding (hbij (c t))
    rw [hec t ht] at h
    exact (contMDiffAt_iff_contDiffAt.1 (h.comp t (hγs t))).contDiffWithinAt
  have h0T : (0 : ℝ) ∈ T := hTsub.1
  have hc0 : c 0 = 0 := he.isOpenEmbedding.injective (by rw [hec 0 h0T, he.apply_zero])
  have hcd : DifferentiableAt ℝ c 0 :=
    (hcs.differentiableOn (by simp) 0 h0T).differentiableAt (hT.mem_nhds h0T)
  set d := deriv c 0 with hd
  have hd0 : d ≠ 0 := by
    intro h0
    have hv : mfderiv 𝓘(ℝ, ℝ) I γ' 0 (1 : ℝ) = 0 := by
      have he' : γ' =ᶠ[𝓝 0] e₀ ∘ c := by
        filter_upwards [hT.mem_nhds h0T] with t ht
        exact (hec t ht).symm
      rw [he'.mfderiv_eq, mfderiv_comp 0 (he.contMDiff.mdifferentiableAt (by simp))
        hcd.mdifferentiableAt, mfderiv_eq_fderiv]
      show mfderiv 𝓘(ℝ, ℂ) I e₀ (c 0) (fderiv ℝ c 0 1) = 0
      rw [fderiv_apply_one_eq_deriv, ← hd, h0]
      exact ContinuousLinearMap.map_zero _
    refine γ.immersion 0 ?_
    have hcomp := mfderiv_comp (g := (Subtype.val : U → S)) 0
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (γ.contMDiff_toFun.mdifferentiableAt (x := (0 : ℝ)) (by simp))
    rw [show (Subtype.val : U → S) ∘ γ.toFun = γ' from rfl] at hcomp
    exact ((U.isLocalDiffeomorph_val (I := I) (n := 1) (γ 0)).mfderivToContinuousLinearEquiv
      one_ne_zero).injective (((DFunLike.congr_fun hcomp (1 : ℝ)).symm.trans hv).trans
        (ContinuousLinearMap.map_zero _).symm)
  set G : ℂ → ℂ := fun z => c z.re + (z.im : ℂ) * (Complex.I * d) with hG
  have hGs : ContDiffOn ℝ ∞ G (Complex.re ⁻¹' T) :=
    (hcs.comp reCLM.contDiff.contDiffOn fun z hz => hz).add
      ((ofRealCLM.contDiff.comp imCLM.contDiff).mul contDiff_const).contDiffOn
  have hTo : IsOpen (Complex.re ⁻¹' T) := hT.preimage continuous_re
  let L : ℂ ≃L[ℝ] ℂ :=
    (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 d hd0)).restrictScalars ℝ
  have hGd : HasFDerivAt G (L : ℂ →L[ℝ] ℂ) 0 := by
    have h1 : HasFDerivAt (fun z : ℂ => c z.re) _ 0 :=
      HasFDerivAt.comp (g := c) (0 : ℂ)
        (by simpa using hcd.hasDerivAt.hasFDerivAt) reCLM.hasFDerivAt
    have h2 : HasFDerivAt (fun z : ℂ => (z.im : ℂ) * (Complex.I * d)) _ 0 :=
      (ofRealCLM.hasFDerivAt.comp (0 : ℂ) imCLM.hasFDerivAt).mul_const (Complex.I * d)
    refine (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [L, d]
    apply Complex.ext <;> simp <;> ring
  have hGa : ContDiffAt ℝ ∞ G 0 :=
    hGs.contDiffAt (hTo.mem_nhds (show (0 : ℂ).re ∈ T by simpa using h0T))
  let P := (hGa.hasStrictFDerivAt' hGd (by simp)).toOpenPartialHomeomorph G
  have hlin : ∀ᶠ z in 𝓝 (0 : ℂ), ∃ L' : ℂ ≃L[ℝ] ℂ, (L' : ℂ →L[ℝ] ℂ) = fderiv ℝ G z := by
    have hcont : ContinuousAt (fderiv ℝ G) 0 :=
      (hGa.fderiv_right (m := ∞) (by simp)).continuousAt
    have hev := hcont.eventually_mem
      (show range ((↑) : (ℂ ≃L[ℝ] ℂ) → ℂ →L[ℝ] ℂ) ∈ 𝓝 (fderiv ℝ G 0) by
        rw [hGd.fderiv]; exact ContinuousLinearEquiv.nhds L)
    exact hev
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    (((P.open_source.eventually_mem
      (hGa.hasStrictFDerivAt' hGd (by simp)).mem_toOpenPartialHomeomorph_source)).and
      ((hTo.eventually_mem (show (0 : ℂ).re ∈ T by simpa using h0T)).and hlin))
  set s := min r (1 / 2) / 2 with hs
  have hs0 : 0 < s := half_pos (lt_min hr one_half_pos)
  have hK : IsClosed (e₀ ⁻¹' (γ' '' Icc s (1 - s))) :=
    (isCompact_Icc.image hγs.continuous).isClosed.preimage he.contMDiff.continuous
  have hG0 : G 0 ∉ e₀ ⁻¹' (γ' '' Icc s (1 - s)) := by
    rintro ⟨t, ht, hte⟩
    rw [show e₀ (G 0) = γ' 0 by simp [hG, hc0, he.apply_zero]] at hte
    obtain ⟨n, hn⟩ := γ.injective_mod t 0 (Subtype.ext hte)
    have h1 : (n : ℝ) < 0 := by linarith [ht.1]
    have h2 : (-1 : ℝ) < n := by linarith [ht.2]
    norm_cast at h1 h2
    omega
  obtain ⟨r', hr', havoid⟩ := Metric.mem_nhds_iff.1
    (hGa.continuousAt.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hG0))
  set ε := min (min (r / 4) (r' / 4)) (1 / 2) with hε
  have hε0 : 0 < ε := lt_min (lt_min (by linarith) (by linarith)) one_half_pos
  have hsq : ∀ z, squeeze ε z ∈ ball (0 : ℂ) r ∧ squeeze ε z ∈ ball (0 : ℂ) r' := fun z => by
    have h := norm_squeeze_lt hε0 z
    have h1 : ε ≤ r / 4 := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : ε ≤ r' / 4 := (min_le_left _ _).trans (min_le_right _ _)
    simp only [mem_ball_zero_iff]
    exact ⟨by linarith, by linarith⟩
  set K : ℂ → ℂ := G ∘ squeeze ε with hK'
  have hKs : ContDiff ℝ ∞ K := contDiff_iff_contDiffAt.2 fun z =>
    (hGs.contDiffAt (hTo.mem_nhds (hball (mem_ball.1 (hsq z).1)).2.1)).comp z
      (contDiff_squeeze ε).contDiffAt
  have hGinj : InjOn G (ball 0 r) := fun a ha b hb hab =>
    P.injOn (hball (mem_ball.1 ha)).1 (hball (mem_ball.1 hb)).1 hab
  have hKi : Injective K := fun a b hab =>
    injective_squeeze hε0 (hGinj (hsq a).1 (hsq b).1 hab)
  have hKd : ∀ z, Bijective (fderiv ℝ K z) := fun z => by
    obtain ⟨-, hzT, L', hL'⟩ := hball (mem_ball.1 (hsq z).1)
    have hinj : Injective (fderiv ℝ K z) := by
      rw [hK', fderiv_comp z ((hGs.contDiffAt (hTo.mem_nhds hzT)).differentiableAt (by simp))
        ((contDiff_squeeze ε).differentiable (by simp) z), ← hL']
      exact L'.injective.comp (injective_fderiv_squeeze hε0 z)
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (fderiv ℝ K z).toLinearMap)).1 hinj⟩
  have hKo : IsOpenMap K := isOpenMap_of_hasStrictFDerivAt_equiv
    (f' := fun z => (LinearEquiv.ofBijective (fderiv ℝ K z).toLinearMap (hKd z)
      ).toContinuousLinearEquiv)
    fun z => hKs.contDiffAt.hasStrictFDerivAt'
        (hKs.differentiable (by simp) z).hasFDerivAt (by simp)
  have hKaxis : ∀ x : ℝ, K x = c (slowParameter ε x) := fun x => by
    simp [hK', hG]
  have hT' : ∀ t : ℝ, |t| < r → t ∈ T := fun t ht => by
    simpa using (hball (show dist (t : ℂ) 0 < r by simpa using ht)).2.1
  have hεr : ∀ x, |slowParameter ε x| < r := fun x =>
    (abs_slowParameter_lt hε0 x).trans_le
      (((min_le_left _ _).trans (min_le_left _ _)).trans (by linarith))
  have hslow0 : slowParameter ε 0 = 0 := by simp [slowParameter]
  refine ⟨ε, e₀ ∘ K, hε0, min_le_right _ _, ⟨?_, he.contMDiff.comp hKs.contMDiff, fun z => ?_, ?_⟩,
    (range_comp_subset_range K e₀).trans hsub, fun x => ?_, fun z hz => ?_⟩
  · exact he.isOpenEmbedding.comp (.of_continuous_injective_isOpenMap hKs.continuous hKi hKo)
  · rw [mfderiv_comp z (he.contMDiff.mdifferentiableAt (by simp))
      (hKs.differentiable (by simp) z).mdifferentiableAt, mfderiv_eq_fderiv]
    exact (he.injective_mfderiv _).comp (hKd z).1
  · show e₀ (K 0) = γ' 0
    rw [← ofReal_zero, hKaxis, hslow0, hec 0 h0T]
  · show e₀ (K x) = γ' (slowParameter ε x)
    rw [hKaxis, hec _ (hT' _ (hεr x))]
  · obtain ⟨_, ⟨t, rfl⟩, hzt⟩ := hz
    replace hzt : γ' t = e₀ (K z) := hzt
    have hperk : ∀ k : ℤ, γ' (t - k) = γ' t := fun k =>
      congrArg Subtype.val (by simpa using γ.periodic.sub_int_mul_eq (x := t) k)
    set k : ℤ := ⌊t + s⌋ with hk
    have hk1 : -s ≤ t - k := by linarith [Int.floor_le (t + s)]
    have hk2 : t - k < 1 - s := by linarith [Int.lt_floor_add_one (t + s)]
    have hk3 : t - k < s := not_le.1 fun hle =>
      havoid (hsq z).2 ⟨t - k, ⟨hle, hk2.le⟩, (hperk k).trans hzt⟩
    have hlt : |t - k| < r := by
      rw [abs_lt]
      constructor <;> linarith [min_le_left r (1 / 2 : ℝ)]
    have hK2 : K z = G ((t - k : ℝ) : ℂ) := he.isOpenEmbedding.injective (by
      rw [← hzt, show G ((t - k : ℝ) : ℂ) = c (t - k) by simp [hG], hec _ (hT' _ hlt), hperk])
    have hz' := congrArg Complex.im
      (hGinj (hsq z).1 (mem_ball_zero_iff.2 (by rwa [Complex.norm_real, Real.norm_eq_abs])) hK2)
    simpa [hε0.ne'] using hz'

end Canon.Skein

end
