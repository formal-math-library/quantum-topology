import Canon.Lemmas.Links2.UnitDisc.Conformal
import Canon.Lemmas.Links2.UnitDisc.Rotation
import Canon.Models.InvarianceOfDomain.Final
import Canon.Published2.DiscAutomorphism
import Canon.Published2.RiemannMap
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Tests for Riemann maps

The Riemann map is unique and has the largest derivative in the extremal family. Riemann maps of
the disc, of the half-plane and of the inside of a cardioid are computed; the plane has none. For
the plane without a ray the map has no continuous extension to the boundary.
-/

namespace Published2.RiemannMapTests

open Complex Filter Metric RiemannMap Set
open scoped ComplexConjugate ComplexOrder Topology UnitDisc

variable {U K : Set ℂ} {a p q : ℂ} {f g F G : ℂ → ℂ}

/-- The extremal family consists of the injective holomorphic maps into the disc: their derivatives
vanish nowhere. -/
theorem mem_extremalFamily_iff (hU : IsOpen U) (ha : a ∈ U) :
    f ∈ extremalFamily U a ↔
      DifferentiableOn ℂ f U ∧ InjOn f U ∧ MapsTo f U (ball 0 1) ∧ f a = 0 := by
  simp only [extremalFamily, mem_ofPred_eq, UnitDisc.isConformalTransformation_iff]
  tauto

/-- The Riemann map belongs to the extremal family. -/
theorem mem_extremalFamily (h : IsRiemannMap U a f) : f ∈ extremalFamily U a :=
  ⟨h.mem, h.conformal, mapsTo_iff_image_subset.2 h.image_eq.le, h.map_eq_zero⟩

/-- The Riemann map has the largest derivative in the extremal family. -/
theorem norm_deriv_le (h : IsRiemannMap U a f) (hg : g ∈ extremalFamily U a) :
    ‖deriv g a‖ ≤ ‖deriv f a‖ := by
  obtain ⟨-, k, hk, hkf, hkd⟩ := UnitDisc.exists_inverse h.conformal
  rw [h.image_eq] at hk
  obtain ⟨ha, hgc, hgm, hga⟩ := hg
  have hkm : MapsTo k (ball 0 1) U := by
    rw [← h.image_eq]
    rintro _ ⟨z, hz, rfl⟩
    rwa [hkf hz]
  have hk0 : k 0 = a := by rw [← h.map_eq_zero, hkf ha]
  have hgk := norm_deriv_le_one_of_mapsTo_ball (f := g ∘ k) (c := 0) (R := 1)
    ((UnitDisc.isConformalTransformation_iff.1 hgc).2.1.comp hk hkm)
    (by rw [Function.comp_apply, hk0, hga]
        exact (hgm.comp hkm).mono_right ball_subset_closedBall) one_pos
  have hd := hkd a ha
  rw [h.map_eq_zero] at hd
  have := HasDerivAt.comp (h₂ := g) (0 : ℂ) (by rw [hk0]; exact (hgc.2.2 a ha).2.hasDerivAt) hd
  rw [this.deriv, norm_mul, norm_inv, ← div_eq_mul_inv, div_le_one] at hgk
  · exact hgk
  · exact norm_pos_iff.2 h.deriv_pos.ne'

/-- The normalised Riemann map is unique. -/
theorem eqOn (h : IsRiemannMap U a f) (h' : IsRiemannMap U a g) : EqOn f g U := by
  obtain ⟨-, k, hk, hkf, hkd⟩ := UnitDisc.exists_inverse h.conformal
  obtain ⟨-, l, hl, hlg, -⟩ := UnitDisc.exists_inverse h'.conformal
  rw [h.image_eq] at hk
  rw [h'.image_eq] at hl
  have inv : ∀ {u v : ℂ → ℂ}, IsRiemannMap U a u → LeftInvOn v u U →
      MapsTo v (ball 0 1) U ∧ ∀ z ∈ ball (0 : ℂ) 1, u (v z) = z := fun {u v} hu hv => by
    rw [← hu.image_eq]
    refine ⟨?_, ?_⟩ <;> rintro _ ⟨z, hz, rfl⟩ <;> simp only [hv hz, hz]
  have hfd := (UnitDisc.isConformalTransformation_iff.1 h.conformal).2.1
  have hgd := (UnitDisc.isConformalTransformation_iff.1 h'.conformal).2.1
  have hfm : MapsTo f U (ball 0 1) := mapsTo_iff_image_subset.2 h.image_eq.le
  have hgm : MapsTo g U (ball 0 1) := mapsTo_iff_image_subset.2 h'.image_eq.le
  have hk0 : k 0 = a := by rw [← h.map_eq_zero, hkf h.mem]
  obtain ⟨c, hc, hrot⟩ := UnitDisc.exists_eqOn_mul (f := g ∘ k) (g := f ∘ l)
    (hgd.comp hk (inv h hkf).1) (hfd.comp hl (inv h' hlg).1) (hgm.comp (inv h hkf).1)
    (hfm.comp (inv h' hlg).1)
    (fun z hz => by simp only [Function.comp_apply, hlg ((inv h hkf).1 hz), (inv h hkf).2 z hz])
    (by rw [Function.comp_apply, hk0, h'.map_eq_zero])
  have hgf : EqOn g (fun z => c * f z) U := fun z hz => by
    simpa only [Function.comp_apply, hkf hz] using hrot (hfm hz)
  have hd : deriv g a = c * deriv f a := by
    rw [(hgf.eventuallyEq_of_mem (h.conformal.1.mem_nhds h.mem)).deriv_eq]
    exact deriv_const_mul _ (h.conformal.2.2 a h.mem).2
  have hc1 : c = 1 := by
    have hpos : 0 < c := by
      have := h'.deriv_pos
      rw [hd] at this
      exact (mul_pos_iff_of_pos_right h.deriv_pos).1 this
    rw [Complex.eq_coe_norm_of_nonneg hpos.le, hc, ofReal_one]
  exact fun z hz => by simp [hgf hz, hc1]

/-- The plane has no Riemann map, by Liouville's theorem; even its extremal family is empty. -/
theorem extremalFamily_univ : extremalFamily univ a = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun f ⟨_, hf, hm, _⟩ => zero_ne_one (α := ℂ) ?_
  refine hf.2.1 (mem_univ _) (mem_univ _) ?_
  exact Differentiable.apply_eq_apply_of_bounded (fun z => (hf.2.2 z (mem_univ z)).2)
    (isBounded_ball.subset (range_subset_iff.2 fun z => hm (mem_univ z))) 0 1

/-- The Riemann map of the disc normalised at `a` is the Möbius automorphism `φ_a`. -/
theorem isRiemannMap_disc (a : 𝔻) (hf : ∀ z : 𝔻, f z = DiscAutomorphism.onDisc a z) :
    IsRiemannMap (ball 0 1) a f := by
  have mem : ∀ z : 𝔻, (z : ℂ) ∈ ball (0 : ℂ) 1 := fun z => by simpa using z.norm_lt_one
  have lift : ∀ z ∈ ball (0 : ℂ) 1, ∃ w : 𝔻, (w : ℂ) = z := fun z hz =>
    ⟨.mk z (by simpa using hz), rfl⟩
  have hne : ∀ z ∈ ball (0 : ℂ) 1, 1 - conj (a : ℂ) * z ≠ 0 := fun z hz h => by
    have h₁ : ‖conj (a : ℂ) * z‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
    rw [norm_mul, RCLike.norm_conj] at h₁
    nlinarith [a.norm_lt_one, norm_nonneg (a : ℂ), norm_nonneg z, mem_ball_zero_iff.1 hz]
  have hfe : EqOn f (fun z => (z - a) / (1 - conj (a : ℂ) * z)) (ball 0 1) := fun z hz => by
    obtain ⟨w, rfl⟩ := lift z hz
    exact hf w
  have hd : ∀ z ∈ ball (0 : ℂ) 1,
      HasDerivAt f ((1 - conj (a : ℂ) * a) / (1 - conj (a : ℂ) * z) ^ 2) z := fun z hz => by
    have h₁ : HasDerivAt (fun z : ℂ => 1 - conj (a : ℂ) * z) (-conj (a : ℂ)) z := by
      simpa using ((hasDerivAt_id z).const_mul (conj (a : ℂ))).const_sub 1
    refine ((((hasDerivAt_id z).sub_const (a : ℂ)).div h₁ (hne z hz)).congr_deriv
      ?_).congr_of_eventuallyEq (hfe.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz))
    simp only [id]
    ring
  refine ⟨mem a, UnitDisc.isConformalTransformation_iff.2 ⟨isOpen_ball, fun z hz =>
    (hd z hz).differentiableAt.differentiableWithinAt, ?_⟩, ?_, ?_, ?_⟩
  · intro z hz w hw h
    obtain ⟨z, rfl⟩ := lift z hz
    obtain ⟨w, rfl⟩ := lift w hw
    rw [hf, hf] at h
    exact congrArg _ ((DiscAutomorphism.onDisc a).injective (UnitDisc.coe_injective h))
  · refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨z, rfl⟩ := lift z hz
      exact hf z ▸ mem _
    · obtain ⟨z, rfl⟩ := lift z hz
      exact ⟨(DiscAutomorphism.onDisc a).symm z, mem _, by
        rw [hf, Homeomorph.apply_symm_apply]⟩
  · rw [hf]
    simp [DiscAutomorphism.onDisc]
  · rw [(hd a (mem a)).deriv, ← normSq_eq_conj_mul_self, ← ofReal_one, ← ofReal_sub, pow_two,
      ← ofReal_mul, ← ofReal_div, zero_lt_real]
    have := a.normSq_lt_one
    exact div_pos (by linarith) (by nlinarith)

/-- The extension of `φ_a` from the open disc to the circle is the homeomorphism of the circle given
by `a`, whatever the values of the function off the disc. -/
theorem boundaryExtension_disc (a : 𝔻) (hf : ∀ z : 𝔻, f z = DiscAutomorphism.onDisc a z)
    (u : Circle) (hu : (u : ℂ) ∈ closure (ball (0 : ℂ) 1)) :
    boundaryExtension (ball 0 1) f ⟨u, hu⟩ = DiscAutomorphism.onCircle a u := by
  have hne : 1 - conj (a : ℂ) * u ≠ 0 := fun h => by
    have h₁ : ‖conj (a : ℂ) * u‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
    rw [norm_mul, RCLike.norm_conj, u.norm_coe, mul_one] at h₁
    exact a.norm_lt_one.ne h₁
  refine extendFrom_eq hu (Tendsto.congr' (f₁ := fun z => (z - a) / (1 - conj (a : ℂ) * z)) ?_ ?_)
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hf (.mk z (by simpa using hz))).symm
  · exact (((continuous_id.sub continuous_const).continuousAt.div
      (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt hne).tendsto).mono_left
      nhdsWithin_le_nhds

/-- The Riemann map of the upper half-plane normalised at `i` is `z ↦ i (z - i) / (z + i)`. -/
theorem isRiemannMap_halfPlane :
    IsRiemannMap {z | 0 < z.im} I (fun z => I * ((z - I) / (z + I))) := by
  have hne : ∀ z : ℂ, 0 < z.im → z + I ≠ 0 := fun z hz h => by
    have := congrArg im h
    simp at this
    linarith
  have hd : ∀ z : ℂ, 0 < z.im →
      HasDerivAt (fun z : ℂ => I * ((z - I) / (z + I))) (-2 / (z + I) ^ 2) z := fun z hz => by
    refine ((((hasDerivAt_id z).sub_const I).div ((hasDerivAt_id z).add_const I)
      (hne z hz)).const_mul I).congr_deriv ?_
    simp only [id]
    rw [← mul_div_assoc]
    congr 1
    linear_combination 2 * I_mul_I
  refine ⟨by simp, UnitDisc.isConformalTransformation_iff.2
    ⟨isOpen_lt continuous_const continuous_im, fun z hz =>
      (hd z hz).differentiableAt.differentiableWithinAt, fun z hz w hw h => ?_⟩, ?_, by simp, ?_⟩
  · have h₁ := mul_left_cancel₀ I_ne_zero h
    rw [div_eq_div_iff (hne z hz) (hne w hw)] at h₁
    have h₂ : 2 * I * (z - w) = 0 := by linear_combination h₁
    simpa [sub_eq_zero] using h₂
  · ext w
    rw [mem_ball_zero_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [mem_ofPred_eq] at hz
      rw [norm_mul, norm_I, one_mul, norm_div, div_lt_one (norm_pos_iff.2 (hne z hz))]
      refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
      rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
      simp
      nlinarith
    · intro hw
      have h1 : 1 + I * w ≠ 0 := fun h => by
        have h₁ : ‖I * w‖ = 1 := by rw [← norm_neg, ← eq_neg_of_add_eq_zero_left h, norm_one]
        rw [norm_mul, norm_I, one_mul] at h₁
        linarith
      refine ⟨I * (1 - I * w) / (1 + I * w), ?_, ?_⟩
      · rw [mem_ofPred_eq, div_im]
        have := normSq_pos.2 h1
        have hw2 : w.re ^ 2 + w.im ^ 2 < 1 := by
          have : normSq w < 1 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
          rw [normSq_apply] at this
          linarith
        rw [← sub_div]
        refine div_pos ?_ this
        simp
        nlinarith
      · have h2 : I * (1 - I * w) / (1 + I * w) + I = 2 * I / (1 + I * w) := by
          rw [div_add' _ _ _ h1]
          ring
        have h3 : I * (1 - I * w) / (1 + I * w) - I = 2 * w / (1 + I * w) := by
          rw [div_sub' h1]
          congr 1
          linear_combination -2 * w * I_mul_I
        simp only
        rw [h2, h3, div_div_div_cancel_right₀ h1]
        field_simp
  · rw [(hd I (by simp)).deriv, show (-2 / (I + I) ^ 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by
      rw [← two_mul, mul_pow, I_sq]; norm_num, zero_lt_real]
    norm_num

/-- A continuous bijection of the closed disc onto a set has a continuous inverse. -/
private theorem continuousOn_invFunOn (hF : ContinuousOn F (closedBall 0 1))
    (hK : BijOn F (closedBall 0 1) K) :
    ContinuousOn (Function.invFunOn F (closedBall 0 1)) K := by
  refine continuousOn_iff_isClosed.2 fun t ht => ⟨F '' (closedBall 0 1 ∩ t), ?_, ?_⟩
  · exact (((isCompact_closedBall 0 1).inter_right ht).image_of_continuousOn
      (hF.mono inter_subset_left)).isClosed
  · rw [← hK.image_eq]
    ext w
    constructor
    · rintro ⟨hw, z, hz, rfl⟩
      rw [mem_preimage, hK.injOn.leftInvOn_invFunOn hz] at hw
      exact ⟨⟨z, ⟨hz, hw⟩, rfl⟩, z, hz, rfl⟩
    · rintro ⟨⟨z, ⟨hz, hzt⟩, rfl⟩, -⟩
      exact ⟨by rwa [mem_preimage, hK.injOn.leftInvOn_invFunOn hz], z, hz, rfl⟩

/-- Conformal maps of the closed disc are the inverses of Riemann maps, up to a rotation: the map
of the open disc is inverse to the Riemann map, and the map of the closed disc is inverse to its
extension to the boundary. -/
theorem exists_isRiemannMap (h : IsClosedDiscMap K p q F) :
    ∃ f : ℂ → ℂ, ∃ c : ℂ, ‖c‖ = 1 ∧ IsRiemannMap (F '' ball 0 1) p f ∧
      closure (F '' ball 0 1) = K ∧ ∀ w : closure (F '' ball 0 1),
        ‖boundaryExtension (F '' ball 0 1) f w‖ ≤ 1 ∧
          F (c * boundaryExtension (F '' ball 0 1) f w) = w := by
  set k := Function.invFunOn F (closedBall 0 1)
  have hk : ContinuousOn k K := continuousOn_invFunOn h.continuousOn h.bijOn
  have hkF : LeftInvOn k F (closedBall 0 1) := h.bijOn.injOn.leftInvOn_invFunOn
  have hball : ball (0 : ℂ) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨hUo, g, hg, hgF, hgd⟩ := UnitDisc.exists_inverse h.conformal
  have hgk : EqOn k g (F '' ball 0 1) := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hkF (hball hz), hgF hz]
  have hkd : HasDerivAt k (deriv F 0)⁻¹ p := by
    rw [← h.map_zero]
    exact (hgd 0 h0).congr_of_eventuallyEq
      (hgk.eventuallyEq_of_mem (hUo.mem_nhds (mem_image_of_mem F h0)))
  have hne := UnitDisc.deriv_ne_zero h.conformal h0
  have hn : (‖deriv F 0‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hne)
  set c : ℂ := ‖deriv F 0‖ / deriv F 0 with hc
  have hc1 : ‖c‖ = 1 := by
    rw [hc, norm_div, norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hne)]
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (hc1 ▸ one_ne_zero)
  have hfF : ∀ z ∈ closedBall (0 : ℂ) 1, c⁻¹ * k (F z) = c⁻¹ * z := fun z hz => by rw [hkF hz]
  have hcl : closure (F '' ball 0 1) = K := by
    rw [← h.bijOn.image_eq, ← closure_ball (0 : ℂ) one_ne_zero]
    exact (image_closure_of_isCompact (by
      rw [closure_ball (0 : ℂ) one_ne_zero]; exact isCompact_closedBall 0 1) (by
      rw [closure_ball (0 : ℂ) one_ne_zero]; exact h.continuousOn)).symm
  refine ⟨fun w => c⁻¹ * k w, c, hc1, ⟨⟨0, h0, h.map_zero⟩,
    UnitDisc.isConformalTransformation_iff.2 ⟨hUo, (hg.congr hgk).const_mul _, ?_⟩, ?_, ?_, ?_⟩,
    hcl, fun w => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ hzw
    simp only [hfF z (hball hz), hfF w (hball hw)] at hzw
    rw [mul_left_cancel₀ (inv_ne_zero hc0) hzw]
  · ext w
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      simp only [hfF z (hball hz)]
      rwa [mem_ball_zero_iff, norm_mul, norm_inv, hc1, inv_one, one_mul, ← mem_ball_zero_iff]
    · intro hw
      have hcw : c * w ∈ ball (0 : ℂ) 1 := by
        rwa [mem_ball_zero_iff, norm_mul, hc1, one_mul, ← mem_ball_zero_iff]
      refine ⟨F (c * w), ⟨c * w, hcw, rfl⟩, ?_⟩
      simp only [hfF _ (hball hcw)]
      rw [inv_mul_cancel_left₀ hc0]
  · simp only [← h.map_zero, hfF 0 (hball h0), mul_zero]
  · rw [(hkd.const_mul c⁻¹).deriv, hc, inv_div, div_mul_eq_mul_div, mul_inv_cancel₀ hne, one_div,
      ← ofReal_inv, zero_lt_real]
    exact inv_pos.2 (norm_pos_iff.2 hne)
  · have hw : boundaryExtension (F '' ball 0 1) (fun w => c⁻¹ * k w) w = c⁻¹ * k w := by
      refine extendFrom_eq w.2 (tendsto_const_nhds.mul ?_)
      exact (hk w (hcl ▸ w.2)).mono_left (nhdsWithin_mono _ (subset_closure.trans hcl.le))
    obtain ⟨z, hz, hzw⟩ := h.bijOn.surjOn (hcl ▸ w.2 : (w : ℂ) ∈ K)
    rw [hw, ← hzw, hfF z hz, mul_inv_cancel_left₀ hc0, norm_mul, norm_inv, hc1, inv_one, one_mul]
    exact ⟨mem_closedBall_zero_iff.1 hz, rfl⟩

/-- The images of the open disc under two conformal maps onto one closed domain agree, by
invariance of domain. -/
private theorem image_ball_subset {p' q' : ℂ} (hF : IsClosedDiscMap K p q F)
    (hG : IsClosedDiscMap K p' q' G) : F '' ball 0 1 ⊆ G '' ball 0 1 := by
  set k := Function.invFunOn G (closedBall 0 1)
  have hk : ContinuousOn k K := continuousOn_invFunOn hG.continuousOn hG.bijOn
  have hGk : ∀ w ∈ K, k w ∈ closedBall (0 : ℂ) 1 ∧ G (k w) = w := fun w hw =>
    ⟨hG.bijOn.surjOn.mapsTo_invFunOn hw, hG.bijOn.surjOn.rightInvOn_invFunOn hw⟩
  have hFK : F '' ball 0 1 ⊆ K :=
    (image_mono ball_subset_closedBall).trans hF.bijOn.image_eq.le
  have hopen := InvarianceOfDomain.isOpen_image_of_injOn rfl
    (UnitDisc.exists_inverse hF.conformal).1 (hk.mono hFK) fun z hz w hw h => by
      rw [← (hGk z (hFK hz)).2, h, (hGk w (hFK hw)).2]
  have hsub : k '' (F '' ball 0 1) ⊆ ball 0 1 := by
    refine (interior_maximal ?_ hopen).trans (interior_closedBall (0 : ℂ) one_ne_zero).le
    rintro _ ⟨w, hw, rfl⟩
    exact (hGk w (hFK hw)).1
  exact fun w hw => ⟨k w, hsub ⟨w, hw, rfl⟩, (hGk w (hFK hw)).2⟩

/-- The conformal map of the closed disc onto a closed domain is determined by the images of the
centre and of `1`. -/
theorem eqOn_closedBall (hF : IsClosedDiscMap K p q F) (hG : IsClosedDiscMap K p q G) :
    EqOn F G (closedBall 0 1) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  obtain ⟨-, k, hk, hkF, -⟩ := UnitDisc.exists_inverse hF.conformal
  obtain ⟨-, l, hl, hlG, -⟩ := UnitDisc.exists_inverse hG.conformal
  have hFG : MapsTo F (ball 0 1) (G '' ball 0 1) :=
    mapsTo_iff_image_subset.2 (image_ball_subset hF hG)
  have hGF : MapsTo G (ball 0 1) (F '' ball 0 1) :=
    mapsTo_iff_image_subset.2 (image_ball_subset hG hF)
  have hlm : ∀ w ∈ G '' ball 0 1, l w ∈ ball (0 : ℂ) 1 ∧ G (l w) = w := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hlG hz]
    exact ⟨hz, rfl⟩
  have hkm : ∀ w ∈ F '' ball 0 1, k w ∈ ball (0 : ℂ) 1 := by
    rintro _ ⟨z, hz, rfl⟩
    rwa [hkF hz]
  obtain ⟨c, hc, hrot⟩ := UnitDisc.exists_eqOn_mul (f := l ∘ F) (g := k ∘ G)
    (hl.comp (UnitDisc.isConformalTransformation_iff.1 hF.conformal).2.1 hFG)
    (hk.comp (UnitDisc.isConformalTransformation_iff.1 hG.conformal).2.1 hGF)
    (fun z hz => (hlm _ (hFG hz)).1) (fun z hz => hkm _ (hGF hz))
    (fun z hz => by simp only [Function.comp_apply, (hlm _ (hFG hz)).2, hkF hz])
    (by rw [Function.comp_apply, hF.map_zero, ← hG.map_zero, hlG h0])
  have hmul : MapsTo (fun z => c * z) (closedBall (0 : ℂ) 1) (closedBall 0 1) := fun z hz => by
    simpa [hc] using hz
  have hext : EqOn F (fun z => G (c * z)) (closedBall 0 1) := by
    refine EqOn.of_subset_closure (s := ball 0 1) (fun z hz => ?_) hF.continuousOn
      (hG.continuousOn.comp (by fun_prop) hmul) ball_subset_closedBall
      (closure_ball (0 : ℂ) one_ne_zero).ge
    rw [← (hlm _ (hFG hz)).2]
    exact congrArg G (hrot hz)
  have hc1 : c = 1 := by
    refine hG.bijOn.injOn (by simpa using hmul h1) h1 ?_
    have := hext h1
    simp only [mul_one] at this
    rw [← this, hF.map_one, hG.map_one]
  exact fun z hz => by simpa [hc1] using hext hz

/-- The map `z ↦ z + z² / 2` of the closed disc onto the closed cardioid. -/
theorem isClosedDiscMap_cardioid :
    IsClosedDiscMap {w | ‖(1 + 2 * w) ^ (2⁻¹ : ℂ) - 1‖ ≤ 1} 0 (3 / 2) (fun z => z + z ^ 2 / 2) := by
  have hsq : ∀ z : ℂ, 1 + 2 * (z + z ^ 2 / 2) = (1 + z) ^ 2 := fun z => by ring
  have hroot : ∀ z ∈ closedBall (0 : ℂ) 1, ((1 + z) ^ 2) ^ (2⁻¹ : ℂ) = 1 + z := fun z hz => by
    have hz1 := mem_closedBall_zero_iff.1 hz
    rcases eq_or_ne z (-1) with rfl | h
    · simp
    · refine sq_cpow_two_inv ?_
      have h₁ : normSq z ≤ 1 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
      rw [normSq_apply] at h₁
      by_contra hneg
      rw [add_re, one_re, not_lt] at hneg
      have hre : z.re = -1 := by nlinarith
      have him : z.im = 0 := by nlinarith
      exact h (Complex.ext (by simpa using hre) (by simpa using him))
  have hinj : InjOn (fun z : ℂ => z + z ^ 2 / 2) (closedBall 0 1) := fun z hz w hw h => by
    have h₁ : (1 + z) ^ 2 = (1 + w) ^ 2 := by
      rw [← hsq, ← hsq]
      exact congrArg (fun x => 1 + 2 * x) h
    have h₂ := hroot z hz
    rw [h₁, hroot w hw] at h₂
    exact (add_left_cancel h₂).symm
  have hd : Differentiable ℂ fun z : ℂ => z + z ^ 2 / 2 := by fun_prop
  refine ⟨hd.continuous.continuousOn, ⟨fun z hz => ?_, hinj, fun w hw => ?_⟩,
    UnitDisc.isConformalTransformation_iff.2 ⟨isOpen_ball, hd.differentiableOn,
      hinj.mono ball_subset_closedBall⟩, by simp, by norm_num⟩
  · simp only [mem_ofPred_eq]
    rw [hsq, hroot z hz, add_sub_cancel_left]
    exact mem_closedBall_zero_iff.1 hz
  · refine ⟨(1 + 2 * w) ^ (2⁻¹ : ℂ) - 1, mem_closedBall_zero_iff.2 hw, ?_⟩
    have h := cpow_ofNat_inv_pow (1 + 2 * w) 2
    simp only
    linear_combination h / 2

/-- Complex conjugation maps the closed disc onto itself and fixes `0` and `1`, but it is not
conformal. -/
theorem not_isClosedDiscMap_conj : ¬ IsClosedDiscMap (closedBall 0 1) 0 1 (conj : ℂ → ℂ) := by
  intro h
  have hid : IsClosedDiscMap (closedBall 0 1) 0 1 (id : ℂ → ℂ) :=
    ⟨continuousOn_id, bijOn_id _, UnitDisc.isConformalTransformation_iff.2
      ⟨isOpen_ball, differentiableOn_id, injOn_id _⟩, rfl, rfl⟩
  have := congrArg im (eqOn_closedBall h hid (by simp : I ∈ closedBall (0 : ℂ) 1))
  norm_num at this

/-- The square of a number with positive real part lies off the negative real axis. -/
private theorem sq_mem_slitPlane {z : ℂ} (hz : 0 < z.re) : z ^ 2 ∈ slitPlane := by
  rw [mem_slitPlane_iff, pow_two, mul_re, mul_im]
  by_cases h : z.im = 0
  · left
    rw [h]
    nlinarith
  · right
    have := mul_ne_zero hz.ne' h
    exact fun h' => this (by linarith)

/-- The Riemann map of the plane without the negative real axis, normalised at `1`. -/
theorem isRiemannMap_slitPlane :
    IsRiemannMap slitPlane 1 (fun z => (z ^ (2⁻¹ : ℂ) - 1) / (z ^ (2⁻¹ : ℂ) + 1)) := by
  have hre : ∀ z ∈ slitPlane, 0 < (z ^ (2⁻¹ : ℂ)).re := fun z hz => by
    have hi : (log z * 2⁻¹).im = z.arg / 2 := by simp [mul_im, log_im, div_eq_mul_inv]
    rw [cpow_def_of_ne_zero (slitPlane_ne_zero hz), exp_re, hi]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
    · linarith [neg_pi_lt_arg z]
    · linarith [lt_of_le_of_ne (arg_le_pi z) (slitPlane_arg_ne_pi hz)]
  have hne : ∀ z ∈ slitPlane, z ^ (2⁻¹ : ℂ) + 1 ≠ 0 := fun z hz h => by
    have := congrArg re h
    rw [add_re, one_re, zero_re] at this
    linarith [hre z hz]
  have hsq : ∀ z : ℂ, (z ^ (2⁻¹ : ℂ)) ^ 2 = z := fun z => cpow_ofNat_inv_pow z 2
  have hd : ∀ z ∈ slitPlane, HasDerivAt (fun z : ℂ => (z ^ (2⁻¹ : ℂ) - 1) / (z ^ (2⁻¹ : ℂ) + 1))
      (2⁻¹ * z ^ ((2⁻¹ : ℂ) - 1) * 2 / (z ^ (2⁻¹ : ℂ) + 1) ^ 2) z := fun z hz => by
    have h := HasDerivAt.cpow_const (c := 2⁻¹) (hasDerivAt_id z) hz
    refine ((h.sub_const 1).div (h.add_const 1) (hne z hz)).congr_deriv ?_
    simp only [id]
    ring
  refine ⟨one_mem_slitPlane, UnitDisc.isConformalTransformation_iff.2 ⟨isOpen_slitPlane,
    fun z hz => (hd z hz).differentiableAt.differentiableWithinAt, fun z hz w hw h => ?_⟩,
    ?_, by simp, ?_⟩
  · simp only [div_eq_div_iff (hne z hz) (hne w hw)] at h
    rw [← hsq z, ← hsq w, show z ^ (2⁻¹ : ℂ) = w ^ (2⁻¹ : ℂ) by linear_combination h / 2]
  · ext w
    rw [mem_ball_zero_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [norm_div, div_lt_one (norm_pos_iff.2 (hne z hz))]
      refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
      rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
      have := hre z hz
      simp only [sub_re, one_re, sub_im, one_im, add_re, add_im]
      nlinarith
    · intro hw
      have h1 : 1 - w ≠ 0 := fun h => by
        rw [← sub_eq_zero.1 h, norm_one] at hw
        exact lt_irrefl _ hw
      have hpos : 0 < ((1 + w) / (1 - w)).re := by
        have hw2 : normSq w < 1 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
        rw [normSq_apply] at hw2
        rw [div_re, ← add_div]
        refine div_pos ?_ (normSq_pos.2 h1)
        simp
        nlinarith
      refine ⟨((1 + w) / (1 - w)) ^ 2, sq_mem_slitPlane hpos, ?_⟩
      simp only [sq_cpow_two_inv hpos]
      rw [div_sub_one h1, div_add_one h1, div_div_div_cancel_right₀ h1]
      ring
  · rw [(hd 1 one_mem_slitPlane).deriv]
    norm_num

/-- The plane without a ray is no Jordan domain: its Riemann map has no continuous extension to the
boundary, as it has two limits at `-1`. -/
theorem not_continuous_boundaryExtension :
    ¬ Continuous (boundaryExtension slitPlane
      (fun z => (z ^ (2⁻¹ : ℂ) - 1) / (z ^ (2⁻¹ : ℂ) + 1))) := by
  intro H
  have hcl : ∀ z : ℂ, z ∈ closure slitPlane := fun z => by
    by_cases hz : z ∈ slitPlane
    · exact subset_closure hz
    · rw [mem_slitPlane_iff, not_or, not_not] at hz
      refine closure_mono (s := {z : ℂ | 0 < z.im}) (fun w hw => Or.inr (ne_of_gt hw)) ?_
      rw [closure_setOfPred_lt_im]
      exact hz.2.ge
  have hcos : ∀ θ ∈ Ioo (-Real.pi) Real.pi, 0 < (exp (θ / 2 * I)).re := fun θ hθ => by
    rw [← ofReal_ofNat, ← ofReal_div, exp_ofReal_mul_I_re]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hsq : ∀ θ : ℝ, exp (θ * I) = exp (θ / 2 * I) ^ 2 := fun θ => by
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  have hE : ∀ z ∈ slitPlane, boundaryExtension slitPlane
      (fun z => (z ^ (2⁻¹ : ℂ) - 1) / (z ^ (2⁻¹ : ℂ) + 1)) ⟨z, hcl z⟩ =
      (z ^ (2⁻¹ : ℂ) - 1) / (z ^ (2⁻¹ : ℂ) + 1) := fun z hz =>
    extendFrom_extends (fun w hw =>
      (isRiemannMap_slitPlane.conformal.2.2 w hw).2.continuousAt.continuousWithinAt) z hz
  have key : EqOn (fun θ : ℝ => boundaryExtension slitPlane
      (fun z => (z ^ (2⁻¹ : ℂ) - 1) / (z ^ (2⁻¹ : ℂ) + 1)) ⟨exp (θ * I), hcl _⟩ *
        (exp (θ / 2 * I) + 1)) (fun θ : ℝ => exp (θ / 2 * I) - 1) (Icc (-Real.pi) Real.pi) := by
    refine EqOn.of_subset_closure (s := Ioo (-Real.pi) Real.pi) (fun θ hθ => ?_) ?_ ?_
      Ioo_subset_Icc_self (closure_Ioo (by linarith [Real.pi_pos])).ge
    · have hs := hcos θ hθ
      have hne : exp (θ / 2 * I) + 1 ≠ 0 := fun h => by
        have := congrArg re h
        rw [add_re, one_re, zero_re] at this
        linarith
      rw [hE _ (hsq θ ▸ sq_mem_slitPlane hs), hsq θ, sq_cpow_two_inv hs, div_mul_cancel₀ _ hne]
    · exact ((H.comp (by fun_prop)).mul (by fun_prop)).continuousOn
    · fun_prop
  have h₁ := key (right_mem_Icc.2 (by linarith [Real.pi_pos]))
  have h₂ := key (left_mem_Icc.2 (by linarith [Real.pi_pos]))
  simp only [ofReal_neg, neg_mul, neg_div, exp_pi_mul_I, exp_neg, exp_pi_div_two_mul_I, inv_neg,
    inv_one, inv_I] at h₁ h₂
  have h₃ := congrArg im (show (2 : ℂ) * I = 0 by
    linear_combination ((1 + I) * h₂ - (1 - I) * h₁) / 2)
  simp at h₃

end Published2.RiemannMapTests
