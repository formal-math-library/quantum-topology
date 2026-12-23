import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.DiscParam
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.PuncturePolar
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# A loop that bounds a disc is swept to a small circle

A loop bounding a disc without marked points is isotopic to one bounding such a disc off any given
diagram; a loop round one puncture is isotopic to each small circle round it. Both motions take
place in coordinates in which the loop is the unit circle; round the puncture the coordinates are
joined to those of the given chart through maps with derivative `(1 - σ) L + σ M`, where `M` is the
dominant one of the complex linear and antilinear parts of `L`.
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

namespace IsPlaneParam

variable {g : ℂ → S.carrier}

lemma contMDiffAt_invFun (h : IsPlaneParam g) (z : ℂ) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (invFun g) (g z) :=
  (contMDiffAt_invFunOn isOpen_univ (fun y _ => h.contMDiff y) h.injective.injOn
    (fun y _ => h.injective_mfderiv y) (mem_univ z)).congr_of_eventuallyEq <| by
    filter_upwards [h.range_mem_nhds z] with x hx
    obtain ⟨y, rfl⟩ := hx
    rw [leftInverse_invFun h.injective y, h.injective.injOn.leftInvOn_invFunOn (mem_univ y)]

/-- In plane coordinates the points of a diagram have empty interior. -/
lemma interior_preimage_image (h : IsPlaneParam g) (A : CurveDiagram S) :
    _root_.interior (g ⁻¹' A.image) = ∅ := by
  by_contra hne
  have h2 := Real.dimH_of_nonempty_interior (nonempty_iff_ne_empty.2 hne)
  have hsub : g ⁻¹' A.image ⊆ ⋃ i, (invFun g ∘ A.curve i) ''
      (innerDomain (A.isArc i) ∩ A.curve i ⁻¹' range g) ∪ {invFun g (A.curve i 0),
        invFun g (A.curve i 1)} := fun z hz => by
    obtain ⟨i, t, ht, he⟩ := CurveDiagram.mem_image.1 hz
    refine mem_iUnion.2 ⟨i, ?_⟩
    have hzt : invFun g (A.curve i t) = z := by rw [he, leftInverse_invFun h.injective z]
    rcases mem_innerDomain_or_eq_endParam ht with ht | ⟨-, b, rfl⟩
    · exact .inl ⟨t, ⟨ht, z, he.symm⟩, hzt⟩
    · cases b
      exacts [.inr (.inl hzt.symm), .inr (.inr hzt.symm)]
  have h1 : dimH (g ⁻¹' A.image) ≤ 1 := by
    refine (dimH_mono hsub).trans ?_
    rw [dimH_iUnion]
    refine iSup_le fun i => ?_
    rw [dimH_union, dimH_finite ((finite_singleton _).insert _), max_eq_left zero_le,
      ← Real.dimH_univ]
    refine (dimH_image_le_of_locally_lipschitzOn fun t ht => ?_).trans
      (dimH_mono (subset_univ _))
    have hc : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (A.curve i) t :=
      (A.isTransverse.contMDiffOn i).contMDiffAt
        (mem_of_superset ((isOpen_innerDomain _).mem_nhds ht.1) (innerDomain_subset _))
    obtain ⟨z, hz⟩ := ht.2
    have hcd : ContDiffAt ℝ ∞ (invFun g ∘ A.curve i) t :=
      contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp t (hz ▸ h.contMDiffAt_invFun z) hc)
    obtain ⟨K, s, hs, hK⟩ := (hcd.of_le (m := 1) (by simp)).exists_lipschitzOnWith
    exact ⟨K, s, mem_nhdsWithin_of_mem_nhds hs, hK⟩
  rw [h2, Complex.finrank_real_complex] at h1
  norm_num at h1

end IsPlaneParam

namespace CurveDiagram

variable {D : CurveDiagram S} {i : Fin D.numCurves}

lemma image_eq_component (hn : D.numCurves = 1) (i : Fin D.numCurves) :
    D.image = D.component i := by
  have : Subsingleton (Fin D.numCurves) := Fin.subsingleton_iff_le_one.2 hn.le
  refine subset_antisymm (iUnion_subset fun j => ?_) (subset_iUnion D.component i)
  rw [Subsingleton.elim j i]

lemma component_eq_range (hi : D.isArc i = false) : D.component i = range (D.curve i) := by
  rw [component, hi]
  simp [paramDomain]

/-- A simple loop given as a plane curve moves with a motion of the plane to an isotopic simple
loop. -/
theorem exists_isotopic_of_motion (hn : D.numCurves = 1) (hi : D.isArc i = false)
    (hs : ∀ s t, D.curve i s = D.curve i t → ∃ k : ℤ, t = s + k) {g g' : ℂ → S.carrier}
    (hg : IsPlaneParam g) (hg' : IsPlaneParam g') {K O : Set ℂ} (hC : D.component i = g '' K)
    (hO : IsOpen O) (hKO : K ⊆ O) {T : ℝ → ℂ → ℂ}
    (hT : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => T p.1 p.2) (univ ×ˢ O))
    (hTi : ∀ s, InjOn (T s) K) (hTd : ∀ s, ∀ z ∈ K, Injective (fderiv ℝ (T s) z))
    (h0 : ∀ z ∈ K, g' (T 0 z) = g z) (hmark : ∀ s, ∀ z ∈ K, g' (T s z) ∉ S.marked) :
    ∃ (D' : CurveDiagram S) (i' : Fin D'.numCurves), D'.numCurves = 1 ∧ D'.isArc i' = false ∧
      (∀ s t, D'.curve i' s = D'.curve i' t → ∃ k : ℤ, t = s + k) ∧ D.IsIsotopic D' ∧
      D'.component i' = g' '' (T 1 '' K) := by
  have hsub : Subsingleton (Fin D.numCurves) := Fin.subsingleton_iff_le_one.2 hn.le
  have hloop : ∀ j, D.isArc j = false := fun j => Subsingleton.elim i j ▸ hi
  set γ : ℝ → ℂ := invFun g ∘ D.curve i
  have hcr : ∀ t, ∃ z ∈ K, g z = D.curve i t := fun t =>
    hC.subset ⟨t, by rw [hi]; trivial, rfl⟩
  have hγ : ∀ t, γ t ∈ K ∧ g (γ t) = D.curve i t := fun t => by
    obtain ⟨z, hz, he⟩ := hcr t
    have e : γ t = z := by simp only [γ, comp_apply, ← he, leftInverse_invFun hg.injective z]
    exact ⟨e ▸ hz, e ▸ he⟩
  have hγK : γ '' univ = K := by
    refine subset_antisymm (image_subset_iff.2 fun t _ => (hγ t).1) fun z hz => ?_
    obtain ⟨t, -, ht⟩ := hC.symm.subset (mem_image_of_mem g hz)
    exact ⟨t, trivial, hg.injective ((hγ t).2.trans ht)⟩
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (D.curve i) := by
    simpa [hi, paramDomain, contMDiffOn_univ] using D.isTransverse.contMDiffOn i
  have hγs : ContDiff ℝ ∞ γ := contDiff_iff_contDiffAt.2 fun t => by
    refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp t ?_ (hc t))
    obtain ⟨z, -, he⟩ := hcr t
    exact he ▸ hg.contMDiffAt_invFun z
  have hv : ∀ t, deriv γ t ≠ 0 := fun t h0' => by
    apply D.isTransverse.2.2.1 i t (by rw [hi]; trivial)
    rw [curveVelocityWithin, hi]
    simp only [paramDomain, Bool.cond_false, mfderivWithin_univ]
    rw [show D.curve i = g ∘ γ from funext fun u => (hγ u).2.symm,
      mfderiv_comp t ((hg.contMDiff _).mdifferentiableAt (by simp))
        (hγs.contMDiff.mdifferentiableAt (by simp))]
    show mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) g (γ t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ t (1 : ℝ)) = 0
    rw [mfderiv_eq_fderiv]
    exact (congrArg (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) g (γ t))
      (show fderiv ℝ γ t 1 = 0 from fderiv_apply_one_eq_deriv.trans h0')).trans (map_zero _)
  have hTs : ∀ s, ∀ z ∈ O, ContDiffAt ℝ ∞ (T s) z := fun s z hz =>
    (hT.contDiffAt ((isOpen_univ.prod hO).mem_nhds ⟨trivial, hz⟩)).comp
      (f := fun w => (s, w)) z (contDiff_const.prodMk contDiff_id).contDiffAt
  set c : ℝ → ℝ → S.carrier := fun s t => g' (T s (γ t))
  have hsimple : ∀ s a b, c s a = c s b → ∃ k : ℤ, b = a + k := fun s a b h => by
    refine hs a b ?_
    rw [← (hγ a).2, ← (hγ b).2, hTi s (hγ a).1 (hγ b).1 (hg'.injective h)]
  have hjoint : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ fun p : ℝ × ℝ => c p.1 p.2 := by
    have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => T p.1 (γ p.2) :=
      contDiff_iff_contDiffAt.2 fun p =>
        (hT.contDiffAt ((isOpen_univ.prod hO).mem_nhds ⟨trivial, hKO (hγ p.2).1⟩)).comp
          (f := fun p : ℝ × ℝ => (p.1, γ p.2)) p
          (contDiff_fst.prodMk (hγs.comp contDiff_snd)).contDiffAt
    exact hg'.contMDiff.comp (h.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd))
  have htr : ∀ s, IsTransverseMulticurve S D.isArc fun _ : Fin D.numCurves => c s := fun s => by
    refine ⟨fun j _ t => congrArg (fun z => g' (T s z)) (congrArg (invFun g)
      (D.isTransverse.periodic hi t)), fun j => ?_, fun j t _ => ?_,
      fun j hj => absurd hj (by simp [hloop j]),
      fun j t _ => ⟨hg'.isInteriorPoint _, hmark s _ (hγ t).1⟩,
      fun j k a _ b _ h hne => absurd ⟨Subsingleton.elim j k, hsimple s a b h⟩ hne,
      fun j k l a _ b _ _ _ h _ => Or.inl ⟨Subsingleton.elim _ _, hsimple s a b h⟩,
      fun j k hj => absurd hj (by simp [hloop j])⟩
    · rw [hloop j]
      exact (hg'.contMDiff.comp (contDiff_iff_contDiffAt.2 fun t =>
        (hTs s _ (hKO (hγ t).1)).comp t hγs.contDiffAt).contMDiff).contMDiffOn
    · rw [curveVelocityWithin, hloop j]
      simp only [paramDomain, Bool.cond_false, mfderivWithin_univ]
      rw [show c s = g' ∘ (T s ∘ γ) from rfl, mfderiv_comp t
        ((hg'.contMDiff _).mdifferentiableAt (by simp))
        (((hTs s _ (hKO (hγ t).1)).comp t hγs.contDiffAt).contMDiffAt.mdifferentiableAt (by simp))]
      intro h
      have h' : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (T s ∘ γ) t (1 : ℝ) = 0 :=
        hg'.injective_mfderiv _ (h.trans (map_zero _).symm)
      rw [mfderiv_eq_fderiv, fderiv_comp t ((hTs s _ (hKO (hγ t).1)).differentiableAt (by simp))
        (hγs.differentiable (by simp) t)] at h'
      refine hv t (fderiv_apply_one_eq_deriv.symm.trans
        (hTd s _ (hγ t).1 (h'.trans (map_zero _).symm)))
  refine ⟨⟨D.numCurves, D.isArc, fun _ => c 1, htr 1⟩, i, hn, hi, hsimple 1, ?_, ?_⟩
  · refine .rel _ _ ⟨fun _ => c, ⟨fun j => hjoint.contMDiffOn, htr, fun j t _ => ?_⟩, rfl⟩
    rw [Subsingleton.elim j i]
    exact (h0 _ (hγ t).1).trans (hγ t).2
  · rw [← hγK, ← image_comp, ← image_comp]
    show c 1 '' paramDomain (D.isArc i) = _
    rw [hi]
    rfl

private lemma notMem_sphere_image {f : closedBall (0 : ℂ) 1 → S.carrier} (hi : D.isArc i = false)
    (hfe : f '' {z | ‖(z : ℂ)‖ = 1} = D.component i) :
    ∀ x ∈ f '' {z | ‖(z : ℂ)‖ = 1}, x ∉ S.marked := by
  rw [hfe, component_eq_range hi]
  rintro _ ⟨t, rfl⟩
  exact D.isTransverse.notMem_marked (by rw [hi]; trivial)

/-- A loop bounding a disc without marked points is isotopic to a loop that bounds one as well and
misses a given diagram. -/
theorem exists_isotopic_boundsDisc_zero_disjoint (hn : D.numCurves = 1) (hi : D.isArc i = false)
    (hD : D.BoundsDisc i 0) (A : CurveDiagram S) :
    ∃ D' : CurveDiagram S, D'.numCurves = 1 ∧ D.IsIsotopic D' ∧
      (∀ j, D'.isArc j = false ∧ D'.BoundsDisc j 0) ∧ Disjoint D'.image A.image := by
  obtain ⟨f, hf, hfe, hf0⟩ := hD
  have hm := S.marked.finite_toSet
  rw [ncard_eq_zero (hm.subset inter_subset_right)] at hf0
  have hfm : range f ⊆ (S.marked : Set S.carrier)ᶜ := by
    rw [range_disc_eq]
    exact union_subset (fun x hx hxm => (eq_empty_iff_forall_notMem.1 hf0) x ⟨hx, hxm⟩)
      (notMem_sphere_image hi hfe)
  obtain ⟨g, hg, -, hgC, hgm⟩ := exists_disc_param hi hf hfe hm.isClosed.isOpen_compl hfm
  obtain ⟨c, hcb, hcA⟩ := not_subset.1 fun hsub : ball (0 : ℂ) 1 ⊆ g ⁻¹' A.image => by
    have := interior_maximal hsub isOpen_ball (mem_ball_self one_pos)
    rwa [hg.interior_preimage_image A] at this
  obtain ⟨ρ, hρ, hρA⟩ := nhds_basis_closedBall.mem_iff.1
    ((isClosed_image.preimage hg.contMDiff.continuous).isOpen_compl.mem_nhds hcA)
  set σ := fun s : ℝ => Real.smoothTransition s
  have hrad : ∀ s, 0 < 1 - σ s + σ s * ρ := fun s => by
    rcases (Real.smoothTransition.le_one s).lt_or_eq with h | h
    · have := mul_nonneg (Real.smoothTransition.nonneg s) hρ.le
      simp only [σ]; linarith
    · simp [σ, h, hρ]
  set T : ℝ → ℂ → ℂ := fun s z => σ s • c + (1 - σ s + σ s * ρ) • z
  have hTinj : ∀ s, Injective (T s) := fun s a b h =>
    smul_right_injective ℂ (hrad s).ne' (add_left_cancel h)
  obtain ⟨D', i', hn', hi', hs', hiso, hC'⟩ := exists_isotopic_of_motion hn hi
    (fun s t h => exists_int_of_curve_eq hf hfe (by rw [hi]; trivial) (by rw [hi]; trivial) h)
    hg hg hgC.symm isOpen_univ (subset_univ _) (T := T)
    (by
      have hsm : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
      exact (((hsm.comp contDiff_fst).smul contDiff_const).add
        (((contDiff_const.sub (hsm.comp contDiff_fst)).add
          ((hsm.comp contDiff_fst).mul contDiff_const)).smul contDiff_snd)).contDiffOn)
    (fun s => (hTinj s).injOn)
    (fun s z _ => by
      rw [show fderiv ℝ (T s) z = (1 - σ s + σ s * ρ) • ContinuousLinearMap.id ℝ ℂ from
        (((hasFDerivAt_id z).const_smul (1 - σ s + σ s * ρ)).const_add (σ s • c)).fderiv]
      exact fun a b h => smul_right_injective ℂ (hrad s).ne' h)
    (fun z _ => by simp [T, σ])
    (fun s z _ => hgm (mem_range_self _))
  have hT1 : T 1 = fun z => c + ρ • z := funext fun z => by simp [T, σ]
  have : Subsingleton (Fin D'.numCurves) := Fin.subsingleton_iff_le_one.2 hn'.le
  refine ⟨D', hn', hiso, fun j => ?_, ?_⟩
  · rw [Subsingleton.elim j i']
    refine ⟨hi', fun z => g (T 1 z), ((hg.contMDiff.continuous.comp (by
      rw [hT1]; fun_prop)).isClosedEmbedding
        ((hg.injective.comp (hTinj 1)).comp Subtype.val_injective)).isEmbedding, ?_, ?_⟩
    · rw [hC', ← image_comp]
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z, sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz, rfl⟩
    · rw [ncard_eq_zero (hm.subset inter_subset_right)]
      refine eq_empty_iff_forall_notMem.2 ?_
      rintro _ ⟨⟨z, -, rfl⟩, hz⟩
      exact hgm (mem_range_self _) hz
  · rw [image_eq_component hn' i', hC', hT1]
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ hA
    refine hρA ?_ hA
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ.le,
      mem_sphere_zero_iff_norm.1 hz, mul_one]

/-- A linear map of the plane is joined through invertible ones to a multiple of an isometry. -/
lemma exists_linear_path (L : ℂ →L[ℝ] ℂ) (hL : Injective L) :
    ∃ (M : ℂ →L[ℝ] ℂ) (m c : ℝ), 0 < c ∧ 0 < m ∧ (∀ v, ‖M v‖ = m * ‖v‖) ∧
      ∀ σ ∈ Icc (0 : ℝ) 1, ∀ v, c * ‖v‖ ≤ ‖((1 - σ) • L + σ • M) v‖ := by
  set p : ℂ := (L 1 - Complex.I * L Complex.I) / 2 with hp
  set q : ℂ := (L 1 + Complex.I * L Complex.I) / 2 with hq
  have hdec : ∀ v : ℂ, L v = p * v + q * conj v := fun v => by
    conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • Complex.I by simp [Complex.re_add_im]]
    rw [map_add, map_smul, map_smul, hp, hq]
    apply Complex.ext <;> simp <;> ring
  have hne : ‖p‖ ≠ ‖q‖ := fun e => by
    obtain ⟨v, hv0, hv⟩ : ∃ v : ℂ, v ≠ 0 ∧ p * v + q * conj v = 0 := by
      rcases eq_or_ne p 0 with hp0 | hp0
      · exact ⟨1, one_ne_zero, by simp [hp0, show q = 0 by simpa [hp0] using e.symm]⟩
      · obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (-q / p) two_pos
        have hn : ‖v‖ ^ 2 = 1 := by
          rw [← norm_pow, hv, norm_div, norm_neg, ← e, div_self (norm_ne_zero_iff.2 hp0)]
        have hvc : v * conj v = 1 := by
          rw [Complex.mul_conj', ← Complex.ofReal_pow, hn, Complex.ofReal_one]
        have hv0 : v ≠ 0 := left_ne_zero_of_mul (hvc ▸ one_ne_zero)
        refine ⟨v, hv0, mul_left_cancel₀ hv0 ?_⟩
        rw [mul_zero, mul_add, show v * (p * v) = p * (-q / p) by rw [← hv]; ring,
          show v * (q * conj v) = q * (v * conj v) by ring, hvc, mul_div_cancel₀ _ hp0]
        ring
    exact hv0 (hL (((hdec v).trans hv).trans (map_zero L).symm))
  have key : ∀ a b : ℂ, ‖b‖ ≤ ‖a‖ → ∀ σ ∈ Icc (0 : ℝ) 1, ∀ v : ℂ,
      (‖a‖ - ‖b‖) * ‖v‖ ≤ ‖a * v + (1 - σ) • (b * conj v)‖ ∧
      (‖a‖ - ‖b‖) * ‖v‖ ≤ ‖(1 - σ) • (b * v) + a * conj v‖ := fun a b hab σ hσ v => by
    have hle : (1 - σ) * (‖b‖ * ‖v‖) ≤ ‖b‖ * ‖v‖ :=
      mul_le_of_le_one_left (by positivity) (by linarith [hσ.1])
    have h1 := norm_sub_le_norm_add (a * v) ((1 - σ) • (b * conj v))
    have h2 := norm_sub_le_norm_add (a * conj v) ((1 - σ) • (b * v))
    simp only [norm_smul, norm_mul, Complex.norm_conj,
      Real.norm_of_nonneg (show (0 : ℝ) ≤ 1 - σ by linarith [hσ.2])] at h1 h2
    rw [add_comm ((1 - σ) • (b * v))]
    constructor <;> nlinarith
  rcases hne.lt_or_gt with h | h
  · refine ⟨q • (Complex.conjCLE : ℂ →L[ℝ] ℂ), ‖q‖, ‖q‖ - ‖p‖, sub_pos.2 h,
      (norm_nonneg p).trans_lt h, fun v => by simp, fun σ hσ v => ?_⟩
    refine (key q p h.le σ hσ v).2.trans_eq (congrArg (‖·‖) ?_)
    simp [hdec, smul_add]
    ring
  · refine ⟨p • ContinuousLinearMap.id ℝ ℂ, ‖p‖, ‖p‖ - ‖q‖, sub_pos.2 h,
      (norm_nonneg q).trans_lt h, fun v => by simp, fun σ hσ v => ?_⟩
    refine (key p q h.le σ hσ v).1.trans_eq (congrArg (‖·‖) ?_)
    simp [hdec, smul_add]
    ring

/-- A loop bounding a disc with one puncture inside is isotopic to every small circle round it. -/
theorem exists_isotopic_puncture_circle (hn : D.numCurves = 1) (hi : D.isArc i = false)
    {f : closedBall (0 : ℂ) 1 → S.carrier} (hf : IsEmbedding f)
    (hfe : f '' {z | ‖(z : ℂ)‖ = 1} = D.component i) (Q : PunctureChart S)
    (hfQ : f '' {z | ‖(z : ℂ)‖ < 1} ∩ S.marked = {Q.toFun 0}) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo 0 ε₀, ∃ D' : CurveDiagram S, D'.numCurves = 1 ∧ D.IsIsotopic D' ∧
      (∀ j, D'.isArc j = false) ∧ D'.image = Q.toFun '' sphere 0 ε := by
  set J := Complex.orthonormalBasisOneI.repr
  set P : ℂ → S.carrier := Q.toFun ∘ J
  have hP : IsPlaneParam P :=
    ⟨Q.contMDiff.comp J.toContinuousLinearEquiv.contDiff.contMDiff, Q.injective.comp J.injective,
      fun z => by
        show Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) (Q.toFun ∘ J.toContinuousLinearEquiv) z)
        rw [mfderiv_comp z ((Q.contMDiff _).mdifferentiableAt (by simp))
          (J.toContinuousLinearEquiv.contDiff.contMDiff.mdifferentiableAt (one_ne_zero)),
          mfderiv_eq_fderiv]
        intro a b h
        have h' : fderiv ℝ J.toContinuousLinearEquiv z a =
            fderiv ℝ J.toContinuousLinearEquiv z b := Q.injective_mfderiv _ h
        rw [J.toContinuousLinearEquiv.fderiv] at h'
        exact J.injective h'⟩
  have hP0 : P 0 = Q.toFun 0 := congrArg Q.toFun (map_zero J)
  have hm := S.marked.finite_toSet
  have hfm : range f ⊆ ((S.marked : Set S.carrier) \ {Q.toFun 0})ᶜ := by
    rw [range_disc_eq]
    exact union_subset (fun x hx hxm => hxm.2 (hfQ.subset ⟨hx, hxm.1⟩))
      fun x hx hxm => notMem_sphere_image hi hfe x hx hxm.1
  obtain ⟨g, hg, hgD, hgC, hgm⟩ := exists_disc_param hi hf hfe hm.sdiff.isClosed.isOpen_compl hfm
  obtain ⟨hpf, hpm⟩ := hfQ.symm.subset (mem_singleton (Q.toFun 0))
  obtain ⟨a, ha, hga⟩ := hgD.symm.subset (image_subset_range _ _ hpf)
  have ha1 : ‖a‖ < 1 := by
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 ha) fun h => ?_
    have hmem : Q.toFun 0 ∈ f '' {z | ‖(z : ℂ)‖ = 1} :=
      hfe.symm.subset (hgC.subset ⟨a, mem_sphere_zero_iff_norm.2 h, hga⟩)
    exact Set.disjoint_left.1 (disjoint_openDisc_edge hf) hpf hmem
  have honly : ∀ z, g z ∈ S.marked → z = a := fun z hz => hg.injective (hga.symm ▸
    by_contra fun hne => hgm (mem_range_self z) ⟨hz, hne⟩)
  set w := invFun P ∘ g
  have hw0 : w a = 0 := by
    show invFun P (g a) = 0
    rw [hga, ← hP0]
    exact leftInverse_invFun hP.injective 0
  have hga' : P 0 = g a := hP0.trans hga.symm
  have hev : ∀ᶠ z in 𝓝 a, g z ∈ range P := hg.contMDiff.continuous.continuousAt.eventually_mem
    (hga' ▸ hP.range_mem_nhds 0)
  have hwe : ∀ z, g z ∈ range P → P (w z) = g z := fun z hz => invFun_eq hz
  have hwc : ContDiffAt ℝ ∞ w a := contMDiffAt_iff_contDiffAt.1
    (ContMDiffAt.comp a (hga' ▸ hP.contMDiffAt_invFun 0) (hg.contMDiff a))
  have hLi : Injective (fderiv ℝ w a) := by
    intro u v huv
    refine hg.injective_mfderiv a ?_
    have heq : g =ᶠ[𝓝 a] P ∘ w := hev.mono fun z hz => (hwe z hz).symm
    have hmd : mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) g a =
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) (P ∘ w) a := heq.mfderiv_eq
    rw [hmd, mfderiv_comp a ((hP.contMDiff _).mdifferentiableAt (by simp))
      (hwc.contMDiffAt.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    exact congrArg (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) P (w a)) huv
  obtain ⟨M, m, c, hc, hm0, hMn, hlow⟩ := exists_linear_path _ hLi
  have hgood : ∀ᶠ z in 𝓝 a, g z ∈ range P ∧ ContDiffAt ℝ ∞ w z ∧
      ‖fderiv ℝ w z - fderiv ℝ w a‖ ≤ c / 2 := by
    have hcd : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ w z := hev.mono fun z ⟨y, hy⟩ =>
      contMDiffAt_iff_contDiffAt.1
        (ContMDiffAt.comp z (hy ▸ hP.contMDiffAt_invFun y) (hg.contMDiff z))
    refine hev.and (hcd.and ?_)
    have hcont : ContinuousAt (fderiv ℝ w) a :=
      (hwc.fderiv_right (m := 0) (by simp)).continuousAt
    filter_upwards [hcont.preimage_mem_nhds (closedBall_mem_nhds _ (half_pos hc))] with z hz
    simpa [mem_closedBall, dist_eq_norm] using hz
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hgood
  refine ⟨m * r, mul_pos hm0 hr, fun ε hε => ?_⟩
  set δ := ε / m with hδ
  have hδ0 : 0 < δ := div_pos hε.1 hm0
  have hδr : δ < r := (div_lt_iff₀ hm0).2 (by linarith [hε.2])
  set σ := fun s : ℝ => Real.smoothTransition s
  have hσ : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hsm : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hrad : ∀ s, 0 < 1 - σ s + σ s * δ := fun s => by
    rcases (hσ s).2.lt_or_eq with h | h
    · have := mul_nonneg (hσ s).1 hδ0.le
      linarith
    · simp [h, hδ0]
  set T : ℝ → ℂ → ℂ := fun s z => σ s • a + (1 - σ s + σ s * δ) • z
  obtain ⟨D₁, i₁, hn₁, hi₁, hs₁, hiso₁, hC₁⟩ := exists_isotopic_of_motion hn hi
    (fun s t h => exists_int_of_curve_eq hf hfe (by rw [hi]; trivial) (by rw [hi]; trivial) h)
    hg hg hgC.symm isOpen_univ (subset_univ _) (T := T)
    (((hsm.comp contDiff_fst).smul contDiff_const).add
        (((contDiff_const.sub (hsm.comp contDiff_fst)).add
          ((hsm.comp contDiff_fst).mul contDiff_const)).smul contDiff_snd)).contDiffOn
    (fun s x _ y _ h => smul_right_injective ℂ (hrad s).ne' (add_left_cancel h))
    (fun s z _ => by
      rw [show fderiv ℝ (T s) z = (1 - σ s + σ s * δ) • ContinuousLinearMap.id ℝ ℂ from
        (((hasFDerivAt_id z).const_smul (1 - σ s + σ s * δ)).const_add (σ s • a)).fderiv]
      exact fun x y h => smul_right_injective ℂ (hrad s).ne' h)
    (fun z _ => by simp [T, σ])
    (fun s z hz hmz => by
      have h := congrArg (‖·‖) (eq_sub_of_add_eq' (honly _ hmz))
      have he : a - σ s • a = (1 - σ s) • a := by rw [sub_smul, one_smul]
      rw [he] at h
      simp only [norm_smul, mem_sphere_zero_iff_norm.1 hz, mul_one, Real.norm_of_nonneg (hrad s).le,
        Real.norm_of_nonneg (show 0 ≤ 1 - σ s by linarith [(hσ s).2])] at h
      rcases (hσ s).1.lt_or_eq with h0 | h0
      · nlinarith [mul_le_mul_of_nonneg_left ha1.le (sub_nonneg.2 (hσ s).2), mul_pos h0 hδ0]
      · rw [← h0] at h
        linarith)
  have hT1 : T 1 '' sphere 0 1 = (fun v => a + v) '' sphere 0 δ := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨δ • z, by simp [abs_of_pos hδ0, mem_sphere_zero_iff_norm.1 hz],
        by simp [T, σ]⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨δ⁻¹ • v, ?_, by simp only [T, σ, Real.smoothTransition.one, one_smul, sub_self,
        zero_add, one_mul, smul_inv_smul₀ hδ0.ne']⟩
      rw [mem_sphere_zero_iff_norm] at hv ⊢
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hδ0.le, hv, inv_mul_cancel₀ hδ0.ne']
  rw [hT1, ← image_comp] at hC₁
  set F : ℝ → ℂ → ℂ := fun s v => (1 - σ s) • w (a + v) + σ s • M v
  set A : ℝ → ℂ →L[ℝ] ℂ := fun s => (1 - σ s) • fderiv ℝ w a + σ s • M
  have hO : ∀ v ∈ ball (0 : ℂ) r, a + v ∈ ball a r := fun v hv => by simpa using hv
  have hFd : ∀ s, ∀ v ∈ ball (0 : ℂ) r,
      HasFDerivAt (F s) ((1 - σ s) • fderiv ℝ w (a + v) + σ s • M) v := fun s v hv =>
    (((hasFDerivAt_comp_add_left a).2
      ((hball _ (hO v hv)).2.1.differentiableAt (by simp)).hasFDerivAt).const_smul
        (1 - σ s)).add (M.hasFDerivAt.const_smul (σ s))
  have hdist : ∀ s, ∀ v ∈ ball (0 : ℂ) r,
      ‖((1 - σ s) • fderiv ℝ w (a + v) + σ s • M) - A s‖ ≤ c / 2 := fun s v hv => by
    rw [add_sub_add_right_eq_sub, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (show 0 ≤ 1 - σ s by linarith [(hσ s).2])]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hσ s).1])).trans
      (hball _ (hO v hv)).2.2
  have hanti : ∀ s, ∀ x ∈ ball (0 : ℂ) r, ∀ y ∈ ball (0 : ℂ) r,
      c / 2 * ‖y - x‖ ≤ ‖F s y - F s x‖ := fun s x hx y hy => by
    have h1 := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' (φ := A s)
      (fun v hv => (hFd s v hv).hasFDerivWithinAt) (hdist s) (convex_ball _ _) hx hy
    have h2 := hlow _ (hσ s) (y - x)
    have h3 := norm_le_norm_add_norm_sub' (A s (y - x)) (F s y - F s x)
    rw [norm_sub_rev (A s (y - x))] at h3
    linarith
  have hinjF : ∀ s, InjOn (F s) (ball 0 r) := fun s x hx y hy h => by
    have := hanti s x hx y hy
    rw [h, sub_self, norm_zero] at this
    exact (sub_eq_zero.1 (norm_le_zero_iff.1
      (nonpos_of_mul_nonpos_right this (half_pos hc)))).symm
  have hF0 : ∀ s, F s 0 = 0 := fun s => by simp [F, hw0]
  have hsub : sphere (0 : ℂ) δ ⊆ ball 0 r := sphere_subset_closedBall.trans
    (closedBall_subset_ball hδr)
  have hK : ∀ z ∈ (fun v => a + v) '' sphere (0 : ℂ) δ,
      z - a ∈ ball (0 : ℂ) r ∧ z ≠ a := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨by simpa using hsub hv, fun h => ?_⟩
    rw [show v = 0 by simpa using h] at hv
    simp at hv
    linarith
  obtain ⟨D₂, i₂, hn₂, hi₂, -, hiso₂, hC₂⟩ := exists_isotopic_of_motion hn₁ hi₁ hs₁
    hg hP (K := (fun v => a + v) '' sphere 0 δ) (O := ball a r) (by rw [hC₁, image_comp])
    isOpen_ball (fun z hz => by simpa [mem_ball, dist_eq_norm] using (hK z hz).1)
    (T := fun s z => F s (z - a))
    (fun p hp => by
      have h : ContDiffAt ℝ ∞ w (a + (p.2 - a)) := by
        rw [add_sub_cancel]
        exact (hball _ hp.2).2.1
      exact ((((contDiff_const.sub (hsm.comp contDiff_fst)).contDiffAt).smul
        (h.comp (f := fun p : ℝ × ℂ => a + (p.2 - a)) p
          (contDiff_const.add (contDiff_snd.sub contDiff_const)).contDiffAt)).add
        (((hsm.comp contDiff_fst).contDiffAt).smul
          (M.contDiff.comp (contDiff_snd.sub contDiff_const)).contDiffAt)).contDiffWithinAt)
    (fun s x hx y hy h => sub_left_injective (hinjF s (hK x hx).1 (hK y hy).1 h))
    (fun s z hz => by
      have hd := (hFd s _ (hK z hz).1).comp z ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const a)
      rw [ContinuousLinearMap.comp_id] at hd
      rw [show fderiv ℝ (fun z => F s (z - a)) z = _ from hd.fderiv]
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h1 := hlow _ (hσ s) v
      have h2 := (((1 - σ s) • fderiv ℝ w (a + (z - a)) + σ s • M) - A s).le_of_opNorm_le
        (hdist s _ (hK z hz).1) v
      rw [_root_.sub_apply, hv, zero_sub, norm_neg] at h2
      have h3 : ‖(A s) v‖ ≤ c / 2 * ‖v‖ := h2
      have h4 : c * ‖v‖ ≤ ‖(A s) v‖ := h1
      exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right
        (show c / 2 * ‖v‖ ≤ 0 by linarith) (half_pos hc)))
    (fun z hz => by
      have : z ∈ ball a r := by simpa [mem_ball, dist_eq_norm] using (hK z hz).1
      simpa [F, σ] using hwe z (hball z this).1)
    (fun s z hz hmz => (hK z hz).2 (sub_eq_zero.1 (hinjF s (hK z hz).1 (mem_ball_self hr)
      ((J.map_eq_zero_iff.1 (by_contra fun h => Q.notMem_marked h hmz)).trans (hF0 s).symm))))
  refine ⟨D₂, hn₂, hiso₁.trans _ _ _ hiso₂, fun j => ?_, ?_⟩
  · have : Subsingleton (Fin D₂.numCurves) := Fin.subsingleton_iff_le_one.2 hn₂.le
    rw [Subsingleton.elim j i₂, hi₂]
  rw [image_eq_component hn₂ i₂, hC₂, image_image, image_image]
  have hF1 : ∀ v, F 1 (a + v - a) = M v := fun v => by simp [F, σ]
  have hMi : Injective (M : ℂ →ₗ[ℝ] ℂ) := (injective_iff_map_eq_zero _).2 fun v hv => by
    have h := hMn v
    simp only [ContinuousLinearMap.coe_coe] at hv
    rw [hv, norm_zero] at h
    exact norm_eq_zero.1 ((mul_eq_zero.1 h.symm).resolve_left hm0.ne')
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨J (M v), ?_, by simp only [hF1]; rfl⟩
    rw [mem_sphere_zero_iff_norm, J.norm_map, hMn, mem_sphere_zero_iff_norm.1 hv, hδ,
      mul_div_cancel₀ _ hm0.ne']
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨v, hv⟩ := LinearMap.injective_iff_surjective.1 hMi (J.symm u)
    refine ⟨v, ?_, by
      simp only [hF1]; exact congrArg Q.toFun (by simp [show M v = J.symm u from hv])⟩
    rw [mem_sphere_zero_iff_norm, hδ, eq_div_iff hm0.ne', mul_comm, ← hMn,
      show M v = J.symm u from hv, J.symm.norm_map, mem_sphere_zero_iff_norm.1 hu]

end CurveDiagram

end Canon.MarkedSurface

end
