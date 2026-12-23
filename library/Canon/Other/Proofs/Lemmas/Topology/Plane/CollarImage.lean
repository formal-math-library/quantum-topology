import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Topology.Plane.BoundaryCollar
import Canon.Other.Proofs.Lemmas.Topology.Plane.JordanSchoenflies
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Images of collars

A biholomorphism of the disc onto a Jordan domain extends to a homeomorphism of the closures. It
follows that a collar of a boundary arc is open into the closed domain, up to the arc, and that the
inverse of a collar is continuous, and smooth off the arc.
-/

noncomputable section

open Complex Set Filter Metric Function
open scoped Topology ContDiff ComplexConjugate

namespace Canon

variable {U : Set ℂ}

/-- A Jordan domain in the form used for conformal maps: open, connected, bounded, with logarithms
of holomorphic functions without zeros, and with a Jordan curve as frontier. -/
structure IsJordanDomain (U : Set ℂ) : Prop where
  isOpen : IsOpen U
  isConnected : IsConnected U
  isBounded : Bornology.IsBounded U
  hasLogOn : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f U → (∀ z ∈ U, f z ≠ 0) → HasLogOn f U
  exists_curve : ∃ γ : Circle → ℂ, Continuous γ ∧ Injective γ ∧ frontier U = range γ

/-- A bounded domain with logarithms whose frontier is a Jordan curve is the interior of an
embedded closed disc, conformally on the open disc. -/
theorem IsJordanDomain.exists_conformal_closedBall (h : IsJordanDomain U) :
    ∃ F : ℂ → ℂ, ContinuousOn F (closedBall 0 1) ∧ InjOn F (closedBall 0 1) ∧
      DifferentiableOn ℂ F (ball 0 1) ∧
      (∃ g, DifferentiableOn ℂ g U ∧ MapsTo g U (ball 0 1) ∧ InvOn g F (ball 0 1) U) ∧
      F '' ball 0 1 = U ∧ F '' sphere 0 1 = frontier U ∧ F '' closedBall 0 1 = closure U := by
  obtain ⟨hU, hUc, hUb, hlog, γ, hγ, hinj, hfr⟩ := h
  obtain ⟨f, g, hf, hm, hg, hgm, hinv⟩ := exists_invOn_ball_of_hasLogOn hU hUc hUb hlog
  have hdisj : Disjoint U (range γ) := by
    rw [← hfr, hU.frontier_eq]
    exact disjoint_sdiff_right
  obtain ⟨F, hFc, hFi, hFe, hFS⟩ := exists_continuousOn_closedBall_extension hU
    hUc.isPreconnected hfr.subset hdisj hγ hinj hUb hf hm hg.continuousOn hgm hinv
  have himage : F '' ball 0 1 = U := by
    rw [hFe.image_eq]
    exact hm.image_subset.antisymm fun x hx ↦ ⟨g x, hgm hx, hinv.2 hx⟩
  have hclosed : F '' closedBall 0 1 = closure U := by
    refine subset_antisymm ?_ ?_
    · rw [← himage, ← closure_ball (0 : ℂ) one_ne_zero]
      exact hFc.mono (closure_ball (0 : ℂ) one_ne_zero).le |>.image_closure
    · rw [← himage]
      exact closure_minimal (image_mono ball_subset_closedBall)
        ((isCompact_closedBall _ _).image_of_continuousOn hFc).isClosed
  refine ⟨F, hFc, hFi, hf.congr hFe,
    ⟨g, hg, hgm, fun x hx => by rw [hFe hx, hinv.1 hx],
      fun x hx => by rw [hFe (hgm hx), hinv.2 hx]⟩, himage, ?_, hclosed⟩
  rw [hfr]
  refine hFS.image_subset.antisymm fun y hy => ?_
  obtain ⟨z, hz, rfl⟩ : y ∈ F '' closedBall 0 1 := hclosed ▸ frontier_subset_closure (hfr ▸ hy)
  refine ⟨z, ?_, rfl⟩
  rw [mem_sphere_zero_iff_norm]
  refine (mem_closedBall_zero_iff.1 hz).antisymm (not_lt.1 fun h => ?_)
  exact disjoint_left.1 hdisj (himage ▸ mem_image_of_mem F (mem_ball_zero_iff.2 h)) hy

/-- The bilinear rule for the determinant of two images under a real linear map. -/
lemma planeWedge_map {X : Type*} [AddCommGroup X] [Module ℝ X] {L : Type*} [FunLike L X ℂ]
    [LinearMapClass L ℝ X ℂ] (A : L) (e₁ e₂ : X) (a b c d : ℝ) :
    planeWedge (A (a • e₁ + b • e₂)) (A (c • e₁ + d • e₂)) =
      (a * d - b * c) * planeWedge (A e₁) (A e₂) := by
  simp only [planeWedge, map_add, map_smul, real_smul, map_mul, conj_ofReal, mul_im, mul_re, add_im,
    add_re, conj_re, conj_im, ofReal_re, ofReal_im]
  ring

namespace BoundaryCollar

variable (c : BoundaryCollar U)

/-- The differential of a collar off the arc is bijective. -/
lemma bijective_fderiv {p : ℝ × ℝ} (hp : p ∈ openStrip) :
    Bijective (fderiv ℝ c.toFun p) := by
  set A := fderiv ℝ c.toFun p
  have hi : Injective A := by
    refine (injective_iff_map_eq_zero A).2 fun v hv => ?_
    have hd := c.det_pos p hp
    have hv' : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by simp
    have h₁ := planeWedge_map A (1, 0) (0, 1) v.1 v.2 0 1
    have h₂ := planeWedge_map A (1, 0) (0, 1) 1 0 v.1 v.2
    rw [← hv', hv] at h₁ h₂
    simp only [planeWedge, map_zero, mul_zero, zero_mul, Complex.zero_im, mul_one, sub_zero,
      one_mul] at h₁ h₂
    exact Prod.ext ((mul_eq_zero.1 h₁.symm).resolve_right hd.ne')
      ((mul_eq_zero.1 h₂.symm).resolve_right hd.ne')
  have hf : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ ℂ := by
    rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex]
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (A : ℝ × ℝ →ₗ[ℝ] ℂ)) hf).1 hi⟩

/-- A collar is open on the open strip. -/
lemma isOpen_image {O : Set (ℝ × ℝ)} (hO : IsOpen O) : IsOpen (c '' (openStrip ∩ O)) := by
  set e := Complex.equivRealProdCLM
  have := isOpen_image_of_continuousOn_injOn (f := fun z => c (e z))
    ((isOpen_openStrip.inter hO).preimage e.continuous)
    ((c.continuousOn.mono (inter_subset_left.trans openStrip_subset_halfStrip)).comp
      e.continuous.continuousOn fun z hz => hz)
    (fun z hz z' hz' h => e.injective
      (c.injOn (openStrip_subset_halfStrip hz.1) (openStrip_subset_halfStrip hz'.1) h))
  rwa [← image_image c e, image_preimage_eq _ e.surjective] at this

/-- A relatively open piece of the half strip, arc included, has relatively open image: what the
collar leaves of the closed domain is compact. -/
theorem isCompact_closure_diff_image (h : IsJordanDomain U) {O : Set (ℝ × ℝ)}
    (hO : IsOpen O) : IsCompact (closure U \ c '' (halfStrip ∩ O)) := by
  obtain ⟨F, hFc, hFi, -, -, hFU, hFS, hFcl⟩ := h.exists_conformal_closedBall
  set G := invFunOn F (closedBall 0 1)
  have hGF : ∀ y ∈ closure U, G y ∈ closedBall (0 : ℂ) 1 ∧ F (G y) = y := fun y hy =>
    have he : ∃ z ∈ closedBall (0 : ℂ) 1, F z = y := hFcl.ge hy
    ⟨invFunOn_mem he, invFunOn_eq he⟩
  have hGc : ContinuousOn G (closure U) := by
    refine (continuousOn_iff_isClosed).2 fun C hC => ⟨F '' (closedBall 0 1 ∩ C),
      (((isCompact_closedBall 0 1).inter_right hC).image_of_continuousOn
        (hFc.mono inter_subset_left)).isClosed, ?_⟩
    ext y
    refine ⟨fun ⟨hy, hyU⟩ => ⟨⟨G y, ⟨(hGF y hyU).1, hy⟩, (hGF y hyU).2⟩, hyU⟩, ?_⟩
    rintro ⟨⟨z, ⟨hz, hzC⟩, rfl⟩, hyU⟩
    refine ⟨?_, hyU⟩
    show G (F z) ∈ C
    rwa [hFi (hGF _ hyU).1 hz (hGF _ hyU).2]
  have hball : ∀ y ∈ U, ‖G y‖ < 1 := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := hFU.ge hy
    rw [hFi (hGF _ (subset_closure hy)).1 (ball_subset_closedBall hz)
      (hGF _ (subset_closure hy)).2]
    exact mem_ball_zero_iff.1 hz
  have hsph : ∀ y ∈ frontier U, ‖G y‖ = 1 := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := hFS.ge hy
    rw [hFi (hGF _ (frontier_subset_closure hy)).1 (sphere_subset_closedBall hz)
      (hGF _ (frontier_subset_closure hy)).2]
    exact mem_sphere_zero_iff_norm.1 hz
  -- the collar in the disc, extended by inversion below the axis
  let e : ℝ × ℝ → ℂ := fun p => G (c p)
  have hec : ContinuousOn e halfStrip := hGc.comp c.continuousOn c.mapsTo_closure
  have hei : InjOn e halfStrip := fun p hp q hq h =>
    c.injOn hp hq (by rw [← (hGF _ (c.mapsTo_closure hp)).2,
      ← (hGF _ (c.mapsTo_closure hq)).2]; exact congrArg F h)
  have he1 : ∀ p ∈ halfStrip, ‖e p‖ ≤ 1 := fun p hp =>
    mem_closedBall_zero_iff.1 (hGF _ (c.mapsTo_closure hp)).1
  have he_lt : ∀ p ∈ openStrip, ‖e p‖ < 1 := fun p hp => hball _ (c.mapsTo hp)
  let P : Set (ℝ × ℝ) := {p | p ∈ halfStrip ∧ e p ≠ 0}
  let m : ℂ → ℝ × ℝ := fun z => (z.re, |z.im|)
  have hm : Continuous m := continuous_re.prodMk (continuous_abs.comp continuous_im)
  let O' : Set ℂ := {z | m z ∈ P ∧ m z ∈ O}
  let refl : ℂ → ℂ := fun w => (conj w)⁻¹
  let d : ℂ → ℂ := fun z => if 0 ≤ z.im then e (m z) else refl (e (m z))
  have hO' : IsOpen O' := by
    have h₁ : IsOpen {z : ℂ | |z.im| < 1} :=
      isOpen_lt (continuous_abs.comp continuous_im) continuous_const
    have hem : ContinuousOn (fun z => e (m z)) {z : ℂ | |z.im| < 1} :=
      hec.comp hm.continuousOn fun z hz => ⟨abs_nonneg _, hz⟩
    have : O' = {z : ℂ | |z.im| < 1} ∩ (fun z => e (m z)) ⁻¹' {0}ᶜ ∩ m ⁻¹' O := by
      ext z
      constructor
      · rintro ⟨⟨h, h'⟩, h''⟩
        exact ⟨⟨h.2, h'⟩, h''⟩
      · rintro ⟨⟨h, h'⟩, h''⟩
        exact ⟨⟨⟨abs_nonneg _, h⟩, h'⟩, h''⟩
    rw [this]
    exact (hem.isOpen_inter_preimage h₁ isOpen_compl_singleton).inter (hO.preimage hm)
  have hzero : ∀ z ∈ O', z.im = 0 → refl (e (m z)) = e (m z) := fun z hz h => by
    have : ‖e (m z)‖ = 1 := by
      refine hsph _ ?_
      simp only [m, h, abs_zero]
      exact c.base_mem_frontier _
    show (conj (e (m z)))⁻¹ = _
    rw [← Complex.inv_eq_conj this, inv_inv]
  have hdc : ContinuousOn d O' := by
    refine ContinuousOn.if ?_ ?_ ?_
    · rintro z ⟨hz, hfr'⟩
      have : z.im = 0 := by
        have := frontier_le_subset_eq continuous_const continuous_im hfr'
        exact (this : (0 : ℝ) = z.im).symm
      exact (hzero z hz this).symm
    · exact hec.comp hm.continuousOn fun z hz => hz.1.1.1
    · refine (continuous_conj.comp_continuousOn (hec.comp hm.continuousOn
        fun z hz => hz.1.1.1)).inv₀ fun z hz h => hz.1.1.2 ?_
      simpa using h
  have hdi : InjOn d O' := by
    have habs : ∀ z : ℂ, 0 ≤ z.im → m z = (z.re, z.im) := fun z h => by simp [m, abs_of_nonneg h]
    have hneg : ∀ z : ℂ, z.im < 0 → m z = (z.re, -z.im) := fun z h => by simp [m, abs_of_neg h]
    have key : ∀ z ∈ O', ∀ z' ∈ O', 0 ≤ z.im → z'.im < 0 → d z ≠ d z' := by
      intro z hz z' hz' h h' heq
      simp only [d, if_pos h, if_neg (not_le.2 h')] at heq
      have hlt : ‖e (m z')‖ < 1 := he_lt _ (by
        rw [hneg z' h']
        exact ⟨neg_pos.2 h', by simpa [m, abs_of_neg h'] using hz'.1.1.2⟩)
      have hle := he1 _ hz.1.1
      rw [heq, norm_inv, Complex.norm_conj, inv_le_one_iff₀] at hle
      exact hle.elim (fun h => hz'.1.2 (norm_le_zero_iff.1 h)) fun h => absurd hlt (not_lt.2 h)
    intro z hz z' hz' heq
    rcases le_or_gt 0 z.im with h | h <;> rcases le_or_gt 0 z'.im with h' | h'
    · simp only [d, if_pos h, if_pos h'] at heq
      have := hei hz.1.1 hz'.1.1 heq
      rw [habs z h, habs z' h'] at this
      exact Complex.ext (Prod.mk.inj this).1 (Prod.mk.inj this).2
    · exact absurd heq (key z hz z' hz' h h')
    · exact absurd heq.symm (key z' hz' z hz h' h)
    · simp only [d, if_neg (not_le.2 h), if_neg (not_le.2 h'), refl, inv_inj,
        (RingHom.injective _).eq_iff] at heq
      have := hei hz.1.1 hz'.1.1 heq
      rw [hneg z h, hneg z' h'] at this
      exact Complex.ext (Prod.mk.inj this).1 (neg_inj.1 (Prod.mk.inj this).2)
  have hW := isOpen_image_of_continuousOn_injOn hO' hdc hdi
  have hWeq : d '' O' ∩ closedBall 0 1 = e '' (P ∩ O) := by
    ext w
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hw⟩
      refine ⟨m z, ⟨hz.1, hz.2⟩, ?_⟩
      by_cases h : 0 ≤ z.im
      · simp only [d, if_pos h]
      · rw [mem_closedBall_zero_iff] at hw
        simp only [d, if_neg h, refl, norm_inv, Complex.norm_conj] at hw ⊢
        rw [inv_le_one_iff₀] at hw
        have h₀ : 0 < |z.im| := abs_pos.2 fun h₀ => h h₀.ge
        have hlt : ‖e (m z)‖ < 1 := he_lt _ ⟨h₀, hz.1.1.2⟩
        exact absurd hw (not_or.2 ⟨fun h' => hz.1.2 (norm_le_zero_iff.1 h'), not_le.2 hlt⟩)
    · rintro ⟨p, ⟨hp, hpO⟩, rfl⟩
      refine ⟨⟨⟨p.1, p.2⟩, ?_, ?_⟩, mem_closedBall_zero_iff.2 (he1 p hp.1)⟩
      · refine ⟨?_, ?_⟩ <;> simp only [m, abs_of_nonneg hp.1.1] <;> assumption
      · simp only [d, m, if_pos hp.1.1, abs_of_nonneg hp.1.1]
  have hP : IsCompact (closure U \ c '' (P ∩ O)) := by
    have : closure U \ c '' (P ∩ O) = F '' (closedBall 0 1 \ d '' O') := by
      rw [show closedBall (0 : ℂ) 1 \ d '' O' = closedBall 0 1 \ e '' (P ∩ O) by
        rw [← hWeq, sdiff_inter_self_eq_sdiff], hFi.image_sdiff_subset ?_, hFcl, ← image_comp]
      · congr 1
        exact image_congr fun p hp => ((hGF _ (c.mapsTo_closure hp.1.1)).2).symm
      · rintro _ ⟨p, hp, rfl⟩
        exact (hGF _ (c.mapsTo_closure hp.1.1)).1
    rw [this]
    exact ((isCompact_closedBall 0 1).diff hW).image_of_continuousOn (hFc.mono sdiff_subset)
  have hsplit : halfStrip ∩ O = P ∩ O ∪ openStrip ∩ O := by
    ext p
    refine ⟨fun ⟨hp, hpO⟩ => ?_, ?_⟩
    · rcases hp.1.eq_or_lt with h | h
      · refine .inl ⟨⟨hp, fun h0 => ?_⟩, hpO⟩
        have : ‖e p‖ = 1 := hsph _ (by
          rw [show p = (p.1, (0 : ℝ)) from Prod.ext rfl h.symm]
          exact c.base_mem_frontier _)
        simp [h0] at this
      · exact .inr ⟨⟨h, hp.2⟩, hpO⟩
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      exacts [⟨h.1, h'⟩, ⟨openStrip_subset_halfStrip h, h'⟩]
  rw [hsplit, image_union, ← Set.sdiff_sdiff]
  exact hP.diff (c.isOpen_image hO)

/-- The inverse of a collar. -/
def inv : ℂ → ℝ × ℝ := invFunOn c halfStrip

/-- The inverse undoes the collar on the half strip. -/
lemma inv_apply {p : ℝ × ℝ} (hp : p ∈ halfStrip) : c.inv (c p) = p :=
  c.injOn.leftInvOn_invFunOn hp

/-- The inverse of a collar has values in the half strip on its image. -/
lemma inv_mem {z : ℂ} (hz : z ∈ c '' halfStrip) : c.inv z ∈ halfStrip :=
  invFunOn_mem hz

/-- The collar undoes its inverse on its image. -/
lemma apply_inv {z : ℂ} (hz : z ∈ c '' halfStrip) : c (c.inv z) = z :=
  invFunOn_eq hz

/-- The inverse of a collar is continuous, arc included. -/
lemma continuousOn_inv (h : IsJordanDomain U) :
    ContinuousOn c.inv (c '' halfStrip) := by
  refine continuousOn_iff'.2 fun O hO => ⟨(closure U \ c '' (halfStrip ∩ O))ᶜ,
    (c.isCompact_closure_diff_image h hO).isClosed.isOpen_compl, ?_⟩
  ext z
  constructor
  · rintro ⟨hz, hzi⟩
    exact ⟨fun h => h.2 ⟨c.inv z, ⟨c.inv_mem hzi, hz⟩, c.apply_inv hzi⟩, hzi⟩
  · rintro ⟨hz, hzi⟩
    refine ⟨?_, hzi⟩
    obtain ⟨p, hp, rfl⟩ : z ∈ c '' (halfStrip ∩ O) := by_contra fun h => hz ⟨by
      obtain ⟨p, hp, rfl⟩ := hzi
      exact c.mapsTo_closure hp, h⟩
    show c.inv (c p) ∈ O
    rw [c.inv_apply hp.1]
    exact hp.2

/-- The inverse of a collar is smooth off the arc. -/
lemma contDiffAt_inv {p : ℝ × ℝ} (hp : p ∈ openStrip) : ContDiffAt ℝ ∞ c.inv (c p) := by
  have hs : ContDiffAt ℝ ∞ c.toFun p := c.contDiffOn.contDiffAt (isOpen_openStrip.mem_nhds hp)
  obtain ⟨A, hA⟩ : ∃ A : (ℝ × ℝ) ≃L[ℝ] ℂ,
      (A : ℝ × ℝ →L[ℝ] ℂ) = fderiv ℝ c.toFun p :=
    ⟨(LinearEquiv.ofBijective (fderiv ℝ c.toFun p : ℝ × ℝ →ₗ[ℝ] ℂ)
      (c.bijective_fderiv hp)).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun v => rfl⟩
  have hd : HasFDerivAt c.toFun (A : ℝ × ℝ →L[ℝ] ℂ) p :=
    hA.symm ▸ (hs.differentiableAt (by simp)).hasFDerivAt
  refine (hs.to_localInverse hd (by simp)).congr_of_eventuallyEq ?_
  have hnear := (hs.hasStrictFDerivAt' hd (by simp)).eventually_right_inverse
  have hmem : ∀ᶠ z in 𝓝 (c p), hs.localInverse hd (by simp) z ∈ openStrip := by
    have hcont := (hs.to_localInverse hd (by simp : (∞ : WithTop ℕ∞) ≠ 0)).continuousAt
    refine hcont.eventually_mem ?_
    rw [hs.localInverse_apply_image hd (by simp)]
    exact isOpen_openStrip.mem_nhds hp
  filter_upwards [hnear, hmem] with z hz hzm
  nth_rewrite 1 [← hz]
  exact c.inv_apply (openStrip_subset_halfStrip hzm)

end BoundaryCollar

end Canon

end
