/-
Filling in punctures of a pseudo-Anosov map which have two or more prongs.
-/
import Canon.Surface.NielsenThurstonTypes.Proofs.Closed.FillingChart
import Canon.Surface.NielsenThurstonTypes.Proofs.Closed.Puncture
import Canon.Surface.PseudoAnosovClass

/-!
# Filling punctures

Let a pseudo-Anosov map of the surface less a finite invariant set have at each point of the set
some number `p ≥ 2` of prongs.  The points with two prongs become regular points and the others
singular points of the surface with the set filled in, and the extended map stretches the pair
of foliations by the same factor.

## Main results

* `Surface.exists_isTwoProngChart_image`: two prongs are carried to two prongs.
* `Surface.isPseudoAnosovMap_of_restrict`: the filled map is pseudo-Anosov.
* `Surface.isPseudoAnosovClass_of_restrict`: the same for mapping classes.
-/

open Complex Filter Set Topology TopologicalSpace
open scoped Manifold

noncomputable section

namespace Surface

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}
  {U : Opens S} {F : TransverseMeasuredFoliations fun x : U => ι x}

omit [TopologicalSpace Sbar] in
/-- A homeomorphism which extends one of an open subset preserves the complement. -/
theorem apply_mem_iff_of_restrict {ψ : S ≃ₜ S} {ψ' : U ≃ₜ U}
    (hψ : ∀ x : U, (ψ' x : S) = ψ x) (x : S) : ψ x ∈ U ↔ x ∈ U := by
  constructor
  · intro hx
    have h := hψ (ψ'.symm ⟨ψ x, hx⟩)
    rw [ψ'.apply_symm_apply] at h
    rw [ψ.injective h]
    exact (ψ'.symm ⟨ψ x, hx⟩).2
  · intro hx
    rw [← hψ ⟨x, hx⟩]
    exact (ψ' ⟨x, hx⟩).2

variable [Nonempty U]

/-- In the filled atlas a stretched map reads as `z ↦ (± c x, ± y / c) + b` near the old
points. -/
theorem exists_diagMap_of_mem_fillingCharts {ψ : S ≃ₜ S} {ψ' : U ≃ₜ U}
    (hψ : ∀ x : U, (ψ' x : S) = ψ x) {c : ℝ} (hF : F.IsStretchedBy ψ' c)
    {C C' : OpenPartialHomeomorph S ℂ} (hC : C ∈ fillingCharts F) (hC' : C' ∈ fillingCharts F)
    {x : U} (hx : (x : S) ∈ C.source) (hx' : ψ x ∈ C'.source) :
    ∃ (σ τ : ℤˣ) (b : ℂ), ∀ᶠ w : U in 𝓝 x,
      C' (ψ w) = diagMap ((σ : ℤ) * c) ((τ : ℤ) * c⁻¹) (C w) + b := by
  rw [← hψ x] at hx'
  obtain ⟨E, hE, hxE⟩ := F.exists_chart x (notMem_singular_of_mem_fillingCharts hC hx)
  obtain ⟨E', hE', hxE'⟩ := F.exists_chart (ψ' x) (notMem_singular_of_mem_fillingCharts hC' hx')
  obtain ⟨s, d, h⟩ := exists_sign_of_mem_fillingCharts hC hx hE hxE
  obtain ⟨s', d', h'⟩ := exists_sign_of_mem_fillingCharts hC' hx' hE' hxE'
  obtain ⟨σ, τ, a, b, hst⟩ := hF.2 E hE E' hE' x hxE hxE'
  refine ⟨s' * σ * s, s' * τ * s,
    ((s' : ℤ) : ℂ) * (⟨a, b⟩ - diagMap ((σ : ℤ) * c) ((τ : ℤ) * c⁻¹) (((s : ℤ) : ℂ) * d)) + d',
    ((h.and (ψ'.continuous.continuousAt.eventually h')).and hst).mono ?_⟩
  rintro w ⟨⟨hw, hw'⟩, hre, him⟩
  rw [← hψ w, hw', hw]
  apply Complex.ext <;>
    rcases Int.units_eq_one_or s with rfl | rfl <;>
    rcases Int.units_eq_one_or s' with rfl | rfl <;>
    · simp [re_diagMap, im_diagMap, hre, him]
      ring

/-- The image of a removed point with two prongs has two prongs. -/
theorem exists_isTwoProngChart_image {ψ : S ≃ₜ S} {ψ' : U ≃ₜ U}
    (hψ : ∀ x : U, (ψ' x : S) = ψ x) {c : ℝ} (hc : c ≠ 0) (hF : F.IsStretchedBy ψ' c) {q : S}
    {C : OpenPartialHomeomorph S ℂ} (hC : IsTwoProngChart F q C) :
    ∃ C', IsTwoProngChart F (ψ q) C' := by
  have hCm : C ∈ fillingCharts F := Or.inr ⟨q, hC⟩
  obtain ⟨hqU, hqs, hC0, hreg, -⟩ := hC
  obtain ⟨r, hr, hball⟩ :=
    Metric.mem_nhds_iff.1 (C.open_target.mem_nhds (hC0 ▸ C.map_source hqs))
  -- the sign of the map at a point of the punctured disc
  let Good : ℤˣ → ℂ → Prop := fun δ z => ∃ e ∈ F.charts, ψ (C.symm z) ∈ (liftChart e).source ∧
    ∃ (σ : ℤˣ) (b : ℂ), ∀ᶠ v in 𝓝 z, liftChart e (ψ (C.symm v)) =
      diagMap ((σ : ℤ) * c) ((σ : ℤ) * (δ : ℤ) * c⁻¹) v + b
  have hpt : ∀ z ∈ Metric.ball (0 : ℂ) r \ {0}, ∃ hU : C.symm z ∈ U,
      (⟨C.symm z, hU⟩ : U) ∉ F.singular := fun z hz => by
    refine hreg _ (C.map_target (hball hz.1)) fun he => hz.2 ?_
    rw [mem_singleton_iff, ← hC0, ← he, C.right_inv (hball hz.1)]
  have hexists : ∀ z ∈ Metric.ball (0 : ℂ) r \ {0}, ∃ δ, Good δ z := by
    intro z hz
    obtain ⟨hU, hsing⟩ := hpt z hz
    have hsing' : ψ' ⟨_, hU⟩ ∉ F.singular := fun h => hsing (by
      rwa [← hF.1, ψ'.injective.mem_set_image] at h)
    obtain ⟨e, he, hze⟩ := F.exists_chart _ hsing'
    have hze' : ψ (C.symm z) ∈ (liftChart e).source := by
      rw [show C.symm z = ((⟨_, hU⟩ : U) : S) from rfl, ← hψ]
      exact (coe_mem_liftChart_source e _).2 hze
    obtain ⟨σ, τ, b, h⟩ := exists_diagMap_of_mem_fillingCharts hψ hF hCm (C' := liftChart e)
      (Or.inl ⟨e, he, rfl⟩) (x := ⟨_, hU⟩) (C.map_target (hball hz.1)) hze'
    refine ⟨σ * τ, e, he, hze', σ, b, ?_⟩
    have h' : ∀ᶠ w in 𝓝 (C.symm z), liftChart e (ψ w) =
        diagMap ((σ : ℤ) * c) ((τ : ℤ) * c⁻¹) (C w) + b :=
      eventually_val_iff (p := fun w => liftChart e (ψ w) =
        diagMap ((σ : ℤ) * c) ((τ : ℤ) * c⁻¹) (C w) + b) |>.1 h
    filter_upwards [(C.continuousAt_symm (hball hz.1)).eventually h',
      C.open_target.mem_nhds (hball hz.1)] with v hv hvt
    rw [hv, C.right_inv hvt]
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  have huniq : ∀ (δ δ' : ℤˣ) (z : ℂ), z ∈ Metric.ball (0 : ℂ) r \ {0} → Good δ z → Good δ' z →
      δ = δ' := by
    rintro δ δ' z hz ⟨e, he, hze, σ, b, h⟩ ⟨e', he', hze', σ', b', h'⟩
    obtain ⟨s, d, hs⟩ := compatible_fillingCharts (F := F) (Or.inl ⟨e, he, rfl⟩)
      (Or.inl ⟨e', he', rfl⟩) ⟨hze, hze'⟩
    have hcont : ContinuousAt (fun v => ψ (C.symm v)) z :=
      ψ.continuous.continuousAt.comp (C.continuousAt_symm (hball hz.1))
    have hev : ∀ᶠ v in 𝓝 z, diagMap ((σ' : ℤ) * c) ((σ' : ℤ) * (δ' : ℤ) * c⁻¹) v + b' =
        diagMap ((s : ℤ) * ((σ : ℤ) * c)) ((s : ℤ) * ((σ : ℤ) * (δ : ℤ) * c⁻¹)) v +
          (((s : ℤ) : ℂ) * b + d) := by
      filter_upwards [h, h', hcont.eventually hs] with v hv hv' hvs
      rw [← hv', hvs, hv]
      apply Complex.ext <;> simp [re_diagMap, im_diagMap] <;> ring
    have hL := (eq_of_eventually_affine hev).1
    have h1 := congrArg (fun L : ℂ →L[ℝ] ℂ => (L 1).re) hL
    have h2 := congrArg (fun L : ℂ →L[ℝ] ℂ => (L I).im) hL
    simp only [re_diagMap, im_diagMap, one_re, I_im, mul_one] at h1 h2
    have h1' : ((σ' : ℤ) : ℝ) = (s : ℤ) * (σ : ℤ) := mul_right_cancel₀ hc (by rw [h1]; ring)
    have h2' : ((σ' : ℤ) : ℝ) * (δ' : ℤ) = (s : ℤ) * ((σ : ℤ) * (δ : ℤ)) :=
      mul_right_cancel₀ (inv_ne_zero hc) (by rw [h2]; ring)
    have hne : ((s : ℤ) : ℝ) * (σ : ℤ) ≠ 0 := by
      rcases Int.units_eq_one_or s with rfl | rfl <;>
        rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
    rw [h1', ← mul_assoc] at h2'
    exact Units.ext (Int.cast_injective (mul_left_cancel₀ hne h2').symm)
  have hstable : ∀ δ, ∀ z ∈ Metric.ball (0 : ℂ) r \ {0}, Good δ z →
      ∀ᶠ v in 𝓝 z, Good δ v := by
    rintro δ z hz ⟨e, he, hze, σ, b, h⟩
    have hcont : ContinuousAt (fun v => ψ (C.symm v)) z :=
      ψ.continuous.continuousAt.comp (C.continuousAt_symm (hball hz.1))
    filter_upwards [h.eventually_nhds,
      hcont.preimage_mem_nhds ((liftChart e).open_source.mem_nhds hze)] with v hv hvs
    exact ⟨e, he, hvs, σ, b, hv⟩
  have hne : ((r / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r \ {0} := by
    refine ⟨?_, by simp [hr.ne']⟩
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  obtain ⟨δ, hδ⟩ := hexists _ hne
  have hall : ∀ z ∈ Metric.ball (0 : ℂ) r \ {0}, Good δ z := fun z hz =>
    ((isPreconnected_ball_sdiff_zero r).induction₂ (fun u v => ∀ δ, Good δ u ↔ Good δ v)
      (fun u hu => by
        obtain ⟨δ₀, h₀⟩ := hexists u hu
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hstable δ₀ u hu h₀)]
          with v hv hv₀ δ'
        exact ⟨fun h' => huniq _ _ u hu h₀ h' ▸ hv₀, fun h' => huniq _ _ v hv hv₀ h' ▸ h₀⟩)
      (fun u v w _ _ _ h₁ h₂ δ' => (h₁ δ').trans (h₂ δ'))
      (fun u v _ _ h₁ δ' => (h₁ δ').symm) hne hz δ).1 hδ
  -- the coordinate at the image
  have hδ0 : ((δ : ℤ) : ℝ) * c⁻¹ ≠ 0 :=
    mul_ne_zero (by rcases Int.units_eq_one_or δ with rfl | rfl <;> simp) (inv_ne_zero hc)
  let C₀ := C.restrOpen (C.source ∩ C ⁻¹' Metric.ball 0 r)
    (C.isOpen_inter_preimage Metric.isOpen_ball)
  let C' := (ψ.symm.toOpenPartialHomeomorph.trans C₀).transHomeomorph
    (diagHomeomorph c ((δ : ℤ) * c⁻¹) hc hδ0)
  have hsource : ∀ x, x ∈ C'.source ↔ ψ.symm x ∈ C.source ∧ C (ψ.symm x) ∈ Metric.ball 0 r :=
    fun x => by simp [C', C₀]
  have happly : ∀ x, C' x = diagMap c ((δ : ℤ) * c⁻¹) (C (ψ.symm x)) := fun x => rfl
  refine ⟨C', fun h => hqU ((apply_mem_iff_of_restrict hψ q).1 h), (hsource _).2 ?_, ?_,
    fun x hx hxq => ?_, fun e he x hxe hx => ?_⟩
  · rw [ψ.symm_apply_apply, hC0]
    exact ⟨hqs, Metric.mem_ball_self hr⟩
  · rw [happly, ψ.symm_apply_apply, hC0, map_zero]
  · obtain ⟨hU, hsing⟩ := hreg _ ((hsource x).1 hx).1 fun h => hxq (by rw [← h, ψ.apply_symm_apply])
    have hxU : x ∈ U := by
      rw [← ψ.apply_symm_apply x, apply_mem_iff_of_restrict hψ]
      exact hU
    refine ⟨hxU, fun h => hsing ?_⟩
    rw [← hF.1] at h
    obtain ⟨y, hy, hyx⟩ := h
    have hy' : ψ.symm x = y := by
      rw [ψ.symm_apply_eq, ← hψ, hyx]
    rwa [show (⟨ψ.symm x, hU⟩ : U) = y from Subtype.ext hy']
  · obtain ⟨hys, hyb⟩ := (hsource _).1 hx
    set z := C (ψ.symm x)
    have hz0 : z ≠ 0 := fun h => by
      have hyq : ψ.symm x = q := C.injOn hys hqs (h.trans hC0.symm)
      exact hqU ((apply_mem_iff_of_restrict hψ q).1 (by
        rw [← hyq, ψ.apply_symm_apply]
        exact x.2))
    obtain ⟨e', he', hze', σ, b, hgood⟩ := hall z ⟨hyb, hz0⟩
    have hzx : C.symm z = ψ.symm x := C.left_inv hys
    rw [hzx, ψ.apply_symm_apply] at hze'
    obtain ⟨s, d, hs⟩ := compatible_fillingCharts (F := F) (Or.inl ⟨e', he', rfl⟩)
      (Or.inl ⟨e, he, rfl⟩) ⟨hze', (coe_mem_liftChart_source e x).2 hxe⟩
    have h1 : ∀ᶠ w in 𝓝 (x : S), liftChart e' (ψ (C.symm (C (ψ.symm w)))) =
        diagMap ((σ : ℤ) * c) ((σ : ℤ) * (δ : ℤ) * c⁻¹) (C (ψ.symm w)) + b :=
      ((C.continuousAt hys).comp ψ.symm.continuous.continuousAt).eventually hgood
    have h2 : ∀ᶠ w in 𝓝 (x : S), C.symm (C (ψ.symm w)) = ψ.symm w :=
      ψ.symm.continuous.continuousAt.eventually
        ((C.open_source.mem_nhds hys : C.source ∈ _) |> fun h =>
          Filter.eventually_of_mem h fun y hy => C.left_inv hy)
    have h3 : ∀ᶠ w in 𝓝 (x : S), liftChart e w =
        ((s : ℤ) : ℂ) * ((σ : ℤ) : ℂ) * C' w + (((s : ℤ) : ℂ) * b + d) := by
      filter_upwards [hs, h1, h2] with w hw hw1 hw2
      rw [hw2, ψ.apply_symm_apply] at hw1
      rw [hw, hw1, happly]
      apply Complex.ext <;> simp [re_diagMap, im_diagMap] <;> ring
    refine ⟨((s : ℤ) : ℂ) * b + d, ?_⟩
    refine (eventually_val_iff (p := fun w => liftChart e w =
      ((s : ℤ) : ℂ) * ((σ : ℤ) : ℂ) * C' w + (((s : ℤ) : ℂ) * b + d)) |>.2 h3).mono fun w hw => ?_
    rw [← liftChart_apply e w, hw]
    rcases Int.units_eq_one_or s with rfl | rfl <;>
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp

omit [Nonempty U] in
/-- **Filling punctures.** A map which is pseudo-Anosov off a finite invariant set, with at least
two prongs at each point of the set, is pseudo-Anosov. -/
theorem isPseudoAnosovMap_of_restrict (hι : IsPuncturedSurface ι g n)
    (hfin : (U : Set S)ᶜ.Finite) (ψ : S ≃ₜ S) (ψ' : U ≃ₜ U) (hψ : ∀ x : U, (ψ' x : S) = ψ x)
    {c : ℝ} (hc : 1 < c) (F : TransverseMeasuredFoliations fun x : U => ι x)
    (hF : F.IsStretchedBy ψ' c)
    (hp : ∀ q : S, q ∉ U → ∃ (p : ℕ) (h : OpenPartialHomeomorph Sbar ℂ), 2 ≤ p ∧
      ι q ∈ h.source ∧ h (ι q) = 0 ∧ ∀ e ∈ F.charts, ∀ x ∈ e.source, ι x ∈ h.source →
        ∃ a : ℂ, ∀ᶠ w : U in 𝓝 x, (e w - a) ^ 2 = h (ι w) ^ p) :
    IsPseudoAnosovMap ι ψ := by
  have := (hι.comp_val hfin).isOfType.connectedSpace
  have hne : Nonempty U := ConnectedSpace.toNonempty
  have : Nonempty S := ⟨hne.some⟩
  have := hι.isOfType.t2Space
  have := F.t2Space
  set T : Set S := {q | ∃ C, IsTwoProngChart F q C}
  have hT : T ⊆ (U : Set S)ᶜ := fun q ⟨C, hC⟩ => hC.1
  set sing : Set S := Subtype.val '' F.singular ∪ ((U : Set S)ᶜ \ T)
  -- a removed point without two prongs has three or more
  have hthree : ∀ q ∈ (U : Set S)ᶜ \ T, ∀ (p : ℕ) (h : OpenPartialHomeomorph Sbar ℂ), 2 ≤ p →
      ι q ∈ h.source → h (ι q) = 0 → (∀ e ∈ F.charts, ∀ x ∈ e.source, ι x ∈ h.source →
        ∃ a : ℂ, ∀ᶠ w : U in 𝓝 x, (e w - a) ^ 2 = h (ι w) ^ p) → 3 ≤ p := by
    rintro q ⟨hqU, hqT⟩ p h hp2 hqs h0 hrel
    by_contra hp3
    obtain rfl : p = 2 := by omega
    have hΩ : IsOpen (((U : Set S)ᶜ \ {q}) ∪ Subtype.val '' F.singular)ᶜ :=
      ((hfin.subset sdiff_subset).union (F.finite_singular.image _)).isClosed.isOpen_compl
    refine hqT ⟨((hι.2.1.toOpenPartialHomeomorph ι).trans h).restrOpen _ hΩ, hqU, ?_, ?_,
      fun x hx hxq => ?_, fun e he x hxe hx => ?_⟩
    · refine ⟨⟨mem_univ q, hqs⟩, ?_⟩
      rintro (⟨-, hne⟩ | ⟨y, -, rfl⟩)
      exacts [hne rfl, hqU y.2]
    · exact h0
    · have hxΩ := hx.2
      have hxU : x ∈ U := by
        by_contra hxU
        exact hxΩ (Or.inl ⟨hxU, hxq⟩)
      exact ⟨hxU, fun hs => hxΩ (Or.inr ⟨⟨x, hxU⟩, hs, rfl⟩)⟩
    · exact hrel e he x hxe hx.1.2
  let G : TransverseMeasuredFoliations ι :=
    { t2Space := F.t2Space
      isOpenEmbedding := hι.2.1
      finite_punctures := hι.2.2.1
      singular := sing
      charts := fillingCharts F
      finite_singular := (F.finite_singular.image _).union (hfin.subset sdiff_subset)
      disjoint_singular := fun C hC => disjoint_left.2 fun x hx hxs => by
        rcases hxs with ⟨y, hy, rfl⟩ | ⟨hxU, hxT⟩
        · exact notMem_singular_of_mem_fillingCharts hC hx hy
        · exact hxT ⟨C, isTwoProngChart_of_mem_fillingCharts hC hxU hx⟩
      exists_chart := fun x hx => by
        by_cases hxU : x ∈ U
        · lift x to U using hxU
          obtain ⟨e, he, hxe⟩ := F.exists_chart x fun hs => hx (Or.inl ⟨x, hs, rfl⟩)
          exact ⟨liftChart e, Or.inl ⟨e, he, rfl⟩, (coe_mem_liftChart_source e x).2 hxe⟩
        · have hxT : x ∈ T := by
            by_contra hxT
            exact hx (Or.inr ⟨hxU, hxT⟩)
          obtain ⟨C, hC⟩ := hxT
          exact ⟨C, Or.inr ⟨x, hC⟩, hC.2.1⟩
      compatible := fun e he e' he' x hx => compatible_fillingCharts he he' hx
      prongs := fun q hq => by
        obtain ⟨p, h, h1, h3, hqs, h0, hrel⟩ : ∃ (p : ℕ) (h : OpenPartialHomeomorph Sbar ℂ),
            1 ≤ p ∧ (q ∈ ι '' sing → 3 ≤ p) ∧ q ∈ h.source ∧ h q = 0 ∧
              ∀ e ∈ F.charts, ∀ x ∈ e.source, ι x ∈ h.source →
                ∃ a : ℂ, ∀ᶠ w : U in 𝓝 x, (e w - a) ^ 2 = h (ι w) ^ p := by
          by_cases hq' : ∃ x ∈ (U : Set S)ᶜ \ T, ι x = q
          · obtain ⟨x, hx, rfl⟩ := hq'
            obtain ⟨p, h, hp2, hxs, h0, hrel⟩ := hp x hx.1
            exact ⟨p, h, by omega, fun _ => hthree x hx p h hp2 hxs h0 hrel, hxs, h0, hrel⟩
          · rcases hq with ⟨x, hx | hx, rfl⟩ | hq
            · obtain ⟨y, hy, rfl⟩ := hx
              obtain ⟨p, h, h1, h3, hrest⟩ := F.prongs (ι y) (Or.inl ⟨y, hy, rfl⟩)
              exact ⟨p, h, h1, fun _ => h3 ⟨y, hy, rfl⟩, hrest⟩
            · exact absurd ⟨x, hx, rfl⟩ hq'
            · obtain ⟨p, h, h1, -, hrest⟩ := F.prongs q (Or.inr fun ⟨y, hy⟩ => hq ⟨y, hy⟩)
              exact ⟨p, h, h1, fun ⟨x, _, hxq⟩ => absurd ⟨x, hxq⟩ hq, hrest⟩
        have hV : IsOpen (ι '' (U : Set S)ᶜ \ {q})ᶜ :=
          ((hfin.image ι).subset sdiff_subset).isClosed.isOpen_compl
        refine ⟨p, h.restrOpen _ hV, h1, h3, ⟨hqs, fun hh => hh.2 rfl⟩, h0,
          fun C hC x hx hxh => ?_⟩
        by_cases hxU : x ∈ U
        · lift x to U using hxU
          obtain ⟨e, he, hxe⟩ := F.exists_chart x (notMem_singular_of_mem_fillingCharts hC hx)
          obtain ⟨σ, d, hσ⟩ := exists_sign_of_mem_fillingCharts hC hx he hxe
          obtain ⟨a, ha⟩ := hrel e he x hxe hxh.1
          refine ⟨((σ : ℤ) : ℂ) * a + d, eventually_val_iff (p := fun w =>
            (C w - (((σ : ℤ) : ℂ) * a + d)) ^ 2 = h (ι w) ^ p) |>.1 ((hσ.and ha).mono ?_)⟩
          rintro w ⟨hw, hw'⟩
          rw [← hw', hw]
          rcases Int.units_eq_one_or σ with rfl | rfl
          · simp
          · simp
            ring
        · exfalso
          have hxq : ι x = q := by
            by_contra hne
            exact hxh.2 ⟨mem_image_of_mem ι hxU, hne⟩
          rcases hq with ⟨y, hy, hyq⟩ | hq
          · obtain rfl := hι.2.1.injective (hyq.trans hxq.symm)
            rcases hy with ⟨z, -, hzy⟩ | hy
            · exact hxU (hzy ▸ z.2)
            · exact hy.2 ⟨C, isTwoProngChart_of_mem_fillingCharts hC hxU hx⟩
          · exact hq ⟨x, hxq⟩ }
  refine ⟨⟨g, n, hι⟩, c, G, hc, ?_, fun C hC C' hC' x hx hx' => ?_⟩
  · change ψ '' sing = sing
    have himage : ψ '' (U : Set S)ᶜ = (U : Set S)ᶜ := by
      ext x
      rw [← ψ.apply_symm_apply x, ψ.injective.mem_set_image]
      exact not_congr (apply_mem_iff_of_restrict hψ _).symm
    have hc0 : c ≠ 0 := (zero_lt_one.trans hc).ne'
    have hTimage : ψ '' T = T := by
      refine eq_of_subset_of_ncard_le ?_ ?_ (hfin.subset hT)
      · rintro _ ⟨q, ⟨C, hC⟩, rfl⟩
        exact exists_isTwoProngChart_image hψ hc0 hF hC
      · rw [ncard_image_of_injective _ ψ.injective]
    have hval : ψ '' (Subtype.val '' F.singular) = Subtype.val '' F.singular := by
      conv_rhs => rw [← hF.1]
      rw [image_image, image_image]
      exact image_congr fun x _ => (hψ x).symm
    rw [image_union, image_sdiff ψ.injective, himage, hTimage, hval]
  · by_cases hxU : x ∈ U
    · lift x to U using hxU
      obtain ⟨σ, τ, b, h⟩ := exists_diagMap_of_mem_fillingCharts hψ hF hC hC' hx hx'
      refine ⟨σ, τ, b.re, b.im, (eventually_val_iff (p := fun w =>
        C' (ψ w) = diagMap ((σ : ℤ) * c) ((τ : ℤ) * c⁻¹) (C w) + b) |>.1 h).mono fun w hw => ?_⟩
      rw [hw]
      simp [re_diagMap, im_diagMap]
    · have hψxU : ψ x ∉ U := fun h => hxU ((apply_mem_iff_of_restrict hψ x).1 h)
      have hC1 := isTwoProngChart_of_mem_fillingCharts hC hxU hx
      have hC'1 := isTwoProngChart_of_mem_fillingCharts hC' hψxU hx'
      obtain ⟨L, ⟨στ, rfl⟩, h⟩ := exists_linear_at_centre ψ hC1 hx' hC'1.2.2.1
        (range fun στ : ℤˣ × ℤˣ => diagMap ((στ.1 : ℤ) * c) ((στ.2 : ℤ) * c⁻¹)) fun y hy hy' => by
          obtain ⟨σ, τ, b, hb⟩ := exists_diagMap_of_mem_fillingCharts hψ hF hC hC' hy hy'
          exact ⟨_, ⟨(σ, τ), rfl⟩, b, hb⟩
      refine ⟨στ.1, στ.2, 0, 0, h.mono fun w hw => ?_⟩
      rw [hw]
      simp [re_diagMap, im_diagMap]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
  {o : Manifold.Orientation (𝓡 2) S}

omit [Nonempty U] in
/-- **Filling punctures of a pseudo-Anosov class.** If a representative of the class off a finite
invariant set is pseudo-Anosov with at least two prongs at each point of the set, the class is
pseudo-Anosov. -/
theorem isPseudoAnosovClass_of_restrict (hι : IsPuncturedSurface ι g n)
    (hfin : (U : Set S)ᶜ.Finite) (φ : homeoGroup o (∅ : Set S))
    (φ' ψ' : homeoGroup (o.restrictOpens U) (∅ : Set U)) (hφ : ∀ x : U, (φ'.1 x : S) = φ.1 x)
    (hψ : (QuotientGroup.mk ψ' : HomeoMod (o.restrictOpens U) (∅ : Set U)) =
      QuotientGroup.mk φ')
    {c : ℝ} (hc : 1 < c) (F : TransverseMeasuredFoliations fun x : U => ι x)
    (hF : F.IsStretchedBy ψ'.1 c)
    (hp : ∀ q : S, q ∉ U → ∃ (p : ℕ) (h : OpenPartialHomeomorph Sbar ℂ), 2 ≤ p ∧
      ι q ∈ h.source ∧ h (ι q) = 0 ∧ ∀ e ∈ F.charts, ∀ x ∈ e.source, ι x ∈ h.source →
        ∃ a : ℂ, ∀ᶠ w : U in 𝓝 x, (e w - a) ^ 2 = h (ι w) ^ p) :
    IsPseudoAnosovClass ι (QuotientGroup.mk φ : HomeoMod o (∅ : Set S)) := by
  obtain ⟨ψ, hψU, -, hψc⟩ := exists_extension_of_mk_eq hι hfin φ φ' ψ' hφ hψ
  exact ⟨⟨g, n, hι⟩, ψ, hψc,
    isPseudoAnosovMap_of_restrict hι hfin ψ.1 ψ'.1 hψU hc F hF hp⟩

end Surface

end
