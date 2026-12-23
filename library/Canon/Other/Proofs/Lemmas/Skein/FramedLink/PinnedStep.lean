import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.Skein.IsotopyFamily
import Mathlib.Algebra.Ring.Periodic

/-!
# Steps of isotopy resting outside a region

Along a map `p` to a space `G` with a subset `U`, a link is pinned outside `U` when its framed
points over the complement of `U` are given ones, and a step of isotopy rests outside `U` when near
each parameter whose point ever leaves `U` nothing moves. A step is an isotopy and keeps links
pinned. The parameters of a step may be changed to those of any link with the same framed points,
and two steps out of one link join into one: being a step apart is an equivalence of links.

## Main definitions

* `Canon.FramedLink.IsPinned`: the framed points outside `U` are the given ones;
* `Canon.FramedLink.IsPinnedStep`: one step of isotopy resting outside `U`.
-/

noncomputable section

open Set Filter Bundle Topology Function
open scoped Manifold ContDiff

namespace Canon.FramedLink

open Real (smoothTransition)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] {G G' : Type*} {p : M → G} {p' : M → G'} {U : Set G} {U' : Set G'}
  {L L' L'' : FramedLink J M}

/-- The framed points of the link over the complement of `U` are those of `K`. -/
def IsPinned (p : M → G) (U : Set G) (K : Set (TangentBundle J M)) (L : FramedLink J M) : Prop :=
  {a ∈ L.support | p a.proj ∉ U} = K

/-- A point of a pinned link over the complement of `U` is a pin. -/
theorem IsPinned.mem_image {K : Set (TangentBundle J M)} (h : L.IsPinned p U K) {y : M}
    (hy : y ∈ L.image) (hyU : p y ∉ U) : y ∈ TotalSpace.proj '' K := by
  obtain ⟨a, ha, rfl⟩ := hy
  exact ⟨a, h ▸ ⟨ha, hyU⟩, rfl⟩

/-- A map that is injective on the points of the pins is injective on the points of a pinned link
over the complement of `U`. -/
theorem IsPinned.injOn_image {K : Set (TangentBundle J M)} (h : L.IsPinned p U K)
    (hK : InjOn p (TotalSpace.proj '' K)) : InjOn p (L.image ∩ p ⁻¹' Uᶜ) :=
  hK.mono fun _ hy => h.mem_image hy.1 hy.2

/-- One step of isotopy resting outside `U`: a smooth family from `L` to a link with the framed
points of `L'`, in which near each parameter whose point ever leaves `U` all is at rest. -/
def IsPinnedStep (p : M → G) (U : Set G) (L L' : FramedLink J M) : Prop :=
  ∃ (Φ : Fin L.numComponents → ℝ × ℝ → TangentBundle J M) (h : IsSmoothFamily Φ),
    (∀ i t, Φ i (0, t) = L.band i t) ∧ (h.member 1).support = L'.support ∧
    ∀ i t, (∀ a, p (Φ i (a, t)).proj ∈ U) ∨ ∀ᶠ t' in 𝓝 t, ∀ a, Φ i (a, t') = L.band i t'

/-- Links with the same framed points are a step apart. -/
theorem isPinnedStep_of_support_eq (h : L.support = L'.support) : IsPinnedStep p U L L' :=
  ⟨_, isSmoothFamily_const L, fun _ _ => rfl, h,
    fun _ _ => .inr (Eventually.of_forall fun _ _ => rfl)⟩

/-- A step resting outside one region rests outside every larger one. -/
theorem IsPinnedStep.mono (h : IsPinnedStep p U L L') (hU : p ⁻¹' U ⊆ p' ⁻¹' U') :
    IsPinnedStep p' U' L L' := by
  obtain ⟨Φ, hΦ, h0, h1, hrest⟩ := h
  exact ⟨Φ, hΦ, h0, h1, fun i t => (hrest i t).imp_left fun hm a => hU (hm a)⟩

/-- A step of isotopy resting outside a region is an isotopy. -/
theorem IsPinnedStep.isIsotopic [T2Space M]
    (h : IsPinnedStep p U L L') : L.IsIsotopic L' := by
  obtain ⟨Φ, hΦ, h0, h1, -⟩ := h
  exact .trans _ (hΦ.member 0) _
    (isIsotopic_of_band_eq (Equiv.refl _) fun i => funext fun t => h0 i t)
    (.trans _ (hΦ.member 1) _ hΦ.isIsotopic (isIsotopic_of_support_eq h1))

/-- A step keeps a link pinned. -/
theorem IsPinnedStep.isPinned {K : Set (TangentBundle J M)} (h : IsPinnedStep p U L L')
    (hL : L.IsPinned p U K) : L'.IsPinned p U K := by
  obtain ⟨Φ, hΦ, h0, h1, hrest⟩ := h
  have key : ∀ i t, p (L.band i t).proj ∉ U ∨ p (Φ i (1, t)).proj ∉ U →
      Φ i (1, t) = L.band i t := fun i t ht => by
    rcases hrest i t with hU | hr
    · rcases ht with ht | ht
      · exact absurd (h0 i t ▸ hU 0) ht
      · exact absurd (hU 1) ht
    · exact hr.self_of_nhds 1
  rw [IsPinned, ← hL, ← h1]
  ext a
  simp only [support, mem_ofPred_eq, mem_iUnion, mem_range, IsSmoothFamily.member]
  constructor
  · rintro ⟨⟨i, t, rfl⟩, ha⟩
    exact ⟨⟨i, t, (key i t (.inr ha)).symm⟩, ha⟩
  · rintro ⟨⟨i, t, rfl⟩, ha⟩
    exact ⟨⟨i, t, key i t (.inl ha)⟩, ha⟩

/-- Two steps out of one link make a step between their ends. -/
theorem IsPinnedStep.join (h : IsPinnedStep p U L L') (h' : IsPinnedStep p U L L'') :
    ∃ (Φ : Fin L.numComponents → ℝ × ℝ → TangentBundle J M) (hΦ : IsSmoothFamily Φ),
      (hΦ.member 0).support = L'.support ∧ (hΦ.member 1).support = L''.support ∧
      ∀ i t, (∀ a, p (Φ i (a, t)).proj ∈ U) ∨ ∀ᶠ t' in 𝓝 t, ∀ a, Φ i (a, t') = Φ i (0, t') := by
  obtain ⟨Φ, hΦ, h0, h1, hrest⟩ := h
  obtain ⟨Ψ, hΨ, g0, g1, grest⟩ := h'
  let X : Fin L.numComponents → ℝ × ℝ → TangentBundle J M := fun i q =>
    if q.1 ≤ 1 / 2 then Φ i (smoothTransition (1 - 3 * q.1), q.2)
    else Ψ i (smoothTransition (3 * q.1 - 2), q.2)
  have hleft : ∀ i (a t : ℝ), a < 2 / 3 → X i (a, t) = Φ i (smoothTransition (1 - 3 * a), t) :=
    fun i a t ha => by
      simp only [X]
      split_ifs with hle
      · rfl
      · rw [smoothTransition.zero_of_nonpos (by linarith : 3 * a - 2 ≤ 0),
          smoothTransition.zero_of_nonpos (by linarith : 1 - 3 * a ≤ 0), h0, g0]
  have hright : ∀ i (a t : ℝ), 1 / 3 < a → X i (a, t) = Ψ i (smoothTransition (3 * a - 2), t) :=
    fun i a t ha => by
      simp only [X]
      split_ifs with hle
      · rw [smoothTransition.zero_of_nonpos (by linarith : 3 * a - 2 ≤ 0),
          smoothTransition.zero_of_nonpos (by linarith : 1 - 3 * a ≤ 0), h0, g0]
      · rfl
  have hX : IsSmoothFamily X := by
    refine ⟨fun i q => ?_, fun a => ?_⟩
    · rcases lt_or_ge q.1 (2 / 3) with hq | hq
      · have hc : ContDiff ℝ ∞ fun z : ℝ × ℝ => (smoothTransition (1 - 3 * z.1), z.2) :=
          (smoothTransition.contDiff.comp (by fun_prop)).prodMk contDiff_snd
        refine (((hΦ.1 i).comp hc.contMDiff) q).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hq] with z hz
        exact hleft i z.1 z.2 hz
      · have hc : ContDiff ℝ ∞ fun z : ℝ × ℝ => (smoothTransition (3 * z.1 - 2), z.2) :=
          (smoothTransition.contDiff.comp (by fun_prop)).prodMk contDiff_snd
        refine (((hΨ.1 i).comp hc.contMDiff) q).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
          (show (1 : ℝ) / 3 < q.1 by linarith)] with z hz
        exact hright i z.1 z.2 hz
    · rcases lt_or_ge a (2 / 3) with ha | ha
      · simpa only [fun i t => hleft i a t ha] using hΦ.2 (smoothTransition (1 - 3 * a))
      · simpa only [fun i t => hright i a t (by linarith)] using
          hΨ.2 (smoothTransition (3 * a - 2))
  refine ⟨X, hX, ?_, ?_, fun i t => ?_⟩
  · refine Eq.trans (iUnion_congr fun i => congrArg range (funext fun t => ?_)) h1
    show X i (0, t) = Φ i (1, t)
    simpa [smoothTransition.one] using hleft i 0 t (by norm_num)
  · refine Eq.trans (iUnion_congr fun i => congrArg range (funext fun t => ?_)) g1
    show X i (1, t) = Ψ i (1, t)
    rw [hright i 1 t (by norm_num)]
    norm_num [smoothTransition.one]
  · have hX0 : ∀ t', X i (0, t') = Φ i (1, t') := fun t' => by
      simpa [smoothTransition.one] using hleft i 0 t' (by norm_num)
    rcases hrest i t with hU | hr <;> rcases grest i t with hU' | hr'
    · refine .inl fun a => ?_
      simp only [X]
      split_ifs
      exacts [hU _, hU' _]
    · have e : ∀ a, Ψ i (a, t) = Φ i (0, t) := fun a => (hr'.self_of_nhds a).trans (h0 i t).symm
      refine .inl fun a => ?_
      simp only [X]
      split_ifs
      · exact hU _
      · rw [e]; exact hU 0
    · have e : ∀ a, Φ i (a, t) = Ψ i (0, t) := fun a => (hr.self_of_nhds a).trans (g0 i t).symm
      refine .inl fun a => ?_
      simp only [X]
      split_ifs
      · rw [e]; exact hU' 0
      · exact hU' _
    · refine .inr ?_
      filter_upwards [hr, hr'] with t' e e' a
      rw [hX0, e]
      simp only [X]
      split_ifs
      exacts [e _, e' _]

variable [T2Space M]

/-- A step out of a link is one out of every link with the same framed points. -/
theorem IsPinnedStep.congr_left (hs : L.support = L'.support) (h : IsPinnedStep p U L' L'') :
    IsPinnedStep p U L L'' := by
  obtain ⟨Φ, hΦ, h0, h1, hrest⟩ := h
  choose σ hσ using exists_component_of_support_subset hs.subset
  choose τ hτ using exists_component_of_support_subset hs.symm.subset
  have hστ : ∀ i, τ (σ i) = i := fun i => by
    obtain ⟨t, ht⟩ := hτ (σ i) (hσ i ⟨0, rfl⟩)
    exact (L.isFramedLinkBand.injective _ _ t 0 ht).1
  have hτσ : ∀ j, σ (τ j) = j := fun j => by
    obtain ⟨t, ht⟩ := hσ (τ j) (hτ j ⟨0, rfl⟩)
    exact (L'.isFramedLinkBand.injective _ _ t 0 ht).1
  choose u d hu hsm hd hshift using fun i => L.exists_reparam i (σ i) (hσ i)
  have hband : ∀ i t, L'.band (σ i) (u i t) = L.band i t := fun i t => by
    obtain ⟨l, w, hw⟩ := mem_iUnion.1 (hs ▸ mem_iUnion.2 ⟨i, t, rfl⟩ : L.band i t ∈ L'.support)
    obtain ⟨rfl, q, hq⟩ := L'.isFramedLinkBand.injective l (σ i) w (u i t)
      ((congrArg TotalSpace.proj hw).trans (hu i t).symm)
    rw [← hw, hq]
    simpa using (L'.isFramedLinkBand.periodic (σ i)).int_mul q w
  have hd1 : ∀ i, d i = 1 ∨ d i = -1 := fun i => (hd i).imp And.left And.left
  have hfam : IsSmoothFamily fun i (q : ℝ × ℝ) => Φ (σ i) (q.1, u i q.2) :=
    ⟨fun i => (hΦ.1 (σ i)).comp (contDiff_fst.prodMk ((hsm i).comp contDiff_snd)).contMDiff,
      fun a => (hΦ.2 a).reparam (LeftInverse.injective hστ) hsm
        (fun i t => (hd i).elim (fun h => (h.2 t).ne') fun h => (h.2 t).ne) hd1 hshift⟩
  refine ⟨_, hfam, fun i t => by rw [h0, hband], h1 ▸ Subset.antisymm ?_ ?_, fun i t => ?_⟩
  · simp only [support, IsSmoothFamily.member, iUnion_subset_iff, range_subset_iff, mem_iUnion]
    exact fun i t => ⟨σ i, u i t, rfl⟩
  · simp only [support, IsSmoothFamily.member, iUnion_subset_iff]
    intro j
    obtain ⟨i, rfl⟩ : ∃ i, σ i = j := ⟨τ j, hτσ j⟩
    refine subset_iUnion_of_subset i ?_
    have hne : d i ≠ 0 := by rcases hd1 i with e | e <;> rw [e] <;> norm_num
    have hper : Periodic (fun t => Φ (σ i) (1, t)) (d i) := fun t => by
      have hp := (hΦ.2 1).periodic (σ i)
      rcases hd1 i with e | e <;> rw [e]
      exacts [hp t, by rw [← sub_eq_add_neg]; exact hp.sub_eq t]
    rw [← hper.image_uIcc hne (u i 0)]
    rintro _ ⟨w, hw, rfl⟩
    have hshift0 : u i 0 + d i = u i 1 := by rw [← hshift i 0, zero_add]
    rw [hshift0] at hw
    obtain ⟨t, -, rfl⟩ := intermediate_value_uIcc ((hsm i).continuous.continuousOn) hw
    exact ⟨t, rfl⟩
  · rcases hrest (σ i) (u i t) with hU | hr
    · exact .inl fun a => hU a
    · refine .inr (((hsm i).continuous.tendsto t).eventually hr |>.mono fun t' h' a => ?_)
      rw [h' a, hband]

/-- Steps can be reversed. -/
theorem IsPinnedStep.symm (h : IsPinnedStep p U L L') : IsPinnedStep p U L' L := by
  obtain ⟨X, hX, h0, h1, hrest⟩ := h.join (isPinnedStep_of_support_eq rfl)
  exact IsPinnedStep.congr_left (L' := hX.member 0) h0.symm
    ⟨X, hX, fun _ _ => rfl, h1, hrest⟩

/-- Steps compose. -/
theorem IsPinnedStep.trans (h : IsPinnedStep p U L L') (h' : IsPinnedStep p U L' L'') :
    IsPinnedStep p U L L'' := by
  obtain ⟨X, hX, h0, h1, hrest⟩ := h.symm.join h'
  exact IsPinnedStep.congr_left (L' := hX.member 0) h0.symm
    ⟨X, hX, fun _ _ => rfl, h1, hrest⟩

end Canon.FramedLink
