import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.ResolutionWindow
import Canon.Other.Proofs.Lemmas.Skein.RelativeFreeness.Pinned
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.LocalModels

/-!
# Resolution of the crossings of a pinned link

A pinned link that runs in the zero section near the complement of `U` only crosses over `U`.
Its crossings are resolved in windows inside `U`, so every pinned invariant takes at such a link
with regular shadow a combination of its values at such links without crossings.

## Main definitions

* `Canon.FramedLink.IsFlatOutside`: the link runs in the zero section near the complement of `U`.
-/

noncomputable section

open Set Filter Bundle Topology Function Module
open scoped Manifold ContDiff

namespace Canon.FramedLink

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F} {s : F → M} {U : Set F}
  {K : Set (TangentBundle J M)} {R : Type*} [CommRing R] {A : Rˣ}
  {V : Type*} [AddCommGroup V] [Module R V] {g : FramedLink J M → V} {L L' : FramedLink J M}

/-- Near each of its points over the complement of `U` the link lies in the zero section. -/
def IsFlatOutside (p : M → F) (s : F → M) (U : Set F) (L : FramedLink J M) : Prop :=
  ∀ y ∈ L.image, p y ∉ U → ∀ᶠ z in 𝓝 y, z ∈ L.image → z = s (p z)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [FiniteDimensional ℝ E']
  [T2Space M] [TopologicalSpace F] in
/-- A flat link has one point over each point outside `U`. -/
lemma IsFlatOutside.eq_section (h : L.IsFlatOutside p s U) {y : M} (hy : y ∈ L.image)
    (hU : p y ∉ U) : y = s (p y) :=
  (h y hy hU).self_of_nhds hy

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [FiniteDimensional ℝ E']
  [T2Space M] [TopologicalSpace F] in
/-- A flat link crosses over `U` only. -/
lemma IsFlatOutside.shadowCrossings_subset (h : L.IsFlatOutside p s U) :
    L.shadowCrossings p ⊆ U := by
  rintro x ⟨y, hy, z, hz, hne, rfl, e⟩
  by_contra hU
  exact hne ((h.eq_section hy hU).trans
    ((congrArg s e.symm).trans (h.eq_section hz (e.symm ▸ hU)).symm))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [FiniteDimensional ℝ E']
  [T2Space M] [TopologicalSpace F] in
/-- A link with the points of a flat link near the complement of `U` is flat. -/
lemma IsFlatOutside.of_image_inter_eq (h : L.IsFlatOutside p s U) {O : Set M} (hO : IsOpen O)
    (hsub : p ⁻¹' Uᶜ ⊆ O) (e : L'.image ∩ O = L.image ∩ O) : L'.IsFlatOutside p s U := by
  intro y hy hU
  have hyO : y ∈ O := hsub hU
  filter_upwards [h y (e.subset ⟨hy, hyO⟩).1 hU, hO.mem_nhds hyO] with z hz hzO hz'
  exact hz (e.subset ⟨hz', hzO⟩).1

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [FiniteDimensional ℝ E']
  [TopologicalSpace F] in
/-- A pinned step keeps a link flat. -/
theorem IsPinnedStep.isFlatOutside (h : IsPinnedStep p U L L')
    (hf : L.IsFlatOutside p s U) : L'.IsFlatOutside p s U := by
  obtain ⟨Φ, hΦ, h0, h1, hrest⟩ := h
  intro y hy hyU
  have himg : L'.image = (hΦ.member 1).image := by rw [image, image, h1]
  let R : Fin L.numComponents → Set ℝ := fun i =>
    {t | ∀ᶠ t' in 𝓝 t, ∀ a, Φ i (a, t') = L.band i t'}
  let C : Fin L.numComponents → Set M := fun i =>
    (fun t => (Φ i (1, t)).proj) '' (Icc 0 1 \ R i)
  have hcont : ∀ i, Continuous fun t => (Φ i (1, t)).proj := fun i =>
    (hΦ.member 1).continuous_curve i
  have hR : ∀ i, IsOpen (R i) := fun i => isOpen_setOfPred_eventually_nhds
  have hC : ∀ i, IsClosed (C i) := fun i =>
    ((isCompact_Icc.diff (hR i)).image (hcont i)).isClosed
  have hyC : ∀ i, y ∉ C i := by
    rintro i ⟨t, ⟨-, ht⟩, rfl⟩
    rcases hrest i t with hU | hr
    · exact hyU (hU 1)
    · exact ht hr
  have hyL : y ∈ L.image := by
    rw [himg] at hy
    obtain ⟨i, t, rfl⟩ := mem_image_iff.1 hy
    rcases hrest i t with hU | hr
    · exact absurd (hU 1) hyU
    · exact mem_image_iff.2 ⟨i, t, (congrArg TotalSpace.proj (hr.self_of_nhds 1)).symm⟩
  filter_upwards [hf y hyL hyU, eventually_all.2 fun i => (hC i).isOpen_compl.mem_nhds (hyC i)]
    with z hz hzC hz'
  refine hz ?_
  rw [himg] at hz'
  obtain ⟨i, t, rfl⟩ := mem_image_iff.1 hz'
  obtain ⟨u, hu, hut⟩ := ((hΦ.member 1).periodic_curve i).exists_mem_Ico₀ one_pos t
  have hR' : u ∈ R i := by
    by_contra hn
    exact hzC i ⟨u, ⟨Ico_subset_Icc_self hu, hn⟩, hut.symm⟩
  exact mem_image_iff.2 ⟨i, u,
    (congrArg TotalSpace.proj (mem_of_mem_nhds hR' 1)).symm.trans hut.symm⟩

variable (hF : finrank ℝ E = 2) (hps : IsIntervalBundleWithZeroSection I J p s) (hU : IsOpen U)
  (hg : IsPinnedSkeinInvariant o p U K A g)
include hF hps hU hg

/-- **Resolution.** At a flat pinned link with regular shadow a pinned invariant is a combination
of its values at flat pinned links whose regular shadows have no crossing. -/
theorem IsPinnedSkeinInvariant.mem_span_of_isRegularShadow (hL : L.IsPinned p U K)
    (hf : L.IsFlatOutside p s U) (hr : L.IsRegularShadow I p) :
    g L ∈ Submodule.span R (g '' {L₀ | L₀.IsPinned p U K ∧ L₀.IsFlatOutside p s U ∧
      L₀.IsRegularShadow I p ∧ L₀.shadowCrossings p = ∅}) := by
  induction hn : (L.shadowCrossings p).ncard using Nat.strong_induction_on generalizing L with
  | _ n ih =>
  rcases (L.shadowCrossings p).eq_empty_or_nonempty with h0 | ⟨x, hx⟩
  · exact Submodule.subset_span ⟨L, ⟨hL, hf, hr, h0⟩, rfl⟩
  have hp : ContMDiff J I ∞ p := hps.1
  have : LocallyCompactSpace F := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨N, hN, hNc, hNU⟩ := exists_mem_nhds_isClosed_subset
    (hU.mem_nhds (hf.shadowCrossings_subset hx))
  obtain ⟨W, Ψ, hΨ, K', hW0, hWN, -, hproj, hzero, hout, hbox, hover⟩ :=
    exists_crossing_box hF o hps hr hx hN
  have hstep : IsPinnedStep p U L (hΨ.member 1) := by
    refine ⟨Ψ, hΨ, hzero, rfl, fun i t => ?_⟩
    by_cases h : p (L.curve i t) ∈ U
    · exact .inl fun a => by rw [hproj]; exact h
    · refine .inr ?_
      filter_upwards [(hNc.isOpen_compl.preimage
        (hp.continuous.comp (L.continuous_curve i))).mem_nhds fun hm => h (hNU hm)] with u hu a
      exact hout i (a, u) hu
  have himg : (hΨ.member 1).image = L.image := by
    ext y
    simp only [mem_image_iff]
    exact exists_congr fun i => exists_congr fun t =>
      by rw [show (hΨ.member 1).curve i t = L.curve i t from hproj i (1, t)]
  have hL₁ := hstep.isPinned hL
  have hrange : range W.space ⊆ p ⁻¹' U := by
    rw [W.range_space]; exact preimage_mono (hWN.trans hNU)
  obtain ⟨LA, LB, hA, hB⟩ := exists_kauffmanTriple W.isPositiveEmbedding hbox
  rw [hg.step _ _ hL hstep,
    hg.triple W.space K' _ LA LB W.isPositiveEmbedding hrange hbox hA hB hL₁]
  -- the smoothings are flat pinned links with fewer crossings
  have key : ∀ {T : Set (EuclideanSpace ℝ (Fin 3))} {L₁ : FramedLink J M},
      AgreesWith W.space K' T L₁ →
      {a ∈ L₁.support | p a.proj ∉ U} = {a ∈ K' | p a.proj ∉ U} := fun {T L₁} h => by
    ext a
    rw [h.2]
    simp only [mem_ofPred_eq, mem_union]
    refine ⟨fun ⟨ha, haU⟩ => ⟨ha.resolve_right ?_, haU⟩, fun h => ⟨.inl h.1, h.2⟩⟩
    rintro ⟨q, -, rfl⟩
    exact haU (hrange ⟨q, rfl⟩)
  have hO : IsOpen (p ⁻¹' Nᶜ) := hNc.isOpen_compl.preimage hp.continuous
  have himgO : ∀ {T : Set (EuclideanSpace ℝ (Fin 3))} {L₁ : FramedLink J M},
      AgreesWith W.space K' T L₁ →
      L₁.image ∩ p ⁻¹' Nᶜ = (TotalSpace.proj '' K') ∩ p ⁻¹' Nᶜ := fun {T L₁} h => by
    rw [image_of_agreesWith h, union_inter_distrib_right, union_eq_left]
    rintro _ ⟨⟨q, -, rfl⟩, hq⟩
    exact absurd (hWN ⟨_, (W.proj_space q).symm⟩) hq
  have hless : ∀ {T : Set (EuclideanSpace ℝ (Fin 3))} {L₁ : FramedLink J M},
      (∀ q ∈ T, q 2 = 0) → (∀ q ∈ T ∩ modelBox, q ∉ smoothingCore → q ∈ crossingModel) →
      AgreesWith W.space K' T L₁ →
      g L₁ ∈ Submodule.span R (g '' {L₀ | L₀.IsPinned p U K ∧ L₀.IsFlatOutside p s U ∧
        L₀.IsRegularShadow I p ∧ L₀.shadowCrossings p = ∅}) := by
    intro T L₁ hT₀ hT₁ hT
    obtain ⟨hr₁, hc₁⟩ := isRegularShadow_of_agreesWith hp hT₀ hT₁
      (hr.of_image_eq hp himg) hbox (fun y hy => hover y (himg ▸ hy)) hT
    rw [show (hΨ.member 1).shadowCrossings p = L.shadowCrossings p by
      simp only [shadowCrossings, himg], hW0] at hc₁
    refine ih _ ?_ (by rw [IsPinned, key hT, ← key hbox]; exact hL₁)
      (hf.of_image_inter_eq hO (fun y hy hm => hy (hNU hm))
        (by rw [himgO hT, ← himgO hbox, himg])) hr₁ rfl
    rw [← hn]
    exact Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset (hc₁.trans sdiff_subset)).2
      ⟨x, hx, fun hx' => (hc₁ hx').2 rfl⟩) (finite_shadowCrossings hp hF hr)
  exact add_mem
    (Submodule.smul_mem _ _ (hless (fun q hq => hq.2)
      (fun q hq hc => (mem_smoothing_iff_of_notMem_core hq.2 hc).1.1 hq.1) hA))
    (Submodule.smul_mem _ _ (hless (fun q hq => hq.2)
      (fun q hq hc => (mem_smoothing_iff_of_notMem_core hq.2 hc).2.1 hq.1) hB))

end Canon.FramedLink

end
