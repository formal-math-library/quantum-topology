import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.Skein.MapIsotopy
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.PinnedStep
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Isotopies supported in an embedded copy of a vector space

A family of self-maps of a vector space that fixes the complement of a compact set extends by the
identity along an open embedding into a manifold. The extension moves framed links by
isotopy, in steps that rest outside the copy.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {φ : V → M}

omit [IsManifold I ∞ M] in
/-- A smooth open embedding with bijective differentials has a smooth inverse on its range. -/
lemma contMDiffAt_invFun (hφ : ContMDiff 𝓘(ℝ, V) I ∞ φ) (hemb : Topology.IsOpenEmbedding φ)
    {q : V} (hbij : Bijective (mfderiv 𝓘(ℝ, V) I φ q)) :
    ContMDiffAt I 𝓘(ℝ, V) ∞ (invFun φ) (φ q) := by
  set e := extChartAt I (φ q) with he
  have hh : ContDiffAt ℝ ∞ (e ∘ φ) q :=
    contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt (x := φ q)).comp q (hφ q))
  have hd : mfderiv 𝓘(ℝ, V) I φ q = fderiv ℝ (e ∘ φ) q := by
    rw [((hφ q).mdifferentiableAt (by simp)).mfderiv]
    simp [writtenInExtChartAt, he]
    rfl
  let L : V ≃L[ℝ] E := (LinearEquiv.ofBijective (fderiv ℝ (e ∘ φ) q).toLinearMap
    (by rw [hd] at hbij; exact hbij)).toContinuousLinearEquiv
  have hL : HasFDerivAt (e ∘ φ) (L : V →L[ℝ] E) q := (hh.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine ((hh.to_localInverse hL hn).contMDiffAt.comp (φ q)
      contMDiffAt_extChartAt).congr_of_eventuallyEq ?_
  rw [← hemb.map_nhds_eq, EventuallyEq, eventually_map]
  filter_upwards [(hh.hasStrictFDerivAt' hL hn).eventually_left_inverse] with y hy
  rw [Function.leftInverse_invFun hemb.injective y]
  exact hy.symm

variable [T2Space M]

/-- The extension by the identity of a self-map along a map, `φ ∘ f ∘ φ⁻¹` on the range. -/
def extendById (φ : V → M) (f : V → V) : M → M := extend φ (φ ∘ f) id

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup V] in
lemma extendById_apply (hφ : Injective φ) (f : V → V) (q : V) :
    extendById φ f (φ q) = φ (f q) := hφ.extend_apply _ _ q

section Family

variable (hφ : ContMDiff 𝓘(ℝ, V) I ∞ φ) (hemb : Topology.IsOpenEmbedding φ)
  (hbij : ∀ q, Bijective (mfderiv 𝓘(ℝ, V) I φ q)) {g : ℝ → V → V}
  (hg : ContDiff ℝ ∞ fun p : ℝ × V => g p.1 p.2) {C : Set V} (hC : IsCompact C)
  (hgC : ∀ s q, q ∉ C → g s q = q)

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [T2Space M] in
include hemb hgC in
lemma extendById_of_notMem {s : ℝ} {x : M} (hx : x ∉ φ '' C) : extendById φ (g s) x = x := by
  by_cases h : x ∈ range φ
  · obtain ⟨q, rfl⟩ := h
    rw [extendById_apply hemb.injective, hgC s q fun h => hx ⟨q, h, rfl⟩]
  · exact extend_apply' _ _ _ h

omit [IsManifold I ∞ M] in
include hφ hemb hbij hg hC hgC in
lemma contMDiff_extendById :
    ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × M => extendById φ (g p.1) p.2 := by
  rintro ⟨s, x⟩
  by_cases h : x ∈ range φ
  · obtain ⟨q, rfl⟩ := h
    have hi : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ, ℝ × V) ∞ (fun p : ℝ × M => (p.1, invFun φ p.2))
        (s, φ q) := contMDiffAt_fst.prodMk_space
      ((contMDiffAt_invFun hφ hemb (hbij q)).comp (f := fun p : ℝ × M => p.2) (s, φ q)
        contMDiffAt_snd)
    refine ((hφ _).comp _ (hg.contMDiff.contMDiffAt.comp _ hi)).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually_mem
      (hemb.isOpen_range.mem_nhds ⟨q, rfl⟩)] with p hp
    obtain ⟨y, hy⟩ := hp
    show extendById φ (g p.1) p.2 = φ (g p.1 (invFun φ p.2))
    rw [← hy, extendById_apply hemb.injective, leftInverse_invFun hemb.injective y]
  · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually_mem
      ((hC.image hemb.continuous).isClosed.isOpen_compl.mem_nhds
        (fun h' => h (image_subset_range φ C h') : x ∈ (φ '' C)ᶜ))] with p hp
    exact extendById_of_notMem hemb hgC hp

omit [T2Space M] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
include hemb hgC in
lemma injective_extendById (hinj : ∀ s, Injective (g s)) (s : ℝ) :
    Injective (extendById φ (g s)) := by
  intro x y hxy
  by_cases hx : x ∈ range φ <;> by_cases hy : y ∈ range φ
  · obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    rw [extendById_apply hemb.injective, extendById_apply hemb.injective] at hxy
    rw [hinj s (hemb.injective hxy)]
  · obtain ⟨p, rfl⟩ := hx
    rw [extendById_apply hemb.injective, extendById_of_notMem hemb hgC
      (fun h => hy (image_subset_range φ C h))] at hxy
    exact absurd ⟨_, hxy⟩ hy
  · obtain ⟨q, rfl⟩ := hy
    rw [extendById_apply hemb.injective, extendById_of_notMem hemb hgC
      (fun h => hx (image_subset_range φ C h))] at hxy
    exact absurd ⟨_, hxy.symm⟩ hx
  · rwa [extendById_of_notMem hemb hgC (fun h => hx (image_subset_range φ C h)),
      extendById_of_notMem hemb hgC (fun h => hy (image_subset_range φ C h))] at hxy

omit [IsManifold I ∞ M] in
include hφ hemb hbij hg hC hgC in
lemma tangentMap_extendById (s : ℝ) (p : TangentBundle 𝓘(ℝ, V) V) :
    tangentMap I I (extendById φ (g s)) (tangentMap 𝓘(ℝ, V) I φ p) =
      tangentMap 𝓘(ℝ, V) I φ (tangentMap 𝓘(ℝ, V) 𝓘(ℝ, V) (g s) p) := by
  have hgs : MDifferentiable 𝓘(ℝ, V) 𝓘(ℝ, V) (g s) :=
    (hg.comp (contDiff_const.prodMk contDiff_id)).contMDiff.mdifferentiable (by simp)
  have hes : MDifferentiable I I (extendById φ (g s)) :=
    (ContMDiff.comp (g := fun p : ℝ × M => extendById φ (g p.1) p.2)
      (contMDiff_extendById hφ hemb hbij hg hC hgC)
      (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)
  have hφ' := hφ.mdifferentiable (by simp)
  rw [show tangentMap I I (extendById φ (g s)) (tangentMap 𝓘(ℝ, V) I φ p) =
      tangentMap 𝓘(ℝ, V) I (extendById φ (g s) ∘ φ) p from
      (congrFun (tangentMap_comp hes hφ') p).symm,
    show tangentMap 𝓘(ℝ, V) I φ (tangentMap 𝓘(ℝ, V) 𝓘(ℝ, V) (g s) p) =
      tangentMap 𝓘(ℝ, V) I (φ ∘ g s) p from (congrFun (tangentMap_comp hφ' hgs) p).symm]
  exact congrArg (fun f => tangentMap 𝓘(ℝ, V) I f p) (funext (extendById_apply hemb.injective _))

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [IsManifold I ∞ M] in
include hemb hC hgC in
lemma tangentMap_extendById_of_notMem {s : ℝ} {p : TangentBundle I M} (hp : p.proj ∉ φ '' C) :
    tangentMap I I (extendById φ (g s)) p = p := by
  have he : extendById φ (g s) =ᶠ[𝓝 p.proj] id := by
    filter_upwards [(hC.image hemb.continuous).isClosed.isOpen_compl.mem_nhds hp] with x hx
    exact extendById_of_notMem hemb hgC hx
  rw [tangentMap, he.mfderiv_eq, he.self_of_nhds, mfderiv_id]
  rfl

omit [IsManifold I ∞ M] in
include hφ hemb hbij hg hC hgC in
lemma injective_mfderiv_extendById (himm : ∀ s q, Injective (fderiv ℝ (g s) q)) (s : ℝ) (x : M) :
    Injective (mfderiv I I (extendById φ (g s)) x) := by
  by_cases h : x ∈ range φ
  · obtain ⟨q, rfl⟩ := h
    intro a b hab
    obtain ⟨a, rfl⟩ := (hbij q).2 a
    obtain ⟨b, rfl⟩ := (hbij q).2 b
    have ha := tangentMap_extendById hφ hemb hbij hg hC hgC s ⟨q, a⟩
    have hb := tangentMap_extendById hφ hemb hbij hg hC hgC s ⟨q, b⟩
    have e : tangentMap 𝓘(ℝ, V) I φ (tangentMap 𝓘(ℝ, V) 𝓘(ℝ, V) (g s) ⟨q, a⟩) =
        tangentMap 𝓘(ℝ, V) I φ (tangentMap 𝓘(ℝ, V) 𝓘(ℝ, V) (g s) ⟨q, b⟩) := by
      rw [← ha, ← hb]
      exact congrArg (fun v => (⟨_, v⟩ : TangentBundle I M)) hab
    have e' := eq_of_heq (TotalSpace.mk.inj e).2
    replace e' := (hbij (g s q)).1 e'
    have e'' : fderiv ℝ (g s) q a = fderiv ℝ (g s) q b := by
      rw [← mfderiv_eq_fderiv]; exact e'
    rw [himm s q e'']
  · have hx : x ∉ φ '' C := fun h' => h (image_subset_range φ C h')
    have he : extendById φ (g s) =ᶠ[𝓝 x] id := by
      filter_upwards [(hC.image hemb.continuous).isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact extendById_of_notMem hemb hgC hy
    rw [he.mfderiv_eq, mfderiv_id]
    exact injective_id

include hφ hemb hbij hg hC hgC in
/-- The extension of an isotopy supported in a compact set moves a framed link in one step that
rests outside the embedded copy. -/
theorem FramedLink.exists_isPinnedStep_map_extendById (hg0 : ∀ q, g 0 q = q)
    (hinj : ∀ s, Injective (g s)) (himm : ∀ s q, Injective (fderiv ℝ (g s) q))
    (L : FramedLink I M) :
    ∃ L' : FramedLink I M, L.IsPinnedStep id (range φ) L' ∧
      L'.support = tangentMap I I (extendById φ (g 1)) '' L.support := by
  have hsm := contMDiff_extendById hφ hemb hbij hg hC hgC
  have hi := injective_extendById hemb hgC hinj
  have hd := injective_mfderiv_extendById hφ hemb hbij hg hC hgC himm
  have hfam := FramedLink.isSmoothFamily_map L hsm hi hd
  have h0 : extendById φ (g 0) = id := funext fun x => by
    by_cases h : x ∈ range φ
    · obtain ⟨q, rfl⟩ := h
      rw [extendById_apply hemb.injective, hg0]; rfl
    · exact extend_apply' _ _ _ h
  refine ⟨hfam.member 1, ⟨_, hfam, fun i t => ?_, rfl, fun i t => ?_⟩, ?_⟩
  · show tangentMap I I (extendById φ (g 0)) (L.band i t) = L.band i t
    rw [h0, tangentMap_id, id]
  · by_cases h : (L.band i t).proj ∈ φ '' C
    · obtain ⟨q, -, hq⟩ := h
      refine .inl fun a => ⟨g a q, ?_⟩
      show φ (g a q) = extendById φ (g a) (L.band i t).proj
      rw [← hq, extendById_apply hemb.injective]
    · refine .inr ?_
      filter_upwards [(L.contMDiff_curve i).continuous.continuousAt.eventually_mem
        ((hC.image hemb.continuous).isClosed.isOpen_compl.mem_nhds h)] with t' ht' a
      exact tangentMap_extendById_of_notMem hemb hC hgC ht'
  · simp only [FramedLink.support, FramedLink.IsSmoothFamily.member, image_iUnion, ← range_comp]
    rfl

include hφ hemb hbij hg hC hgC in
/-- An isotopy of the vector space supported in a compact set moves a framed link, agreeing with a
piece in the embedded copy outside that set, in one step that rests outside the copy. -/
theorem FramedLink.exists_isPinnedStep_extendById (hg0 : ∀ q, g 0 q = q)
    (hinj : ∀ s, Injective (g s)) (himm : ∀ s q, Injective (fderiv ℝ (g s) q))
    (L : FramedLink I M) {K : Set (TangentBundle I M)} {P : Set (TangentBundle 𝓘(ℝ, V) V)}
    (hK : ∀ p ∈ K, p.proj ∉ φ '' C) (hL : L.support = K ∪ tangentMap 𝓘(ℝ, V) I φ '' P) :
    ∃ L' : FramedLink I M, L.IsPinnedStep id (range φ) L' ∧ L'.support = K ∪
      tangentMap 𝓘(ℝ, V) I φ '' (tangentMap 𝓘(ℝ, V) 𝓘(ℝ, V) (g 1) '' P) := by
  obtain ⟨L', hstep, hsupp⟩ :=
    FramedLink.exists_isPinnedStep_map_extendById hφ hemb hbij hg hC hgC hg0 hinj himm L
  refine ⟨L', hstep, ?_⟩
  rw [hsupp, hL, Set.image_union, image_image, image_image]
  congr 1
  · exact (image_congr fun p hp => tangentMap_extendById_of_notMem hemb hC hgC (hK p hp)).trans
      (image_id' K)
  · exact image_congr fun p _ => tangentMap_extendById hφ hemb hbij hg hC hgC 1 p

include hφ hemb hbij hg hC hgC in
/-- An isotopy of the vector space supported in a compact set moves a framed link, agreeing with a
piece in the embedded copy outside that set, to an isotopic link. -/
theorem FramedLink.exists_isIsotopic_extendById (hg0 : ∀ q, g 0 q = q)
    (hinj : ∀ s, Injective (g s)) (himm : ∀ s q, Injective (fderiv ℝ (g s) q))
    (L : FramedLink I M) {K : Set (TangentBundle I M)} {P : Set (TangentBundle 𝓘(ℝ, V) V)}
    (hK : ∀ p ∈ K, p.proj ∉ φ '' C) (hL : L.support = K ∪ tangentMap 𝓘(ℝ, V) I φ '' P) :
    ∃ L' : FramedLink I M, L.IsIsotopic L' ∧ L'.support = K ∪
      tangentMap 𝓘(ℝ, V) I φ '' (tangentMap 𝓘(ℝ, V) 𝓘(ℝ, V) (g 1) '' P) := by
  obtain ⟨L', hstep, hsupp⟩ :=
    FramedLink.exists_isPinnedStep_extendById hφ hemb hbij hg hC hgC hg0 hinj himm L hK hL
  exact ⟨L', hstep.isIsotopic, hsupp⟩

end Family

end Canon
