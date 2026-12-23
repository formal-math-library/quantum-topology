import Canon.Other.Proofs.Skein.FramedLink
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The components of a framed link as connected components

In a Hausdorff manifold the curves of a framed link are exactly the connected components of the
set that it covers, so a disjoint union has the components of both links.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.FramedLink

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

omit [T2Space M] in
lemma continuous_curve (L : FramedLink I M) (i : Fin L.numComponents) :
    Continuous (L.curve i) :=
  (L.isFramedLinkBand.contMDiff_proj i).continuous

omit [T2Space M] in
lemma image_eq_iUnion (L : FramedLink I M) : L.image = ⋃ i, Set.range (L.curve i) := by
  ext x
  simp [mem_image, curve]

omit [T2Space M] in
lemma disjoint_range_curve (L : FramedLink I M) {i j : Fin L.numComponents} (h : i ≠ j) :
    Disjoint (Set.range (L.curve i)) (Set.range (L.curve j)) := by
  rw [Set.disjoint_left]
  rintro x ⟨s, rfl⟩ ⟨t, ht⟩
  exact h (L.isFramedLinkBand.injective i j s t ht.symm).1

omit [T2Space M] in
lemma isCompact_range_curve (L : FramedLink I M) (i : Fin L.numComponents) :
    IsCompact (Set.range (L.curve i)) :=
  Function.Periodic.compact_of_continuous
    (fun t => congrArg Bundle.TotalSpace.proj (L.isFramedLinkBand.periodic i t))
    one_ne_zero (L.continuous_curve i)

/-- The range of a component is the connected component of the image at any of its points. -/
theorem connectedComponentIn_image (L : FramedLink I M) (i : Fin L.numComponents) (t : ℝ) :
    connectedComponentIn L.image (L.curve i t) = Set.range (L.curve i) := by
  have hsub : Set.range (L.curve i) ⊆ L.image := by
    rw [image_eq_iUnion]
    exact Set.subset_iUnion (fun i => Set.range (L.curve i)) i
  refine Set.Subset.antisymm ?_
    ((isConnected_range (L.continuous_curve i)).isPreconnected.subset_connectedComponentIn
      ⟨t, rfl⟩ hsub)
  intro x hx
  by_contra hxi
  let rest := ⋃ j ∈ {j | j ≠ i}, Set.range (L.curve j)
  have hcl : IsClosed rest :=
    (Set.toFinite _).isClosed_biUnion fun j _ => (L.isCompact_range_curve j).isClosed
  have hcover : connectedComponentIn L.image (L.curve i t) ⊆ Set.range (L.curve i) ∪ rest := by
    refine (connectedComponentIn_subset _ _).trans ?_
    rw [image_eq_iUnion]
    refine Set.iUnion_subset fun j => ?_
    by_cases h : j = i
    · rw [h]; exact Set.subset_union_left
    · exact Set.subset_union_of_subset_right
        (Set.subset_biUnion_of_mem (u := fun j => Set.range (L.curve j))
          (show j ∈ {j | j ≠ i} from h)) _
  obtain ⟨y, -, hy₁, hy₂⟩ := (isPreconnected_closed_iff.mp isPreconnected_connectedComponentIn)
    _ _ (L.isCompact_range_curve i).isClosed hcl hcover
    ⟨_, mem_connectedComponentIn (hsub ⟨t, rfl⟩), t, rfl⟩
    ⟨x, hx, (hcover hx).resolve_left hxi⟩
  obtain ⟨j, hj, hy₂⟩ := Set.mem_iUnion₂.mp hy₂
  exact Set.disjoint_left.mp (L.disjoint_range_curve (Ne.symm hj)) hy₁ hy₂

/-- Two framed links that cover the same set have correspondingly many components with the same
ranges. -/
theorem exists_equiv_of_image_eq {L L' : FramedLink I M} (h : L.image = L'.image) :
    ∃ e : Fin L.numComponents ≃ Fin L'.numComponents,
      ∀ i, Set.range (L'.curve (e i)) = Set.range (L.curve i) := by
  have key : ∀ (A B : FramedLink I M), A.image = B.image → ∀ i, ∃ j,
      Set.range (B.curve j) = Set.range (A.curve i) := by
    intro A B hAB i
    have hmem : A.curve i 0 ∈ B.image := by
      rw [← hAB, image_eq_iUnion]; exact Set.mem_iUnion.mpr ⟨i, 0, rfl⟩
    rw [image_eq_iUnion] at hmem
    obtain ⟨j, s, hs⟩ := Set.mem_iUnion.mp hmem
    exact ⟨j, by rw [← connectedComponentIn_image B j s, ← connectedComponentIn_image A i 0,
      hs, hAB]⟩
  have inj : ∀ (A : FramedLink I M) i j, Set.range (A.curve i) = Set.range (A.curve j) → i = j := by
    intro A i j hij
    by_contra hne
    have : A.curve i 0 ∈ Set.range (A.curve j) := hij ▸ ⟨0, rfl⟩
    exact Set.disjoint_left.mp (A.disjoint_range_curve hne) ⟨0, rfl⟩ this
  choose f hf using key L L' h
  choose g hg using key L' L h.symm
  exact ⟨⟨f, g, fun i => inj L _ _ ((hg _).trans (hf i)), fun j =>
      inj L' _ _ ((hf _).trans (hg j))⟩,
    hf⟩

omit [T2Space M] in
lemma image_eq_union_of_isDisjointUnion {L₁ L₂ L : FramedLink I M}
    (h : L₁.IsDisjointUnion L₂ L) : L.image = L₁.image ∪ L₂.image := by
  rw [image, h.2, Set.image_union]; rfl

/-- A disjoint union has the components of both links. -/
theorem numComponents_of_isDisjointUnion {L₁ L₂ L : FramedLink I M}
    (h : L₁.IsDisjointUnion L₂ L) :
    L.numComponents = L₁.numComponents + L₂.numComponents := by
  obtain ⟨e, -⟩ := exists_equiv_of_image_eq (L := L) (L' := L₁.union L₂ h.1) (by
    rw [image_eq_union_of_isDisjointUnion h,
      image_eq_union_of_isDisjointUnion (L₁.isDisjointUnion_union L₂ h.1)])
  exact Fin.equiv_iff_eq.mp ⟨e⟩

/-- A link has as many components as there are sets in a cover of its points by disjoint
nonempty closed connected sets. -/
theorem numComponents_eq_card (L : FramedLink I M) {K : Type*} [Finite K] {Z : K → Set M}
    (hcl : ∀ k, IsClosed (Z k)) (hconn : ∀ k, IsPreconnected (Z k))
    (hne : ∀ k, (Z k).Nonempty) (hdisj : Pairwise (Function.onFun Disjoint Z))
    (hcover : L.image = ⋃ k, Z k) : L.numComponents = Nat.card K := by
  have hsub : ∀ k, Z k ⊆ L.image := fun k => hcover.symm ▸ subset_iUnion Z k
  have hone : ∀ i, ∃ k, range (L.curve i) ⊆ Z k := fun i => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hcover.subset (L.proj_band_mem_image i 0))
    refine ⟨k, ?_⟩
    rintro _ ⟨t, rfl⟩
    by_contra hn
    obtain ⟨x, hx, hxk, hxr⟩ := isPreconnected_closed_iff.1
      (isConnected_range (L.continuous_curve i)).isPreconnected (Z k) (⋃ j ∈ {j | j ≠ k}, Z j)
      (hcl k) ((Set.toFinite _).isClosed_biUnion fun j _ => hcl j)
      (by
        rintro _ ⟨u, rfl⟩
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover.subset (L.proj_band_mem_image i u))
        by_cases e : j = k
        exacts [.inl (e ▸ hj), .inr (mem_iUnion₂.2 ⟨j, e, hj⟩)])
      ⟨_, ⟨0, rfl⟩, hk⟩ (by
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover.subset (L.proj_band_mem_image i t))
        exact ⟨_, ⟨t, rfl⟩, mem_iUnion₂.2 ⟨j, fun e => hn (e ▸ hj), hj⟩⟩)
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hxr
    exact disjoint_left.1 (hdisj hj) hxj hxk
  choose f hf using hone
  rw [← Nat.card_fin L.numComponents]
  refine Nat.card_eq_of_bijective f ⟨fun i j e => ?_, fun k => ?_⟩
  · have h : L.curve j 0 ∈ connectedComponentIn L.image (L.curve i 0) :=
      (hconn (f i)).subset_connectedComponentIn (hf i ⟨0, rfl⟩) (hsub _) (e ▸ hf j ⟨0, rfl⟩)
    rw [L.connectedComponentIn_image i 0] at h
    obtain ⟨t, ht⟩ := h
    exact (L.isFramedLinkBand.injective i j t 0 ht).1
  · obtain ⟨y, hy⟩ := hne k
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 (hsub k hy)
    refine ⟨i, ?_⟩
    by_contra hn
    exact disjoint_left.1 (hdisj hn) (hf i ⟨t, rfl⟩) hy

end Canon.FramedLink
