/-
Triangulations of simple polyhedra without boundary are spine complexes, in normed spaces of any
dimension.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.GraphImage
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.LocalKinds
import Canon.Lemmas.HandleCalculus.LineField.Proofs.CutSurface
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.Transport
import Canon.Topology.PiecewiseLinear.SimplePolyhedron
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Triangulations of simple polyhedra as spine complexes

A finite triangulation of a simple polyhedron without boundary lives in the span of its
vertices, so the links of its vertices are circles, theta graphs or tetrahedral graphs, whatever
the ambient normed space.

## Main results

* `Canon.GluingSpines.IsSpineLink.image`: spine links under injective maps.
* `Canon.GluingSpines.isSpineComplex_of_isClosedPLSimplePolyhedron`: the complexes.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex
open Canon.Ends

namespace Canon.GluingSpines

section Image

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {f : α → β} (hf : Function.Injective f)
include hf

/-- An injective map of the vertices carries spine links to spine links. -/
theorem IsSpineLink.image {Γ : Finset (Finset α)} {n : ℕ} (h : IsSpineLink Γ n) :
    IsSpineLink (Γ.image (Finset.image f)) n where
  card_eq := Finset.forall_mem_image.2 fun e he ↦ by
    rw [Finset.card_image_of_injective _ hf, h.card_eq e he]
  nonempty := h.nonempty.image _
  connected := Finset.forall_mem_image.2 fun e he ↦ Finset.forall_mem_image.2 fun e' he' ↦
    (h.connected e he e' he').lift (Finset.image f) fun a b ⟨ha, hb, hab⟩ ↦
      ⟨Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ hb,
        by rw [← Finset.image_inter _ _ hf]; exact hab.image f⟩
  count := h.count
  card_branch := by
    rw [branchVertices_image (fun _ _ ↦ subset_univ _) hf.injOn,
      Finset.card_image_of_injective _ hf, h.card_branch]
  branch_three := by
    rw [branchVertices_image (fun _ _ ↦ subset_univ _) hf.injOn]
    exact Finset.forall_mem_image.2 fun x hx ↦ by
      rw [card_filter_image (fun _ _ ↦ subset_univ _) hf.injOn (mem_univ x), h.branch_three x hx]
  ends hn := Finset.forall_mem_image.2 fun e he ↦ by
    obtain ⟨a, b, hab, hends⟩ := h.ends hn e he
    exact ⟨f a, f b, hf.ne hab,
      by rw [arcEnds_image (fun _ _ ↦ subset_univ _) hf.injOn he, hends, image_pair]⟩
  joined := by
    rw [branchVertices_image (fun _ _ ↦ subset_univ _) hf.injOn]
    exact Finset.forall_mem_image.2 fun a ha ↦ Finset.forall_mem_image.2 fun b hb hab ↦ by
      obtain ⟨e, he, hends⟩ := h.joined a ha b hb fun h' ↦ hab (congrArg f h')
      exact ⟨_, Finset.mem_image_of_mem _ he,
        by rw [arcEnds_image (fun _ _ ↦ subset_univ _) hf.injOn he, hends, image_pair]⟩

end Image

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [DecidableEq E]

/-- A finite triangulation of a simple polyhedron without boundary is a spine complex. -/
theorem isSpineComplex_of_isClosedPLSimplePolyhedron {T : SimplicialComplex ℝ E}
    (hT : T.faces.Finite) (h : IsClosedPLSimplePolyhedron T.space) : IsSpineComplex T := by
  classical
  let V : Submodule ℝ E := Submodule.span ℝ T.vertices
  have hVfin : T.vertices.Finite := by
    rw [SimplicialComplex.vertices_eq]
    exact hT.biUnion fun s _ ↦ s.finite_toSet
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ hVfin
  have hTV : T.space ⊆ (V : Set E) := fun x hx ↦ by
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
    refine convexHull_min (fun v hv ↦ Submodule.subset_span ?_) V.convex hxs
    exact T.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  obtain ⟨π, hπ⟩ := Submodule.ClosedComplemented.of_finiteDimensional (𝕜 := ℝ) V
  have hJ : LeftInvOn V.subtypeL π T.space := fun x hx ↦
    congrArg Subtype.val (hπ ⟨x, hTV hx⟩)
  let T₀ : SimplicialComplex ℝ V := T.imageOfInjOn π.toLinearMap hJ.injOn
  obtain ⟨hfin, hback, -⟩ := HandleCalculus.transport_symm (W := T) (W' := T₀) hT rfl hJ
  have hcpt : IsCompact T.space := isCompact_space_of_finite_faces hT
  have hspace : T₀.space = π '' T.space := space_imageOfInjOn _ _ _
  have h₀ : IsClosedPLSimplePolyhedron T₀.space := by
    rw [hspace]
    refine ⟨h.1.image π, HandleCalculus.isCompactPolyhedron_image h.2.1 subset_rfl hJ, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (h.2.2 x hx).imp (HandleCalculus.isPLPointOfKind_image · hcpt subset_rfl hx hJ)
      (Or.imp (HandleCalculus.isPLPointOfKind_image · hcpt subset_rfl hx hJ)
        (HandleCalculus.isPLPointOfKind_image · hcpt subset_rfl hx hJ))
  have hK := isSpineComplex_of_isSimpleSpine hfin (HandleCalculus.LineField.isSimpleSpine_space hfin h₀)
  have hι : Function.Injective V.subtypeL := Subtype.val_injective
  refine ⟨hT, fun s hs ↦ ?_, fun s hs ↦ ?_, fun q hq ↦ ?_⟩
  · obtain ⟨s₀, hs₀, rfl⟩ := hback ▸ hs
    exact (Finset.card_image_of_injective _ hι).trans_le (hK.card_le s₀ hs₀)
  · obtain ⟨s₀, hs₀, rfl⟩ := hback ▸ hs
    obtain ⟨t, ht, hst, htc⟩ := hK.exists_triangle s₀ hs₀
    exact ⟨_, hback ▸ mem_image_of_mem _ ht, Finset.image_subset_image hst,
      by rw [Finset.card_image_of_injective _ hι, htc]⟩
  · obtain ⟨s₀, hs₀, hsq⟩ := hback ▸ hq
    obtain ⟨q₀, hq₀, rfl⟩ : ∃ q₀ ∈ s₀, V.subtypeL q₀ = q :=
      Finset.mem_image.1 (hsq.symm ▸ Finset.mem_singleton_self q)
    obtain ⟨n, hn⟩ := hK.link q₀
      (T₀.down_closed hs₀ (Finset.singleton_subset_iff.2 hq₀) (Finset.singleton_nonempty q₀))
    refine ⟨n, ?_⟩
    convert hn.image hι using 1
    ext f
    simp only [linkEdges, Finset.mem_image, Finset.mem_filter, mem_topFaces, hback, mem_image]
    constructor
    · rintro ⟨_, ⟨⟨⟨t, ht, rfl⟩, hc⟩, hq⟩, rfl⟩
      exact ⟨_, ⟨t, ⟨⟨ht, by rwa [Finset.card_image_of_injective _ hι] at hc⟩,
        hι.mem_finset_image.1 hq⟩, rfl⟩, (Finset.image_erase hι _ _)⟩
    · rintro ⟨_, ⟨t, ⟨⟨ht, hc⟩, hq⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨⟨⟨t, ht, rfl⟩, by rwa [Finset.card_image_of_injective _ hι]⟩,
        Finset.mem_image_of_mem _ hq⟩, (Finset.image_erase hι _ _).symm⟩

end Canon.GluingSpines
