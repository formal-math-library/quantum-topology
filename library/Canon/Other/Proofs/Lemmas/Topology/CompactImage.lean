import Mathlib.Topology.Compactness.LocallyCompact

/-!
# Compact sets in the image of an open map
-/

open Set Topology

namespace Canon

/-- An open map from a locally compact space sends some compact set onto a given compact part of
its image. -/
theorem exists_isCompact_subset_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [WeaklyLocallyCompactSpace X] {f : X → Y} (hf : IsOpenMap f) {K : Set Y} (hK : IsCompact K)
    (hKf : K ⊆ range f) : ∃ L, IsCompact L ∧ K ⊆ f '' L := by
  choose L hL hLx using fun x : X => exists_compact_mem_nhds x
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x => f '' interior (L x))
    (fun x => hf _ isOpen_interior) fun y hy => by
      obtain ⟨x, rfl⟩ := hKf hy
      exact mem_iUnion.2 ⟨x, x, mem_interior_iff_mem_nhds.2 (hLx x), rfl⟩
  refine ⟨⋃ x ∈ t, L x, t.isCompact_biUnion fun x _ => hL x, fun y hy => ?_⟩
  obtain ⟨x, hx, w, hw, rfl⟩ := mem_iUnion₂.1 (ht hy)
  exact ⟨w, mem_iUnion₂.2 ⟨x, hx, interior_subset hw⟩, rfl⟩

end Canon
