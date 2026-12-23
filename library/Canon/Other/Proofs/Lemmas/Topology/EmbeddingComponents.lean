import Mathlib.Topology.Connected.Basic

/-!
# Components under an embedding

An embedding carries the component of a point in a set onto the component of its image in the
image of the set.

## Main results

* `Topology.IsEmbedding.image_connectedComponentIn`
-/

open Set

/-- An embedding carries components to components. -/
theorem Topology.IsEmbedding.image_connectedComponentIn {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : Topology.IsEmbedding f) {s : Set X} {x : X}
    (hx : x ∈ s) : f '' connectedComponentIn s x = connectedComponentIn (f '' s) (f x) := by
  refine (hf.continuous.continuousOn.image_connectedComponentIn_subset hx).antisymm fun y hy => ?_
  obtain ⟨z, hz, rfl⟩ := connectedComponentIn_subset _ _ hy
  have hp : IsPreconnected (f ⁻¹' connectedComponentIn (f '' s) (f x) ∩ s) :=
    hf.isInducing.isPreconnected_image.1 (by
      rw [image_preimage_inter, inter_eq_self_of_subset_left (connectedComponentIn_subset _ _)]
      exact isPreconnected_connectedComponentIn)
  exact mem_image_of_mem f (hp.subset_connectedComponentIn
    ⟨mem_connectedComponentIn (mem_image_of_mem f hx), hx⟩ inter_subset_right ⟨hy, hz⟩)

