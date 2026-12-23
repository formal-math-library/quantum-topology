/-
Homeomorphisms keep special polyhedra.
-/
import Canon.Models.TetrahedralCone

/-!
# Special polyhedra and homeomorphisms

A homeomorphism keeps the kinds of points of a polyhedron, so it carries the singular set and the
vertices along, and with them the regions and the edges.

## Main results

* `SpinePointKinds.isSpecialPolyhedron_of_homeomorph`: a space homeomorphic to a special polyhedron
  is one.
-/

noncomputable section

open Set Topology SpineModel

namespace SpinePointKinds

/-- Special polyhedra are preserved by homeomorphisms onto compact Hausdorff spaces. -/
theorem isSpecialPolyhedron_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : Y ≃ₜ X) (h : IsSpecialPolyhedron X) : IsSpecialPolyhedron Y := by
  obtain ⟨⟨hne, hc, ht, hk⟩, hR, hE⟩ := h
  have := hc; have := ht
  have hY : T2Space Y := e.symm.t2Space
  have k1 : ∀ y, IsSpinePointOfKind X disc (e y) ↔ IsSpinePointOfKind Y disc y := fun y =>
    kind_openEmbedding_iff e.isOpenEmbedding isConeModel_disc y
  have k2 : ∀ y, IsSpinePointOfKind X tripleLine (e y) ↔ IsSpinePointOfKind Y tripleLine y :=
    fun y => kind_openEmbedding_iff e.isOpenEmbedding
      TetrahedralCone.isConeModel_tripleLine y
  have k3 : ∀ y, IsSpinePointOfKind X vertexCone (e y) ↔ IsSpinePointOfKind Y vertexCone y :=
    fun y => kind_openEmbedding_iff e.isOpenEmbedding
      TetrahedralCone.isConeModel_vertexCone y
  have hS : e '' spineSingularSet Y = spineSingularSet X := by
    ext x
    rw [← e.apply_symm_apply x, e.injective.mem_set_image]
    simp only [spineSingularSet, mem_ofPred_eq, k2, k3]
  have hV : e '' spineVertices Y = spineVertices X := by
    ext x
    rw [← e.apply_symm_apply x, e.injective.mem_set_image]
    simp only [spineVertices, mem_ofPred_eq, k3]
  refine ⟨⟨hne.map e.symm, e.symm.compactSpace, hY, fun y => ?_⟩, fun y hy => ?_, fun y hy => ?_⟩
  · rw [← k1, ← k2, ← k3]
    exact hk (e y)
  · have hey : e y ∈ (spineSingularSet X)ᶜ := by
      rwa [← hS, mem_compl_iff, e.injective.mem_set_image]
    obtain ⟨f⟩ := hR _ hey
    have := Homeomorph.image_connectedComponentIn e hy
    rw [image_compl_eq e.bijective, hS] at this
    exact ⟨((e.image _).trans (Homeomorph.setCongr this)).trans f⟩
  · have hey : e y ∈ spineSingularSet X \ spineVertices X := by
      rw [← hS, ← hV, ← image_sdiff e.injective]
      exact mem_image_of_mem e hy
    obtain ⟨f⟩ := hE _ hey
    have := Homeomorph.image_connectedComponentIn e hy
    rw [image_sdiff e.injective, hS, hV] at this
    exact ⟨((e.image _).trans (Homeomorph.setCongr this)).trans f⟩

end SpinePointKinds
