import Canon.Other.Proofs.Lemmas.Manifold.SideCollarBoundary
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram.Circles

/-!
# The two bodies are manifolds with boundary

In a triangulated three-manifold without boundary, once the middle level is a surface, each of the
two bodies is a manifold with boundary the middle level, by the collar of that level.

## Main results

* `isTopologicalManifoldWithBoundary_lowerBody`, `isTopologicalManifoldWithBoundary_upperBody`
-/

noncomputable section

open Set Topology

namespace Canon.Kuperberg.TriangulationDiagram

variable {V : Type} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V}
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Surface T)] {M : Type*} [TopologicalSpace M]
  (f : geometricRealization T.toAbstractSimplicialComplex ≃ₜ M)
  (hb : manifoldBoundary 3 M = ∅)
include f hb

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Surface T)] in
theorem manifoldInterior_realization :
    manifoldInterior 3 (geometricRealization T.toAbstractSimplicialComplex) = univ := by
  rw [← image_manifoldInterior f.symm, manifoldBoundary_eq_empty_iff.1 hb, image_univ,
    f.symm.surjective.range_eq]

/-- The body near the triangles and tetrahedra is a manifold with boundary the middle level. -/
theorem isTopologicalManifoldWithBoundary_lowerBody :
    IsTopologicalManifoldWithBoundary 3 (lowerBody T) ∧
      Subtype.val '' manifoldBoundary 3 (lowerBody T) = lowerBody T ∩ upperBody T := by
  rw [← range_collar_zero]
  refine isTopologicalManifoldWithBoundary_of_sideCollar (manifoldInterior_realization f hb)
    isOpenEmbedding_collar collar_mem_lowerBody_iff ?_
  rw [range_collar_zero, sdiff_self_inter]
  convert (isOpen_compl_iff.2 isClosed_upperBody : IsOpen (upperBody T)ᶜ) using 1
  ext x
  have := eq_univ_iff_forall.1 (lowerBody_union_upperBody (T := T)) x
  simp only [Set.mem_sdiff, mem_compl_iff, mem_union] at *
  tauto

/-- The body near the vertices and edges is a manifold with boundary the middle level. -/
theorem isTopologicalManifoldWithBoundary_upperBody :
    IsTopologicalManifoldWithBoundary 3 (upperBody T) ∧
      Subtype.val '' manifoldBoundary 3 (upperBody T) = lowerBody T ∩ upperBody T := by
  set C : Surface T × ℝ → geometricRealization T.toAbstractSimplicialComplex :=
    collar T ∘ (Homeomorph.refl (Surface T)).prodCongr (Homeomorph.neg ℝ)
  have hrange : (range fun s : Surface T => C (s, 0)) = lowerBody T ∩ upperBody T := by
    simp [C, range_collar_zero]
  rw [← hrange]
  refine isTopologicalManifoldWithBoundary_of_sideCollar (manifoldInterior_realization f hb)
    (isOpenEmbedding_collar.comp (Homeomorph.isOpenEmbedding _))
    (fun p => by simp [collar_mem_upperBody_iff]) ?_
  rw [hrange, inter_comm, sdiff_self_inter]
  convert (isOpen_compl_iff.2 isClosed_lowerBody : IsOpen (lowerBody T)ᶜ) using 1
  ext x
  have := eq_univ_iff_forall.1 (lowerBody_union_upperBody (T := T)) x
  simp only [Set.mem_sdiff, mem_compl_iff, mem_union] at *
  tauto

end Canon.Kuperberg.TriangulationDiagram

end
