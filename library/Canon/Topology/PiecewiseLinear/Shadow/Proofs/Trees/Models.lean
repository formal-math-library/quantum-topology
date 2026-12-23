/-
From model charts at all points to simple polyhedra that are locally flat.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.SkeletonModel
import Canon.Topology.PiecewiseLinear.LocallyFlat
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.PlateCharts
import Canon.Topology.PiecewiseLinear.SimplePolyhedron

/-!
# Simple polyhedra from model charts

The five models of a simple polyhedron with boundary are compact polyhedra in the cube, so that a
compact polyhedron with a model chart at each of its points is simple and locally flat.

## Main results

* `HandleCalculus.Shadow.isCompactPolyhedron_models`: the five models are compact polyhedra.
* `HandleCalculus.Shadow.isPLSimplePolyhedron_of_isLocalModel`.
-/

noncomputable section

open Set Topology Geometry Geometry.SimplicialComplex SpineModel

namespace HandleCalculus.Shadow

/-- The five models are compact polyhedra in the cube. -/
theorem isCompactPolyhedron_models {m : Set (Fin 3 → ℝ)} (hm : m ∈ shadowModels) :
    IsCompactPolyhedron m ∧ m ⊆ Icc (-1) 1 := by
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact ⟨disc_eq_Icc ▸ isCompactPolyhedron_Icc _ _, modelCone_disc.subset_cube⟩
  · exact ⟨isCompactPolyhedron_wings.1, modelCone_tripleLine.subset_cube⟩
  · obtain ⟨Λ, -, -, hfin, -⟩ := exists_weights
    exact ⟨⟨coneComplex, hfin, space_coneComplex⟩, modelCone_vertexCone.subset_cube⟩
  · exact ⟨halfDisc_eq_Icc ▸ isCompactPolyhedron_Icc _ _, modelCone_halfDisc.subset_cube⟩
  · exact ⟨isCompactPolyhedron_wings.2, modelCone_tripleLineEnd.subset_cube⟩

/-- A nonempty compact polyhedron with a model chart at each point is a simple polyhedron, locally
flat in the ambient set. -/
theorem isPLSimplePolyhedron_of_isLocalModel {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {X W : Set E} (hne : X.Nonempty) (hX : IsCompactPolyhedron X) (hXW : X ⊆ W)
    (h : ∀ x ∈ X, ∃ m ∈ shadowModels, IsLocalModel X W m x) :
    IsPLSimplePolyhedron X ∧ IsLocallyFlatInHyperplane X W := by
  refine ⟨⟨hne, hX, fun x hx => ?_⟩, isLocallyFlatInHyperplane_of_isLocalModel fun x hx =>
    (h x hx).imp fun m hm => hm.2⟩
  obtain ⟨m, hm, hloc⟩ := h x hx
  have hkind := hloc.isPLPointOfKind (isCompactPolyhedron_models hm).1
    (isCompactPolyhedron_models hm).2 hXW
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl hkind
  · exact Or.inr (Or.inl hkind)
  · exact Or.inr (Or.inr (Or.inl hkind))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hkind)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hkind)))

end HandleCalculus.Shadow
