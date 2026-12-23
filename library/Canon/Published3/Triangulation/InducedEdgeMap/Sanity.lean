/-
Tests for the map of edges induced by a combinatorial isomorphism.
-/
import Canon.Lemmas.TuraevViro.GluingExamples
import Canon.Published3.Triangulation.InducedEdgeMap
import Canon.Published3.Triangulation.OrientedIsomorphism

/-!
# Tests for the induced map of edges

* It is a bijection, with the map induced by the inverse isomorphism as its inverse, and keeps the
  valence of an edge.
* A symmetry of the figure-eight triangulation exchanges its two edges.
* Values on the six edges of the doubled tetrahedron.
-/

namespace Published3.TriangulationIso.EdgeTests

open Equiv TuraevViro TuraevViro.GluedTetrahedra TuraevViro.IdealExamples

variable {M M' : Type} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'}

/-- The image of an edge with given ends in a tetrahedron. -/
theorem edgeMap_edge (φ : TriangulationIso T T') (t : T.Tet) (a b : Fin 4) (h : a ≠ b) :
    φ.edgeMap (T.edge t (TetEdge.mk' a b h)) = T'.edge (φ.tet t)
      (TetEdge.mk' (φ.vertex t a) (φ.vertex t b) ((φ.vertex t).injective.ne h)) :=
  congrArg (T'.edge (φ.tet t)) (Subtype.ext (by simp [TetEdge.map, TetEdge.mk']))

/-- The inverse isomorphism induces the inverse map. -/
theorem symm_edgeMap_edgeMap (φ : TriangulationIso T T') (e : T.Edge) :
    φ.symm.edgeMap (φ.edgeMap e) = e := by
  obtain ⟨t, s⟩ := e
  refine congrArg (Quot.mk _) (Prod.ext (φ.tet.symm_apply_apply t) (Subtype.ext ?_))
  simp [TetEdge.map, Finset.image_image]

/-- The induced map is a bijection. -/
theorem bijective_edgeMap (φ : TriangulationIso T T') : Function.Bijective φ.edgeMap := by
  refine ⟨Function.LeftInverse.injective (symm_edgeMap_edgeMap φ), fun e => ⟨φ.symm.edgeMap e, ?_⟩⟩
  obtain ⟨t, s⟩ := e
  obtain ⟨t, rfl⟩ := φ.tet.surjective t
  refine congrArg (Quot.mk _) (Prod.ext (by simp) (Subtype.ext ?_))
  simp [TetEdge.map, Finset.image_image]

/-- Isomorphic triangulations have the same number of edges. -/
theorem card_edge_eq (φ : TriangulationIso T T') : Fintype.card T.Edge = Fintype.card T'.Edge :=
  Fintype.card_of_bijective (bijective_edgeMap φ)

/-- An edge and its image are carried by equally many edges of tetrahedra. -/
theorem valence_edgeMap (φ : TriangulationIso T T') (e : T.Edge) :
    Nat.card {x : T'.Tet × TetEdge // T'.edge x.1 x.2 = φ.edgeMap e} =
      Nat.card {x : T.Tet × TetEdge // T.edge x.1 x.2 = e} := by
  let f : T.Tet × TetEdge ≃ T'.Tet × TetEdge :=
    (Equiv.sigmaEquivProd _ _).symm.trans ((φ.tet.sigmaCongr fun t => TetEdge.map (φ.vertex t)).trans
      (Equiv.sigmaEquivProd _ _))
  refine (Nat.card_congr (f.subtypeEquiv fun x => ?_)).symm
  rw [← (bijective_edgeMap φ).1.eq_iff]
  rfl

/-- A symmetry of the figure-eight triangulation that keeps both tetrahedra exchanges the two
edges. -/
theorem exists_edgeMap_ne : ∃ φ : TriangulationIso figureEight figureEight,
    (∀ t, φ.tet t = t) ∧
      φ.edgeMap (figureEight.edge false ⟨{0, 1}, rfl⟩) = figureEight.edge false ⟨{0, 2}, rfl⟩ := by
  refine ⟨⟨Equiv.refl _, fun t => if t then figureEightPerm 2 else figureEightPerm 1,
    fun _ _ => Iff.rfl, ?_, ?_⟩, fun _ => rfl, ?_⟩
  · decide +kernel
  · decide +kernel
  · exact (edge_figureEight_eq_iff _ _ _ _).2 (by decide +kernel)

/-- An isomorphism of the doubled tetrahedron onto itself that sends the vertex `0` to `1` and the
vertex `1` to `2` sends the edge from `0` to `1` to the edge from `1` to `2`. -/
theorem edgeMap_doubled (φ : TriangulationIso doubled doubled) (h0 : φ.vertex false 0 = 1)
    (h1 : φ.vertex false 1 = 2) :
    φ.edgeMap (doubled.edge false ⟨{0, 1}, rfl⟩) = doubled.edge false ⟨{1, 2}, rfl⟩ :=
  (edge_doubled_eq_iff _ _ _ _).2 (Subtype.ext (by simp [TetEdge.map, h0, h1]))

end Published3.TriangulationIso.EdgeTests
