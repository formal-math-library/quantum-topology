/-
Proof that strict angle structures imply 1-efficiency.
-/
import Canon.Lemmas.SpineCalculus.StrictAngle
import Canon.SpineCalculus.AngleStructure.Statements

/-!
# Strict angle structures imply 1-efficiency: the proof

The angle at an edge depends only on its pair of opposite edges, and the three edges at a vertex
meet the three pairs once each.  So a strict angle structure gives positive angles at the pairs
with sum `π` in every tetrahedron and `2π` around every edge.
-/

noncomputable section

open Finset TuraevViro

namespace SpineCalculus

/-- Ideal triangulations with strict angle structures are 1-efficient.

Route: the angles of the discs of a normal surface count its Euler characteristic
(`mul_eulerChar_eq_neg_angles`), and a connected surface without quadrilaterals is a vertex link
(`exists_isVertexLink_of_isConnected`); `isOneEfficient_of_pos_angles` combines them for positive
angles at the pairs of opposite edges.  The hypotheses on the manifold are not used: with a
strict angle structure every vertex link has Euler characteristic zero. -/
theorem isOneEfficient_of_strictAngleStructure_proved {M : Type*} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    (_ho : Nonempty (TopManifold.Orientation 3 M)) {r : ℕ} (_hr : 0 < r)
    (_hM : Nonempty (Manifold3.BoundaryTori M r)) (T : GluedTetrahedra M) (_hT : T.IsIdeal)
    (hα : Nonempty (StrictAngleStructure T)) : T.IsOneEfficient := by
  classical
  obtain ⟨α⟩ := hα
  -- The edges at the vertex `0` represent the three pairs of opposite edges.
  let rep : Fin 3 → TetEdge :=
    ![TetEdge.mk' 0 1 (by decide), TetEdge.mk' 0 2 (by decide), TetEdge.mk' 0 3 (by decide)]
  have hrep : ∀ s : TetEdge, rep s.parameterIndex = s ∨ Disjoint (rep s.parameterIndex).1 s.1 := by
    decide
  have hstar : ({s | (0 : Fin 4) ∈ s.1} : Finset TetEdge) = univ.image rep ∧
      Function.Injective rep := by decide
  refine isOneEfficient_of_pos_angles Real.pi (fun t j => α.angle t (rep j))
    (fun t j => (α.angle_mem t _).1) (fun t => ?_) fun e => ?_
  · rw [← α.sum_vertex t 0, hstar.1, sum_image hstar.2.injOn]
  · rw [sum_edgeCount_mul, ← α.sum_edge e, sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun t _ => ?_
    rw [← sum_filter]
    exact sum_congr rfl fun s _ =>
      (hrep s).elim (fun h => by rw [h]) (α.angle_opposite t _ _)

end SpineCalculus

end
