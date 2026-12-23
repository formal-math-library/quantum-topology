import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.EdgeCount
import Canon.Other.Proofs.Skein.QuantumTrace.Axioms

/-!
# The edge under an end of a tangle

On a triangulated surface every end of a tangle lies over exactly one edge.

## Main definitions

* `Canon.IdealTriangulation.endEdge`: the edge under an end.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.IdealTriangulation

open Skein

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- A boundary point that is not marked lies on an edge. -/
lemma exists_edge_of_isBoundaryPoint {x : S.punctured} (hx : (𝓡∂ 2).IsBoundaryPoint x) :
    ∃ i, (x : S.carrier) ∈ (T.edge i).inner := by
  have hb := (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 hx
  rcases T.cover x.1 with h | h | ⟨f, z, hz, e⟩
  · exact absurd h x.2
  · exact h
  · exact absurd hb fun hb =>
      (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (e ▸ T.face_mem_interior f hz) hb

/-- Every end of a tangle lies over an edge. -/
lemma exists_endOnEdge (α : Tangle S.punctured) (p : α.End) : ∃ i, T.EndOnEdge α p i :=
  T.exists_edge_of_isBoundaryPoint (α.isTangleBand.end_boundary p.1 p.2)

/-- An end lies over one edge only. -/
lemma endOnEdge_unique {α : Tangle S.punctured} {p : α.End} {i j : Fin T.numEdges}
    (hi : T.EndOnEdge α p i) (hj : T.EndOnEdge α p j) : i = j := by
  by_contra h
  exact Set.disjoint_left.1 (T.edge_disjoint h) hi hj

/-- The edge under an end. -/
def endEdge (α : Tangle S.punctured) (p : α.End) : Fin T.numEdges :=
  (T.exists_endOnEdge α p).choose

/-- An end lies over its edge. -/
lemma endOnEdge_endEdge (α : Tangle S.punctured) (p : α.End) :
    T.EndOnEdge α p (T.endEdge α p) :=
  (T.exists_endOnEdge α p).choose_spec

/-- The edge under an end is the one it lies over. -/
lemma endEdge_eq_iff {α : Tangle S.punctured} {p : α.End} {i : Fin T.numEdges} :
    T.endEdge α p = i ↔ T.EndOnEdge α p i :=
  ⟨fun h => h ▸ T.endOnEdge_endEdge α p, T.endOnEdge_unique (T.endOnEdge_endEdge α p)⟩

end Canon.IdealTriangulation
