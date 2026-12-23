/-
An edge of the graph of elementary moves which only an S-move gives.
-/
import Canon.Surface.LegoGraph
import Canon.BordismPresentation.GenusZero.Witnesses.SMoveNotPlanar

/-!
# An edge which only an S-move gives

The edge of the one-holed torus from the standard marking along its S-move, read without the
graph of planar moves.

* `Surface.SMoveEdgeWitness.exists_adj_by_sMove`: the edge.
-/

open scoped Manifold ContDiff
open Set Surface

noncomputable section

namespace Surface.SMoveEdgeWitness

open BordismPresentation.OneHoledTorus (eSurface)

/-- On the one-holed torus two vertices are adjacent although no twist, braiding or fusion leads
from either to the other. -/
theorem exists_adj_by_sMove :
    ∃ a b : StandardMarkingClass eSurface, (legoGraph eSurface).Adj a b ∧
      ∀ M N : Marking eSurface,
        M.toClass = a.1 ∧ N.toClass = b.1 ∨ M.toClass = b.1 ∧ N.toClass = a.1 →
          ¬ (M.IsTwistMove N ∨ M.IsBraidingMove N ∨ M.IsFusionMove N) := by
  obtain ⟨a, b, hab, hne⟩ := BordismPresentation.SMoveNotPlanar.exists_legoGraph_adj_not_adj
  refine ⟨a, b, hab, fun M N h hm => hne ?_⟩
  refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨hab.ne, ?_⟩
  rcases h with ⟨hM, hN⟩ | ⟨hM, hN⟩
  · exact Or.inl ⟨M, N, hM, hN, hm⟩
  · exact Or.inr ⟨M, N, hM, hN, hm⟩

end Surface.SMoveEdgeWitness
