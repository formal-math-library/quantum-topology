/-
The mirror image of a trivalent ribbon graph.
-/
import Canon.FockGoncharov.RibbonGraph

/-!
# The mirror image of a trivalent ribbon graph

A trivalent ribbon graph on an oriented surface is turned into its mirror image when the orientation
of the surface is reversed.

## Main definition

* `Published2.TrivalentRibbonGraph.mirror Γ`: the mirror image of `Γ`.
-/

namespace Published2

namespace TrivalentRibbonGraph

/-- The *mirror image* of a trivalent ribbon graph `Γ`: the graph with the same edges and vertices
and the opposite cyclic order at every vertex.

See more: standard textbooks -/
def mirror {E : Type*} (Γ : FockGoncharov.TrivalentRibbonGraph E) :
    FockGoncharov.TrivalentRibbonGraph E where
  rot := Γ.rot.symm
  rot_rot_rot d := by
    simp only [Equiv.symm_apply_eq, Γ.rot_rot_rot]
  rot_ne d h := Γ.rot_ne d (Γ.rot.symm_apply_eq.1 h).symm

end TrivalentRibbonGraph

end Published2
