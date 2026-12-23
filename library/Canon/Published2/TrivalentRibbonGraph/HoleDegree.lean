/-
The degree of a hole of a trivalent ribbon graph.
-/
import Canon.FockGoncharov.RibbonGraph
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The degree of a hole

The holes of the surface of a trivalent ribbon graph correspond to its faces. The degree of a face
is the number of its sides.

## Main definition

* `Published2.TrivalentRibbonGraph.holeDegree Γ p`: the degree of the hole `p`.
-/

namespace Published2

namespace TrivalentRibbonGraph

/-- The *degree* of a hole `p` of a trivalent ribbon graph `Γ`: the number of oriented edges of the
face path that runs around `p`. An edge with `p` on both sides counts twice.

See more: standard textbooks
Convention: the degree of an infinite face path, which only an infinite graph can have, is `0`. -/
noncomputable def holeDegree {E : Type*} (Γ : FockGoncharov.TrivalentRibbonGraph E) (p : Γ.Hole) : ℕ :=
  Nat.card {d : E × Bool // Γ.hole d = p}

end TrivalentRibbonGraph

end Published2
