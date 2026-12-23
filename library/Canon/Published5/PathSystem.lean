import Canon.Published5.Connection.Basic

/-!
# Paths that end in a graph

Two kinds of paths end in the vertices of a graph `L`: the paths of `L`, and for a connection to `L`
the paths of its upper graph with a vertical edge at the end.

## Main definitions

* `Published5.PathSystem`: the choice of one of these kinds of paths.
* `Published5.PathSystem.path`: the paths of this kind.
-/

namespace Published5

/-- The systems of paths that end in `L`. One of them consists of the paths of `L`; every connection
from a graph `K` to `L` gives another one, which consists of the paths of `K` with a vertical edge
at the end. -/
abbrev PathSystem (L : PointedGraph) : Type 1 :=
  Option ((K : PointedGraph) × Connection K L)

/-- The paths of `L`. -/
abbrev PointedGraph.paths (L : PointedGraph) : PathSystem L :=
  none

/-- The paths of `K` with a vertical edge at the end. -/
abbrev Connection.paths {K L : PointedGraph} (α : Connection K L) : PathSystem L :=
  some ⟨K, α⟩

namespace PathSystem

variable {L : PointedGraph}

/-- The paths of length `n` that end in a vertex of `L`. -/
abbrev path : PathSystem L → ℕ → L.Vertex → Type
  | none, n => L.Path n
  | some ⟨K, α⟩, n => Prolong (K.Path n) α.Edge

instance : ∀ (R : PathSystem L) (n : ℕ) (w : L.Vertex), Fintype (R.path n w)
  | none, n, w => L.fintypePath n w
  | some ⟨K, α⟩, n, w => inferInstanceAs (Fintype (Prolong (K.Path n) α.Edge w))

instance : ∀ (R : PathSystem L) (n : ℕ) (w : L.Vertex), DecidableEq (R.path n w)
  | none, n, w => L.decidableEqPath n w
  | some ⟨K, α⟩, n, w => inferInstanceAs (DecidableEq (Prolong (K.Path n) α.Edge w))

end PathSystem

end Published5
