import Canon.Published2.GraphMap.Basic
import Mathlib.Data.Sym.Sym2

/-!
# Turns

A turn of a graph is a pair of directions in which the graph can be left at one vertex.  An edge
path takes a turn at each vertex between two of its edges, and it backtracks where the two
directions of the turn are equal.

## Main definitions

* `Published2.Graph.IsTurn Γ t`: the pair `t` of oriented edges is a turn of the graph `Γ`.
* `Published2.Graph.turns Γ p`: the turns that the edge path `p` takes.
* `Published2.GraphMap.derivative f`: the action of the map `f` of graphs on directions.
* `Published2.GraphMap.IsIllegal f t`: a power of `f` makes the directions of the turn `t` equal.
* `Published2.GraphMap.takenTurns f`: the turns taken by the images of edges under powers of `f`.

## See more

* M. Bestvina, M. Handel, *Train tracks and automorphisms of free groups*
* M. Bestvina, M. Feighn, M. Handel, *The Tits alternative for Out(Fₙ) I*
-/

namespace Published2

variable {V L W K : Type*}

namespace Graph

/-- The unordered pair `t` of oriented edges is a turn of the graph `Γ`: both start at the same
vertex.

See more: standard notion (Kapovich and Pfaff, A train track directed random walk on Out(F_r), arXiv:1409.8044,
Definitions 2.11 to 2.13 (after Bestvina and Handel, 1992); Dowdall, Kapovich and Leininger,
Dynamics on free-by-cyclic groups, arXiv:1301.7739)
Convention: the two oriented edges of a turn may be equal; the turn is then called degenerate. -/
def IsTurn (Γ : LinkGraph V L) (t : Sym2 L) : Prop :=
  ∀ e ∈ t, ∀ e' ∈ t, Γ.source e = Γ.source e'

/-- The turns that the edge path `p` takes.  Where the oriented edge `b` follows at once the
oriented edge `a`, it takes the turn formed by the reverse of `a` and by `b`, the two directions in
which `p` leaves the vertex between them.

See more: standard notion (Kapovich and Pfaff, A train track directed random walk on Out(F_r), arXiv:1409.8044,
Definitions 2.11 to 2.13 (after Bestvina and Handel, 1992); Dowdall, Kapovich and Leininger,
Dynamics on free-by-cyclic groups, arXiv:1301.7739) -/
def turns (Γ : LinkGraph V L) (p : List L) : Set (Sym2 L) :=
  {t | ∃ q a b r, p = q ++ a :: b :: r ∧ t = s(Γ.reverse a, b)}

end Graph

namespace GraphMap

variable {Γ : LinkGraph V L} {Δ : LinkGraph W K}

/-- The derivative of a map `f` of graphs that takes no edge to a vertex: it takes an oriented edge
`e` to the first edge of the path over which `f` runs along `e`.  This is the direction in which the
image of `e` leaves the image of its start.

See more: standard notion (Kapovich and Pfaff, A train track directed random walk on Out(F_r), arXiv:1409.8044,
Definitions 2.11 to 2.13 (after Bestvina and Handel, 1992); Dowdall, Kapovich and Leininger,
Dynamics on free-by-cyclic groups, arXiv:1301.7739) -/
def derivative (f : GraphMap Γ Δ) (hf : ∀ e, f.onEdge e ≠ []) (e : L) : K :=
  (f.onEdge e).head (hf e)

/-- The turn `t` is illegal for the map `f` of a graph to itself, which takes no edge to a vertex:
some power of `f` takes `t` to a degenerate turn, the two directions of `t` having the same image.

See more: standard notion (Kapovich and Pfaff, A train track directed random walk on Out(F_r), arXiv:1409.8044,
Definitions 2.11 to 2.13 (after Bestvina and Handel, 1992); Dowdall, Kapovich and Leininger,
Dynamics on free-by-cyclic groups, arXiv:1301.7739)
Convention: degenerate turns are illegal. -/
def IsIllegal (f : GraphMap Γ Γ) (hf : ∀ e, f.onEdge e ≠ []) (t : Sym2 L) : Prop :=
  Graph.IsTurn Γ t ∧ ∃ n, (t.map (f.derivative hf)^[n]).IsDiag

/-- The turns that are taken by the images of the edges under the powers of the map `f` of a graph
to itself.

See more: standard notion (M. Bestvina, M. Feighn, M. Handel, The Tits alternative for Out(Fₙ) I, Ann. of Math. 151 (2000)) -/
def takenTurns (f : GraphMap Γ Γ) : Set (Sym2 L) :=
  {t | ∃ n e, t ∈ Graph.turns Γ (f.mapPath^[n] [e])}

end GraphMap

end Published2
