/-
Link diagrams from tangle diagrams by closing up their end points with crossingless matchings.
-/
import Canon.Khovanov.ArcAlgebra.Closure
import Canon.Khovanov.ArcAlgebra.Stack
import Canon.Lemmas.TemperleyLieb.Ops
import Canon.Lemmas.Tangle.LinkCode

/-!
# Closing up tangle diagrams

A diagram of an `(m, n)`-tangle has `2 n` bottom and `2 m` top end points.  A flat tangle below it
that pairs up the bottom end points and a flat tangle above it that pairs up the top end points
close it up into a link diagram.

## Main definitions

* `Published3.flatTangle τ`: the tangle diagram without crossings whose arcs are those of the
  Temperley–Lieb diagram `τ`.
* `Published3.linkDiagram D`: a tangle diagram without end points as a link diagram.
* `Published3.closeUp D a c`: the link diagram `W(c) D a`.
-/

open TangleB KhovanovArc

namespace Published3

/-- The flat tangle with the arcs of the Temperley–Lieb diagram `τ` and without circles, as the code
of a tangle diagram.

See more: khovanov-functor-valued-tangles p.10
Convention: a flat tangle is a code `TangleB.PD` without crossings. -/
def flatTangle {a b : ℕ} (τ : TemperleyLiebB.Diagram a b) : PD a b where
  numCrossings := 0
  edge := Sum.elim (fun x => x.1.elim0) fun p => Sum.inr (τ.1 p)
  edge_edge := by
    rintro (x | p)
    · exact x.1.elim0
    · exact congrArg Sum.inr (τ.2.1 p)
  edge_ne := by
    rintro (x | p)
    · exact x.1.elim0
    · exact fun h => τ.2.2.1 p (Sum.inr_injective h)
  oddOver := fun c => c.elim0
  loops := 0
  planar := PD.isPlanar_of_isDiagram τ.2

/-- A diagram of a tangle without end points, as a link diagram: the crossings and arcs are the
same. -/
def linkDiagram (D : PD 0 0) : Diagram.PD where
  numCrossings := D.numCrossings
  edge d := Equiv.sumEmpty _ _ (D.edge (Sum.inl d))
  edge_edge := (PD.toLinkCode D).edge_edge
  edge_ne := (PD.toLinkCode D).edge_ne
  isOver := Diagram.PD.overOfOdd D.oddOver
  isOver_rot := Diagram.PD.overOfOdd_rot D.oddOver
  loops := D.loops
  planar := (PD.toLinkCode D).planar

variable {m n : ℕ}

/-- The link diagram `W(c) D a` that **closes up** the diagram `D` of a tangle with `2 n` bottom and
`2 m` top end points: the crossingless matching `a` is put below `D` and pairs up the bottom end
points, and the mirror image `W(c)` of the crossingless matching `c` is put above `D` and pairs up
the top end points.

See more: khovanov-functor-valued-tangles p.4 -/
def closeUp (D : PD (2 * n) (2 * m)) (a : Matching n) (c : Matching m) : Diagram.PD :=
  linkDiagram ((flatTangle ⟨_, c.2.flipPartner⟩).stack (D.stack (flatTangle a)))

end Published3
