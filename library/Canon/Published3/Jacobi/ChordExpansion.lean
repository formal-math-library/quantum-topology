/-
Expansion of Jacobi diagrams into chord diagrams by the STU relation.
-/
import Canon.Jacobi.DiagramEquivalence

/-!
# Expansion of Jacobi diagrams into chord diagrams

A chord diagram is a Jacobi diagram without trivalent vertices off the skeleton.  The STU relation
replaces a diagram with such a vertex next to the skeleton by the difference of two diagrams in
which this vertex is gone and its two other edges end on the skeleton.  When the relation is used
again and again, every Jacobi diagram becomes a sum of chord diagrams with signs.  The sum depends
on the vertices at which the relation is used; modulo the four-term relations it does not.

## Main definitions

* `Published3.Jacobi.IsChordExpansion`: the sums of chord diagrams into which a diagram is expanded.
-/

namespace Published3.Jacobi

open _root_.Jacobi TangleDiagram Finsupp

/-- The sum `x` of chord diagrams with integral coefficients is an expansion of the Jacobi diagram
`D` on the skeleton whose component `s` is a circle when `circle s` is true and an interval
otherwise.  The expansions are obtained as follows.

* A diagram without trivalent vertices is a chord diagram and expands to itself.
* Equivalent diagrams have the same expansions.
* In the diagram `D` let the ends `p` and `q` follow each other on the skeleton.  When `x` expands
  `D` and `y` expands the diagram in which `p` and `q` have exchanged their places, then `x - y`
  expands the diagram in which the edges at `p` and `q` meet in a new vertex, joined to the skeleton
  by a new edge.  The cyclic order at this vertex is the new edge, the edge of `q`, the edge of `p`.

See more: cdm-vassiliev-book p.135
Convention: the skeleton has any number of circles and intervals; in the source it is one circle. -/
inductive IsChordExpansion {S : Type} (circle : S → Bool) :
    TangleDiagram S → (TangleDiagram S →₀ ℤ) → Prop
  | chord (D : TangleDiagram S) (h : IsEmpty D.V) : IsChordExpansion circle D (single D 1)
  | equivalent {D E : TangleDiagram S} {x : TangleDiagram S →₀ ℤ} (h : D.Equivalent circle E)
      (hx : IsChordExpansion circle D x) : IsChordExpansion circle E x
  | stu {D : TangleDiagram S} {s : S} {l₁ l₂ : List D.L} {p q : D.L} {x y : TangleDiagram S →₀ ℤ}
      (hpq : p ≠ q) (h : D.legs s = l₁ ++ p :: q :: l₂) (hx : IsChordExpansion circle D x)
      (hy : IsChordExpansion circle (D.permLegs (Equiv.swap p q)) y) :
      IsChordExpansion circle (D.fuse p q hpq) (x - y)

end Published3.Jacobi
