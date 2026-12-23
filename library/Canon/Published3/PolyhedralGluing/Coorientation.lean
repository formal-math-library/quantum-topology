/-
Transverse orientations of surfaces in gluings of polyhedra.
-/
import Canon.Published3.PolyhedralGluing.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Order.Units

/-!
# Transverse orientations of surfaces

A surface in a 3-manifold is oriented transversely by the choice of one of its two sides, the same
for neighbouring points. A curve then has an algebraic intersection number with it.

## Main definitions

* `Published3.PolyhedralGluing.Surface.Coorientation S`: the transverse orientations of `S`.
* `Published3.PolyhedralGluing.Surface.Coorientation.signedCount`: the algebraic intersection
  numbers with the edges. -/

namespace Published3.PolyhedralGluing.Surface

variable {D : Type*} [Finite D] {G : PolyhedralGluing D}

/-- A **transverse orientation** of a surface in the manifold of a gluing of polyhedra: one of the
two directions through the surface is positive, and this choice is continuous.

It is given by the sign with which the boundary of a face goes through the surface at each crossing.
The two sides of faces at an edge of a polyhedron, and two sides that are glued, have opposite
directions. The boundary of a face that goes through an arc in one direction at its start comes back
in the other direction at its end.

See more: standard notion (transverse orientation of a codimension one submanifold) -/
structure Coorientation (S : G.Surface) where
  /-- The sign of a crossing: it is `1` when the side goes through the surface in the positive
  direction. -/
  sign : Crossing S.count → ℤˣ
  sign_flip (p : Crossing S.count) : sign (p.reverse G.flip S.count_flip) = -sign p
  sign_glue (p : Crossing S.count) : G.glue p.1 ≠ p.1 →
    sign (p.reverse G.glue S.count_glue) = -sign p
  sign_arc (p : Crossing S.count) : sign (S.arc p) = -sign p

/-- The **algebraic intersection number** of an edge with a transversely oriented surface: the sum
of the signs of their crossings, when the edge has the direction of the dart `d`.

See more: standard notion (algebraic intersection number) -/
def Coorientation.signedCount {S : G.Surface} (o : S.Coorientation) (d : D) : ℤ :=
  ∑ i : Fin (S.count d), (o.sign ⟨d, i⟩ : ℤ)

end Published3.PolyhedralGluing.Surface
