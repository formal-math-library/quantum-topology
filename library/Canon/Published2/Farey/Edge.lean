import Canon.Lemmas.FareySet.Modular

/-!
# Edges and triangles of the Farey tessellation

The Farey tessellation divides the hyperbolic plane into ideal triangles. Its vertices are the
cusps, the rational numbers and the point at infinity. One of its triangles has the vertices `∞`,
`0` and `1`, and the modular group permutes the triangles.

## Main definitions

* `Published2.Farey.IsEdge x y`: the cusps `x` and `y` are the ends of an edge.
* `Published2.Farey.triangleVertex g`: the vertices of the triangle to which the element `g` of the
  modular group carries the triangle with the vertices `∞`, `0` and `1`.
-/

namespace Published2.Farey

open FareySet.Modular
open scoped MatrixGroups

/-- Two cusps `p / q` and `r / s`, written in lowest terms and with `∞ = 1 / 0`, span an **edge of
the Farey tessellation** when `p * s - q * r` is `1` or `-1`.

See more: standard textbooks -/
def IsEdge (x y : Cusp) : Prop :=
  |det (vec x) (vec y)| = 1

/-- The three **vertices of the Farey triangle** to which the element `g` of the modular group
carries the triangle with the vertices `∞`, `0` and `1`.

See more: standard; fock-goncharov-moduli-local-systems p.164
Convention: the vertices are numbered in the order of `∞`, `0`, `1`, which is counterclockwise on the boundary of the upper half plane; the modular group is given by matrices in SL(2, ℤ), and opposite matrices give the same triangle. -/
def triangleVertex (g : SL(2, ℤ)) (k : Fin 3) : Cusp :=
  g • ![infty, ofRat 0, ofRat 1] k

end Published2.Farey
