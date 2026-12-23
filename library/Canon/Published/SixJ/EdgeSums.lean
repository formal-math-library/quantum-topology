import Mathlib.Data.Fin.VecNotation

/-!
# Face sums and quadrilateral sums of six edge labels

The six labels of a `6j`-symbol sit on the edges of a tetrahedron. Racah's formula is written with
seven sums of them: one for each of the four faces and one for each of the three quadrilaterals
that separate two vertices from the two others, that is, for each choice of two pairs of opposite
edges. The summation variable runs from the largest of the first to the least of the second.

## Main definitions

* `Published.SixJ.faceSum x`: the four face sums.
* `Published.SixJ.quadSum x`: the three quadrilateral sums.
-/

namespace Published.SixJ

variable {R : Type*} [Add R]

/-- The four *face sums* `T₀, T₁, T₂, T₃` of six labels `x₀, …, x₅` on the edges of a tetrahedron:
the sums of the labels of the edges of each face.

See more: costantino-6j-hyperbolic-volume p.7
See more: chen-yang-volume-conjectures-rt-tv p.5
Convention: the edges `i` and `i + 3` are opposite and the faces are `{0, 1, 2}`, `{0, 4, 5}`, `{3, 1, 5}` and `{3, 4, 2}`, in this order; the labels are elements of any type with an addition, half-integers on the page. -/
def faceSum (x : Fin 6 → R) : Fin 4 → R :=
  ![x 0 + x 1 + x 2, x 0 + x 4 + x 5, x 3 + x 1 + x 5, x 3 + x 4 + x 2]

/-- The three *quadrilateral sums* `Q₁, Q₂, Q₃` of six labels `x₀, …, x₅` on the edges of a
tetrahedron: the sums of the labels over two of the three pairs of opposite edges, which are the
four sides of a quadrilateral.

See more: costantino-6j-hyperbolic-volume p.7
See more: chen-yang-volume-conjectures-rt-tv p.5
Convention: the edges `i` and `i + 3` are opposite; the sums are counted from `0` and leave out the pairs `{2, 5}`, `{1, 4}` and `{0, 3}`, in this order; the labels are elements of any type with an addition, half-integers on the page. -/
def quadSum (x : Fin 6 → R) : Fin 3 → R :=
  ![x 0 + x 3 + x 1 + x 4, x 0 + x 3 + x 2 + x 5, x 1 + x 4 + x 2 + x 5]

end Published.SixJ
