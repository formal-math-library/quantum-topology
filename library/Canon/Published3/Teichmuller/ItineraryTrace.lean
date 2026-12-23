import Canon.Surface.IdealTriangulation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The classical trace along an itinerary

Positive numbers on the edges of an ideal triangulation of a surface are the shear parameters of
a hyperbolic structure.  The holonomy of the structure along an immersed closed curve is, up to
conjugation, a product of matrices of `SL(2, ℝ)` that can be read off the itinerary of the curve
through the triangulation: a diagonal matrix for each edge that the curve crosses, and a matrix
for each passage through a triangle.  The trace of the product is the classical trace of the
curve.

A step of an itinerary is a quadruple `(f, a, turn, t)`, as in
`Surface.IdealTriangulation.monodromy`: the curve enters the face `f` through its side `a`, and
`turn` and `t` say how it passes through the face.

## Main definitions

* `Published3.Teichmuller.shearMatrix x`: the matrix of an edge with shear parameter `x`.
* `Published3.Teichmuller.turnMatrix turn t`: the matrix of a passage through a triangle.
* `Published3.Teichmuller.itineraryTrace T x l`: the classical trace along the itinerary `l`.
-/

noncomputable section

namespace Published3

namespace Teichmuller

/-- The *shear matrix* of a positive number `x`, the shear parameter of an edge of an ideal
triangulation: the diagonal matrix with the entries `√x` and `1 / √x`.  It lies in `SL(2, ℝ)` and
acts on the upper half-plane as the hyperbolic translation `z ↦ x z`.

See more: bonahon-wong-quantum-traces p.6
Convention: for `x ≤ 0`, where the source has no such matrix, it is zero. -/
def shearMatrix (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![√x, 0; 0, (√x)⁻¹]

/-- The matrix of the passage of an immersed curve through an ideal triangle.  It depends on the
side through which the curve leaves the triangle and on an integer `t`, the number of full leftward
turns made by the tangent of the curve on the way.

* `turn = some true`: the curve leaves through the side on its left.
* `turn = some false`: it leaves through the side on its right.
* `turn = none`: it leaves through the side by which it has entered, the tangent making `2 t + 1`
  half turns to the left.

Without self-intersection `t` is `0` in the first two cases.

See more: bonahon-wong-quantum-traces p.5
See more: bonahon-wong-quantum-traces p.6 -/
def turnMatrix : Option Bool → ℤ → Matrix (Fin 2) (Fin 2) ℝ
  | some true, t => (-1 : ℝ) ^ t • !![1, 1; 0, 1]
  | some false, t => (-1 : ℝ) ^ t • !![1, 0; 1, 1]
  | none, t => (-1 : ℝ) ^ t • !![0, 1; -1, 0]

variable {S F E : Type*} [TopologicalSpace S]

/-- The *classical trace* along an itinerary through the ideal triangulation `T` of a surface, for
the shear parameters `x` of its edges.  A closed curve with the itinerary `l` crosses, for each step
`(f, a, turn, t)` in turn, the edge that is the side `a` of the face `f` and passes through `f` as
`turn` and `t` say; the classical trace is the trace of the product, in this order, of the shear
matrix of the edge and the matrix of the passage.

See more: bonahon-wong-quantum-traces p.5
See more: bonahon-wong-quantum-traces p.6
Convention: the source's formula reads of its closed curve only the itinerary, so it is stated for every list of steps, whether or not they fit together; the empty list, which no curve has, gives 2; the parameters are meant to be positive. -/
def itineraryTrace (T : Surface.IdealTriangulation S F E) (x : E → ℝ)
    (l : List (F × Fin 3 × Option Bool × ℤ)) : ℝ :=
  (l.map fun s => shearMatrix (x (T.side s.1 s.2.1)) * turnMatrix s.2.2.1 s.2.2.2).prod.trace

end Teichmuller

end Published3
