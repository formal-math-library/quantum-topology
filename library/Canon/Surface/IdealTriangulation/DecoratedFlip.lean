/-
The decorated elementary move (decorated flip) of a decorated ideal triangulation along an ideal
arc.
-/
import Canon.Surface.IdealTriangulation.Decorated
import Canon.Surface.IdealTriangulation.DecoratedFlip.CornerGerm
import Canon.Surface.IdealTriangulation.Moves

/-!
# The decorated elementary move along an ideal arc

In Kashaev's quantization of Teichmüller space a decorated ideal triangulation is changed along
an ideal arc between two triangles by the diagonal exchange in the quadrilateral which the two
triangles form, when their distinguished corners sit at the same end of the arc; the move also
says where the distinguished corners of the two new triangles are.

## Main definitions

* `DecoratedIdealTriangulation.IsElementaryMove τ τ' x k y l`: the decorated ideal triangulation
  `τ'` arises from `τ` by the decorated elementary move along the arc which is the side `k` of
  the triangle `x` and the side `l` of the triangle `y`.
-/

open Surface Surface.IdealTriangulation ComplementaryLemmas

namespace DecoratedIdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*}

/-- The decorated ideal triangulation `τ'` arises from `τ` by the *decorated elementary move*
(decorated flip) along the ideal arc `e` which is the side `k` of the triangle `x` and the side
`l` of the triangle `y`, two distinct triangles of `τ`.

The two triangles form an ideal quadrilateral with diagonal `e`.  Name its vertices `A, B, C, D`
counterclockwise so that `e` joins `A` and `C`, `x` is the triangle `ABC` and `y` the triangle
`ACD`: the side `k` of `x` runs from `C` to `A` and the side `l` of `y` from `A` to `C`, so that
`A` is the vertex `k + 1` of `x` and the vertex `l` of `y`, while `B` is the vertex `k + 2` of
`x` and `D` the vertex `l + 2` of `y`.  The move is defined when the distinguished corners of
`x` and of `y` are both at `A`.  The underlying ideal triangulation of `τ'` is obtained from that
of `τ` by the diagonal exchange along `e`, which replaces `e` by the other diagonal `BD`.  Its
two new triangles are `ABD`, whose vertices `B, D, A` are the vertices `l, l + 1, l + 2` of the
face `y` of `τ'`, and `BCD`, whose vertices `D, B, C` are the vertices `k, k + 1, k + 2` of the
face `x` of `τ'`.  The distinguished corner of `ABD` is at `A` and that of `BCD` is at `B`;
every other triangle is kept with its distinguished corner.

The sides of a triangle need not tell where its corners are: in the once-punctured torus `ABD` and
`BCD` have the same three sides.  So the places of the corners are a condition of their own.  The
points of `x` close to `A` are points of the face `y` of `τ'` close to its vertex `l + 2`, and the
points of the face `x` of `τ'` close to its vertex `k + 1` are points of `x` close to `B`; the
other triangles have their three corners where they had them (`ComplementaryLemmas.cornerGerm`).

See more: kashaev-quantization-teichmuller p.5
See more: kashaev-quantization-teichmuller p.6
See more: kashaev-quantization-teichmuller p.5
Convention: the arc is given as the side `k` of `x` and the side `l` of `y`; the vertices `0, 1, 2` of a face are counterclockwise, the side `j` running from the vertex `j` to the vertex `j + 1`; as in `IsDiagonalExchange` the new triangle `BCD` has the index `x` and `ABD` the index `y`. -/
def IsElementaryMove [DecidableEq F] (τ τ' : DecoratedIdealTriangulation S F E)
    (x : F) (k : Fin 3) (y : F) (l : Fin 3) : Prop :=
  x ≠ y ∧ τ.toIdealTriangulation.IsDiagonalExchange τ'.toIdealTriangulation x k y l ∧
    τ.corner x = k + 1 ∧ τ.corner y = l ∧ τ'.corner y = l + 2 ∧ τ'.corner x = k + 1 ∧
    cornerGerm τ.toIdealTriangulation x (k + 1) ≤ cornerGerm τ'.toIdealTriangulation y (l + 2) ∧
    cornerGerm τ'.toIdealTriangulation x (k + 1) ≤ cornerGerm τ.toIdealTriangulation x (k + 2) ∧
    ∀ f, f ≠ x → f ≠ y → τ'.corner f = τ.corner f ∧
      ∀ j, cornerGerm τ'.toIdealTriangulation f j = cornerGerm τ.toIdealTriangulation f j

end DecoratedIdealTriangulation
