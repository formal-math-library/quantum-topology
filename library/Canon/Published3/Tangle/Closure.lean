/-
Closures of sliced diagrams of coloured tangles.
-/
import Canon.Published3.Tangle.NestedArcs

/-!
# Closures of sliced diagrams

The outermost strands on one side of a diagram of a coloured tangle are closed when each upper end
is joined to the lower end below it by an arc around that side of the diagram.  When all strands are
closed, the result is a diagram without ends.

## Main definitions

* `SlicedTangle.partialLeftClosure`, `SlicedTangle.partialRightClosure`: the outermost strands on
  one side are closed.
* `SlicedTangle.leftClosure`, `SlicedTangle.rightClosure`: all strands are closed.
-/

universe u v

namespace Published3

namespace SlicedTangle

variable {I : Type u} {K : Type v} {bot top : K → List (TangleEnd I)} {s t : List (TangleEnd I)}

/-- The partial left closure of a diagram `T` with the ends `p ++ s` below and `p ++ t` above: the
strands at the ends `p`, the leftmost ones, are closed around the left side of `T`.  The diagram
begins with nested cups on the left of vertical strands `s`; then comes `T` with the dual row of `p`
as vertical strands on its left; it ends with nested caps on the left of vertical strands `t`.

See more: geer-patureau-virelizier-traces-ideals p.12
Convention: the rows `s` and `t` that stay may differ, as for the partial trace of a morphism; in the source they agree. -/
def partialLeftClosure (p : List (TangleEnd I)) (T : SlicedTangle bot top (p ++ s) (p ++ t)) :
    SlicedTangle bot top s t :=
  (((nestedCups (dualEnds p)).whiskerRight s).comp
    ((T.whiskerLeft (dualEnds p)).copy (by simp) (by simp))).comp ((nestedCaps p).whiskerRight t)

/-- The partial right closure of a diagram `T` with the ends `s ++ q` below and `t ++ q` above: the
strands at the ends `q`, the rightmost ones, are closed around the right side of `T`.  The diagram
begins with nested cups on the right of vertical strands `s`; then comes `T` with the dual row of
`q` as vertical strands on its right; it ends with nested caps on the right of vertical strands `t`.

See more: geer-patureau-virelizier-traces-ideals p.13
Convention: the rows `s` and `t` that stay may differ, as for the partial trace of a morphism; in the source they agree. -/
def partialRightClosure (q : List (TangleEnd I)) (T : SlicedTangle bot top (s ++ q) (t ++ q)) :
    SlicedTangle bot top s t :=
  ((((nestedCups q).whiskerLeft s).copy (by simp) rfl).comp
    ((T.whiskerRight (dualEnds q)).copy (by simp) (by simp))).comp
      (((nestedCaps (dualEnds q)).whiskerLeft t).copy rfl (by simp))

/-- The left closure of a diagram `T` with the same ends below and above: all its strands are
closed around the left side of `T`.  It is a diagram without ends.

See more: geer-patureau-virelizier-traces-ideals p.11
Convention: `T` may have any number of strands; in the source it has one. -/
def leftClosure (T : SlicedTangle bot top s s) : SlicedTangle bot top [] [] :=
  partialLeftClosure s (T.copy (List.append_nil s).symm (List.append_nil s).symm)

/-- The right closure of a diagram `T` with the same ends below and above: all its strands are
closed around the right side of `T`.  It is a diagram without ends.

See more: geer-patureau-virelizier-traces-ideals p.11
Convention: `T` may have any number of strands; in the source it has one. -/
def rightClosure (T : SlicedTangle bot top s s) : SlicedTangle bot top [] [] :=
  partialRightClosure (s := []) (t := []) s T

end SlicedTangle

end Published3
