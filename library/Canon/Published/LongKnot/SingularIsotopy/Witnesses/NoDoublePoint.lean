/-
Long knots as singular long knots without double points.
-/
import Canon.GaussDiagram.Formula.LongFiniteType

/-!
# Long knots as singular long knots

* `Published.LongKnot.ofLongKnot`: a long knot as a singular long knot without double points.
-/

open Knot

namespace Published.LongKnot

/-- The long knot `L` as a singular long knot without double points. -/
def ofLongKnot (L : LongKnot) : SingularLongKnot 0 where
  toFun := L
  branch j := j.elim0
  contDiff' := L.contDiff'
  deriv_ne_zero' := L.deriv_ne_zero'
  eq_iff' _ _ := ⟨fun e => Or.inl (L.injective' e),
    fun e => congrArg L (e.resolve_right fun ⟨j, _⟩ => j.elim0)⟩
  branch_injective' j := j.elim0
  branch_lt' j := j.elim0
  branch_strictMono' j := j.elim0
  transversal' j := j.elim0
  eq_line' := L.eq_line'

end Published.LongKnot
