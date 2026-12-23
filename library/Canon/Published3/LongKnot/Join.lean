/-
The sum of two long knot diagrams.
-/
import Canon.Lemmas.Links3.VirtualTangle.Wire
import Canon.Published3.LongKnot.Diagram

/-!
# The sum of long knot diagrams

Long knots are added by putting one behind the other.

## Main definitions

* `Published3.LongKnotDiagram.join`: the sum of two long knot diagrams.
-/

namespace Published3

open BarNatan VirtualTangleDiagram

namespace LongKnotDiagram

/-- The wiring diagram without inputs that consists of one wire between its two points. -/
def arc : ArcDiagram (Fin 0) (fun _ => 0) 2 where
  pair := Sum.map ![1, 0] id
  loops := 0

/-- The skeleton of a long knot diagram is a single arc. -/
theorem skeleton_eq_arc (K : LongKnotDiagram) : K.skeleton = arc := by
  refine ArcDiagram.eq_of_pair_eq ?_ K.skeleton_loops
  rintro (q | ⟨i, -⟩)
  · rw [← K.skeleton.inl_outerPair]
    have h := K.skeleton.outerPair_ne q
    generalize K.skeleton.outerPair q = p at h ⊢
    revert p q
    decide
  · exact i.elim0

/-- When long knot diagrams are wired together, the skeleton depends on the wires alone. -/
theorem skeleton_wire {d k : ℕ} (W : ArcDiagram (Fin d) (fun _ => 2) k)
    (K : Fin d → LongKnotDiagram) :
    (wire W fun i => (K i).toVirtualTangleDiagram).skeleton =
      (W.subst fun _ => arc).reindex (noHoleEquiv _) := by
  rw [VirtualTangleDiagram.skeleton_wire]
  congr 2
  funext i
  exact skeleton_eq_arc _

/-- Two inputs in a row: a wire runs from the point `0` to the first end of the first input, one
from its second end to the first end of the second input, and one from there to the point `1`. -/
def inARow : ArcDiagram (Fin 2) (fun _ => 2) 2 where
  pair := Sum.elim ![Sum.inr ⟨0, 0⟩, Sum.inr ⟨1, 1⟩]
    fun x => ![![Sum.inl 0, Sum.inr ⟨1, 0⟩], ![Sum.inr ⟨0, 1⟩, Sum.inl 1]] x.1 x.2
  loops := 0

/-- **The sum of two long knot diagrams**, by concatenation: the strand runs through `K` and then
through `L`.  It is a diagram of the connected sum of the two knots.

See more: cdm-vassiliev-book p.443
See more: cdm-vassiliev-book p.34 -/
def join (K L : LongKnotDiagram) : LongKnotDiagram where
  toVirtualTangleDiagram := wire inARow fun i => (![K, L] i).toVirtualTangleDiagram
  skeleton_loops := by
    rw [skeleton_wire]
    decide

end LongKnotDiagram

end Published3
