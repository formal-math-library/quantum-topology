/-
The two diagrams into which a two-edge cut splits a link diagram.
-/
import Canon.Lemmas.Links3.Diagram.TwoEdgeCut
import Canon.Published3.Diagram.TwoEdgeCut

/-!
# The factors of a link diagram at a two-edge cut

A closed curve that meets a link diagram in two points splits it into a sum of two diagrams: each is
what lies on one side of the curve, the two loose ends being joined along the curve.

## Main definitions

* `Published3.TwoEdgeCut.factor`: the link diagram on one side of a two-edge cut.
-/

open Diagram

namespace Published3

namespace TwoEdgeCut

variable {D : PD} (C : TwoEdgeCut D)

theorem isTwoCut : StandardForms.TuraevGenusZero.IsTwoCut D C.side C.fst C.snd where
  outside_left := ((C.crosses.2 C.fst).2 (.inl rfl)).1
  outside_right := ((C.crosses.2 C.snd).2 (.inr rfl)).1
  inside_left := ((C.crosses.2 C.fst).2 (.inl rfl)).2
  inside_right := ((C.crosses.2 C.snd).2 (.inr rfl)).2
  ne := C.crosses.1
  boundary d h₁ h₂ := (C.crosses.2 d).1 ⟨h₁, h₂⟩

/-- The crossings inside the curve, or those outside, in their order. -/
def crossings (b : Bool) : List D.Crossing := (List.finRange D.numCrossings).filter (C.side · = b)

theorem mem_crossings {b : Bool} {c : D.Crossing} : c ∈ C.crossings b ↔ C.side c = b := by
  simp [crossings]

theorem nodup_crossings (b : Bool) : (C.crossings b).Nodup := (List.nodup_finRange _).filter _

/-- The dart of `D` at the `i`-th crossing of one side. -/
def dart (b : Bool) (d : Fin (C.crossings b).length × ZMod 4) : D.Dart :=
  ((C.crossings b).get d.1, d.2)

theorem closedArc_dart_mem (b : Bool) (d : Fin (C.crossings b).length × ZMod 4) :
    (C.closedArc (C.dart b d)).1 ∈ C.crossings b :=
  C.mem_crossings.2 ((TwoEdgeCutLemmas.side_detach C.isTwoCut _).trans
    (C.mem_crossings.1 (List.get_mem _ _)))

/-- The arcs closed up, between the crossings of one side. -/
def factorEdge (b : Bool) (d : Fin (C.crossings b).length × ZMod 4) :
    Fin (C.crossings b).length × ZMod 4 :=
  (⟨(C.crossings b).idxOf (C.closedArc (C.dart b d)).1,
    List.idxOf_lt_length_of_mem (C.closedArc_dart_mem b d)⟩, (C.closedArc (C.dart b d)).2)

theorem dart_factorEdge (b : Bool) (d : Fin (C.crossings b).length × ZMod 4) :
    C.dart b (C.factorEdge b d) = C.closedArc (C.dart b d) :=
  Prod.ext (List.idxOf_get _) rfl

theorem dart_injective (b : Bool) : Function.Injective (C.dart b) := fun _ _ h =>
  Prod.ext ((C.nodup_crossings b).injective_get (congrArg Prod.fst h)) (congrArg Prod.snd h :)

/-- The **factor** of a link diagram on one side of a two-edge cut: the inside of the curve for `b =
true`, the outside for `b = false`.  It is the link diagram formed by the crossings on this side and
the arcs between them, in which the two loose ends of the arcs that the curve crosses are joined
along the curve, together with the components without crossings on this side.

See more: purcell-hyperbolic-knot-theory p.18
See more: fkp-guts-surfaces-colored p.48
Convention: the crossings of the factor are numbered in the order that they have in the diagram. -/
def factor (b : Bool) : PD where
  numCrossings := (C.crossings b).length
  edge := C.factorEdge b
  edge_edge d := C.dart_injective b (by
    rw [dart_factorEdge, dart_factorEdge, closedArc, TwoEdgeCutLemmas.detach_detach])
  edge_ne d h := TwoEdgeCutLemmas.detach_ne C.fst C.snd (C.dart b d)
    ((C.dart_factorEdge b d).symm.trans (congrArg (C.dart b) h))
  isOver d := D.isOver (C.dart b d)
  isOver_rot c i := D.isOver_rot _ i
  loops := (Finset.univ.filter (C.loopSide · = b)).card
  planar := ⟨TwoEdgeCutLemmas.isPlanarPairing_of_side C.isTwoCut
    (C.nodup_crossings b).injective_get (C.factorEdge b) (C.dart_factorEdge b)⟩

end TwoEdgeCut

end Published3
