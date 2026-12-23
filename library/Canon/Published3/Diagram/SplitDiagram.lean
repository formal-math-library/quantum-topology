/-
Split link diagrams.
-/
import Canon.Published3.Diagram.SplitUnion

/-!
# Split link diagrams

A link diagram is split when it consists of two link diagrams that do not meet.  For invariants
with base points one has to know which crossings and which strands belong to which part, so the
decomposition is recorded as data.

## Main definitions

* `Published3.SplitDiagram U X Y`: the ways to see the oriented link diagram `U` as the disjoint
  union of the oriented link diagrams `X` and `Y`.
* `Published3.SplitDiagram.union X Y`: the split union of `X` and `Y` with its two parts.
-/

namespace Published3

open Diagram

/-- The oriented link diagram `U` is a **split diagram**, the disjoint union of the oriented link
diagrams `X` and `Y`.  An element of this type tells which part of `U` is `X` and which is `Y`: it
is a bijection of the ends of strands at the crossings of `X` and `Y` with those of `U`, and a
bijection of the circles without crossings, under which the diagrams correspond.

See more: lipshitz-sarkar-khovanov-homology-detects p.25
Convention: diagrams are drawn on the sphere and are oriented; the position of the two parts with respect to each other is not recorded, since it does not change the link. Either part may be the empty diagram; the source's base points exclude this. -/
@[ext]
structure SplitDiagram (U X Y : Σ D : PD, D.Orientation) where
  /-- The ends of strands at the crossings of `U` are those of `X` and those of `Y`. -/
  dart : X.1.Dart ⊕ Y.1.Dart ≃ U.1.Dart
  /-- The circles of `U` without crossings are those of `X` and those of `Y`. -/
  circle : Fin X.1.loops ⊕ Fin Y.1.loops ≃ Fin U.1.loops
  /-- The ends at each crossing have the same cyclic order as in their part. -/
  rot_dart : ∀ d, U.1.rot (dart d) = dart (Sum.map X.1.rot Y.1.rot d)
  /-- Every arc joins the same two ends as in its part. -/
  edge_dart : ∀ d, U.1.edge (dart d) = dart (Sum.map X.1.edge Y.1.edge d)
  /-- The over strands are those of the two parts. -/
  isOver_dart : ∀ d, U.1.isOver (dart d) = Sum.elim X.1.isOver Y.1.isOver d
  /-- Every strand has the same direction as in its part. -/
  out_dart : ∀ d, U.2.out (dart d) = Sum.elim X.2.out Y.2.out d
  /-- Every circle without crossings has the same direction as in its part. -/
  loopDir_circle : ∀ k, U.2.loopDir (circle k) = Sum.elim X.2.loopDir Y.2.loopDir k

namespace SplitDiagram

/-- The split union of the oriented link diagrams `X` and `Y` is a split diagram, and its two parts
are `X` and `Y`: every crossing and every circle of the split union is the one it comes from.

See more: standard textbooks -/
def union (X Y : Σ D : PD, D.Orientation) : SplitDiagram (orientedSplitUnion X Y) X Y where
  dart := PD.sumDart X.1 Y.1
  circle := finSumFinEquiv
  rot_dart := by rintro (d | d) <;> rfl
  edge_dart d := congrArg (fun d => PD.sumDart X.1 Y.1 (Sum.map X.1.edge Y.1.edge d))
    ((PD.sumDart X.1 Y.1).symm_apply_apply d)
  isOver_dart d := congrArg (Sum.elim X.1.isOver Y.1.isOver)
    ((PD.sumDart X.1 Y.1).symm_apply_apply d)
  out_dart d := congrArg (Sum.elim X.2.out Y.2.out) ((PD.sumDart X.1 Y.1).symm_apply_apply d)
  loopDir_circle := by
    rintro (k | k)
    · exact Fin.addCases_left (motive := fun _ => Bool) k
    · exact Fin.addCases_right (motive := fun _ => Bool) k

end SplitDiagram

end Published3
