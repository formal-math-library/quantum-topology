import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Smoothing

/-!
# Relabellings of disoriented diagrams

Diagrams that differ in the names of their circles and marks.
-/

namespace Canon.ClarkMorrisonWalker

variable {S T : DisorientedSmoothing}

/-- A relabelling of the circles and marks of one diagram as those of another, respecting sinks,
sides and intervals. A component with marks goes along with its intervals; the circles that are
listed apart have no mark on them, so nothing ties them to marks and any bijection of them is
allowed.

-/
structure Relabelling (S S' : DisorientedSmoothing) where
  /-- The bijection of circles without marks. -/
  circle : S.Circle ≃ S'.Circle
  /-- The bijection of marks. -/
  mark : S.Mark ≃ S'.Mark
  isSink_mark : ∀ m, S'.isSink (mark m) = S.isSink m
  interval_mark : ∀ x : S.Mark × Bool,
    S'.interval (mark x.1, x.2) = Prod.map mark id (S.interval x)

namespace Relabelling

/-- The trivial relabelling. -/
protected def refl (S : DisorientedSmoothing) : Relabelling S S :=
  ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl⟩

/-- A diagram beside the empty one is that diagram. -/
def sumEmpty (S : DisorientedSmoothing) :
    Relabelling (DisorientedSmoothing.disjointUnion S DisorientedSmoothing.empty) S where
  circle := Equiv.sumEmpty _ _
  mark := Equiv.sumEmpty _ _
  isSink_mark := by rintro (m | m) <;> [rfl; exact m.elim]
  interval_mark := by rintro ⟨m | m, b⟩ <;> [rfl; exact m.elim]

end Relabelling

end Canon.ClarkMorrisonWalker
