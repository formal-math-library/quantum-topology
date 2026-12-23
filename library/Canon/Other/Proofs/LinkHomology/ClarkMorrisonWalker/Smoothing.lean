import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Bool.Basic

/-!
# Disoriented crossingless diagrams

Clark, Morrison and Walker build Khovanov homology on closed one-manifolds that are oriented
piecewise: finitely many disorientation marks cut them into intervals, the orientation changes at
each mark, and each mark points to one of the two intervals at it. Abstract surfaces between such
diagrams see nothing of their position in the plane, so none is recorded.
-/

namespace Canon.ClarkMorrisonWalker

/-- A closed disoriented one-manifold up to homeomorphism: circles without marks, each oriented,
the disorientation marks, and the intervals between the marks. All oriented circles are
homeomorphic, by maps that respect orientation, so nothing but the circle itself is recorded. The
pair `(m, b)` is the side of the mark `m` that its normal direction points to if `b = true`, and
the other side if `b = false`; `interval` sends a side to that at the other end of its interval. At
a sink both intervals run into the mark and at a source both run out of it, so every interval runs
from a source to a sink.

A disoriented crossingless diagram without boundary points has such a manifold underneath, and
abstract surfaces between diagrams see no more of it. In particular a reflection of a circle with
marks that respects orientations and fringes gives a cylinder, so the signed count of fringes along
a circle, its disorientation number, is meaningful up to sign.



-/
structure DisorientedSmoothing where
  /-- The oriented circles without marks. -/
  Circle : Type
  /-- The disorientation marks. -/
  Mark : Type
  [circleFintype : Fintype Circle]
  [circleDecidableEq : DecidableEq Circle]
  [markFintype : Fintype Mark]
  [markDecidableEq : DecidableEq Mark]
  /-- Whether the intervals at a mark run into it. -/
  isSink : Mark → Bool
  /-- The side at the other end of the interval that leaves a mark on a given side. -/
  interval : Equiv.Perm (Mark × Bool)
  interval_interval : ∀ x, interval (interval x) = x
  isSink_interval : ∀ x, isSink (interval x).1 = !isSink x.1

namespace DisorientedSmoothing

instance (S : DisorientedSmoothing) : Fintype S.Circle := S.circleFintype
instance (S : DisorientedSmoothing) : DecidableEq S.Circle := S.circleDecidableEq
instance (S : DisorientedSmoothing) : Fintype S.Mark := S.markFintype
instance (S : DisorientedSmoothing) : DecidableEq S.Mark := S.markDecidableEq

/-- The ends of an interval are different sides. -/
theorem interval_ne (S : DisorientedSmoothing) (x : S.Mark × Bool) : S.interval x ≠ x := fun h =>
  Bool.not_ne_self (S.isSink x.1) (by rw [← S.isSink_interval x, h])

/-- The disoriented diagram of the given circles, none of which has a mark. -/
abbrev ofCircles (C : Type) [Fintype C] [DecidableEq C] : DisorientedSmoothing where
  Circle := C
  Mark := Empty
  isSink := Empty.elim
  interval := Equiv.refl _
  interval_interval _ := rfl
  isSink_interval x := x.1.elim

/-- The empty disoriented diagram.

-/
abbrev empty : DisorientedSmoothing :=
  ofCircles (Fin 0)

/-- The disjoint union of two disoriented diagrams.

-/
abbrev disjointUnion (S T : DisorientedSmoothing) : DisorientedSmoothing where
  Circle := S.Circle ⊕ T.Circle
  Mark := S.Mark ⊕ T.Mark
  isSink := Sum.elim S.isSink T.isSink
  interval := (Equiv.sumProdDistrib _ _ _).trans
    ((S.interval.sumCongr T.interval).trans (Equiv.sumProdDistrib _ _ _).symm)
  interval_interval := by
    rintro ⟨m | m, b⟩ <;> simp [S.interval_interval, T.interval_interval]
  isSink_interval := by
    rintro ⟨m | m, b⟩ <;> simp [S.isSink_interval, T.isSink_interval]

end DisorientedSmoothing

end Canon.ClarkMorrisonWalker
