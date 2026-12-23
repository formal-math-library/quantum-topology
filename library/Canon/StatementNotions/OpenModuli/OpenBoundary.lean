/-
Boundary types without closed boundaries.
-/
import Canon.AlgebraicTopology.TQFT.TCFT.Basic
import Canon.ChainFactorization.BoundaryIso

/-!
# Boundary types without closed boundaries

## Main definitions

* `StatementNotions.OpenModuli.OpenBoundary`: the boundary types without closed boundaries.
-/

open ChainFactorization

universe u

namespace StatementNotions.OpenModuli

/-- A boundary type `(O, s, t)` without closed boundaries. -/
abbrev OpenBoundary (L : Type u) : Type u := {α : OpenClosedBoundary L // α.numClosed = 0}

/-- The union of two boundary types, the second numbered after the first. -/
abbrev OpenBoundary.union {L : Type u} (α β : OpenBoundary L) : OpenBoundary L :=
  ⟨α.1.union β.1, by
    show α.1.numClosed + β.1.numClosed = 0
    rw [α.2, β.2]⟩

/-- The boundary type with no boundaries. -/
abbrev OpenBoundary.empty (L : Type u) : OpenBoundary L := ⟨⟨0, 0, Fin.elim0, Fin.elim0⟩, rfl⟩

/-- A union with no boundaries on the left has the same boundaries. -/
def OpenBoundary.emptyUnion {L : Type u} (α : OpenBoundary L) :
    BoundaryIso ((OpenBoundary.empty L).union α).1 α.1 where
  closed := finCongr (Nat.zero_add _)
  intervals := finCongr (Nat.zero_add _)
  src_eq o := by
    induction o using Fin.addCases with
    | left i => exact i.elim0
    | right i => simp [OpenBoundary.union, OpenClosedBoundary.union, empty]; rfl
  tgt_eq o := by
    induction o using Fin.addCases with
    | left i => exact i.elim0
    | right i => simp [OpenBoundary.union, OpenClosedBoundary.union, empty]; rfl

end StatementNotions.OpenModuli
