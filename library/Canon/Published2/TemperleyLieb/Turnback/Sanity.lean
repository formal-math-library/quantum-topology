/-
Tests for turnbacks of Temperley–Lieb diagrams.
-/
import Canon.Published2.TemperleyLieb.Turnback
import Canon.Khovanov.JonesWenzlProjector.UniversalProjector
import Canon.Lemmas.TemperleyLieb.GeneratorDiagram

/-!
# Tests for turnbacks

* The turnbacks of a generator are its two arcs between neighbouring points of an edge.
* The diagrams without turnbacks are the vertical strands.
* A shifted smoothing has a turnback, in the sense of the categorified Jones–Wenzl projectors, if
  and only if its diagram has one.
-/

namespace Published2.TemperleyLiebTurnbackSanity

open TemperleyLieb TemperleyLiebB Sum

/-- Example: the first generator on three strands joins its first two bottom points by a
turnback. -/
theorem isTurnback_bottom :
    IsTurnback (Diagram.cupCap 0 (by decide) : Diagram 3 3) (inl 0) (inl 1) :=
  ⟨by decide, rfl⟩

/-- Example: the first generator on three strands joins its first two top points by a turnback. -/
theorem isTurnback_top :
    IsTurnback (Diagram.cupCap 0 (by decide) : Diagram 3 3) (inr 1) (inr 0) :=
  ⟨by decide, rfl⟩

/-- Rejected: the third strand of the first generator on three strands is no turnback. -/
theorem not_isTurnback_strand :
    ¬ IsTurnback (Diagram.cupCap 0 (by decide) : Diagram 3 3) (inl 2) (inr 2) :=
  fun h => Bool.noConfusion h.2

/-- Rejected: two points of an edge that are not joined are no ends of a turnback. -/
theorem not_isTurnback_of_ne :
    ¬ IsTurnback (Diagram.cupCap 0 (by decide) : Diagram 3 3) (inl 1) (inl 2) :=
  fun h => absurd h.1 (by decide)

/-- A diagram with the same number of points on both edges has a turnback unless it is the unit of
the Temperley–Lieb algebra, which has none. -/
theorem exists_isTurnback_iff {n : ℕ} (d : Diagram n n) :
    (∃ x y, IsTurnback d x y) ↔ d ≠ Diagram.id n := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨x | x, y, h, h'⟩ rfl
    · exact Bool.noConfusion (h'.trans (congrArg Sum.isLeft h.symm))
    · exact Bool.noConfusion (h'.trans (congrArg Sum.isLeft h.symm))
  · obtain ⟨i, hi, h'⟩ := Diagram.exists_inr_succ_of_ne_id h
    exact ⟨_, _, h', rfl⟩

/-- Linking: a shifted smoothing has a turnback if and only if its diagram has one. -/
theorem isTurnbackTangle_iff {R : Type} [CommRing R] {m n : ℕ}
    (X : BarNatan.ShiftedDotted R (m + n)) :
    BarNatan.IsTurnbackTangle X ↔ ∃ x y, IsTurnback X.smoothing.toDiagram x y := by
  constructor
  · rintro (⟨i, j, h⟩ | ⟨i, j, h⟩)
    · exact ⟨_, _, h, rfl⟩
    · exact ⟨_, _, h, rfl⟩
  · rintro ⟨i | i, j | j, h, h'⟩
    · exact Or.inl ⟨i, j, h⟩
    · exact Bool.noConfusion h'
    · exact Bool.noConfusion h'
    · exact Or.inr ⟨i, j, h⟩

end Published2.TemperleyLiebTurnbackSanity
