/-
Tests for the chord diagram without chords.
-/
import Canon.Lemmas.ChordDiagram.Coproduct
import Canon.Published2.ChordSeries.EmptyDiagram

/-!
# Tests for the chord diagram without chords

There is exactly one chord diagram of order zero on `k` circles; its class is not zero and spans
the part of degree zero. On one circle it is the unit of the algebra of chord diagrams.
-/

namespace Published2.ChordSeries.EmptyDiagramSanity

open ChordDiagram

variable {k : ℕ} (R : Type*) [CommRing R]

/-- The diagram without chords is the only chord diagram of order zero. -/
theorem order_eq_zero_iff (D : OnCircles k) : D.order = 0 ↔ D = emptyDiagram k := by
  constructor
  · obtain ⟨w, hw, rfl⟩ := D.exists_mk
    intro h
    rw [OnCircles.order_mk_eq_card hw, Finset.card_eq_zero, List.toFinset_eq_empty_iff] at h
    have e : w = fun _ => [] := funext fun c => List.eq_nil_iff_forall_not_mem.2 fun a ha =>
      List.not_mem_nil (h ▸ mem_flat.2 ⟨c, ha⟩)
    subst e
    rfl
  · rintro rfl
    exact OnCircles.order_mk_empty

/-- It is not the diagram with one chord on one circle. -/
theorem emptyDiagram_ne : emptyDiagram 1 ≠ OnCircles.mk ![[0, 0]] (by decide) := by
  intro h
  have := (order_eq_zero_iff _).2 h.symm
  rw [OnCircles.order_mk] at this
  exact absurd this (by decide)

/-- On one circle the class of the diagram without chords is the unit of the algebra of chord
diagrams. -/
theorem emptyClass_one : emptyClass R 1 = 1 :=
  rfl

/-- The class of the diagram without chords is not zero. -/
theorem emptyClass_ne_zero [Nontrivial R] : emptyClass R k ≠ 0 :=
  Space.of_empty_ne_zero R

/-- The class of the diagram without chords spans the part of degree zero. -/
theorem degree_zero : Space.degree R k 0 = Submodule.span R {emptyClass R k} := by
  have h : {D : OnCircles k | D.order = 0} = {emptyDiagram k} := Set.ext fun D =>
    order_eq_zero_iff D
  rw [Space.degree, h, Set.image_singleton]
  rfl

end Published2.ChordSeries.EmptyDiagramSanity
