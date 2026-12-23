/-
Tests for the admissible diagrams of the Fuss–Catalan algebras.
-/
import Canon.TemperleyLieb.FussCatalan.Admissible
import Canon.TemperleyLieb.FussCatalan.Trace
import Canon.Lemmas.TemperleyLieb.FussCatalan
import Canon.Lemmas.TemperleyLieb.FussCatalanCount
import Canon.Lemmas.TemperleyLieb.FussCatalan.BoundaryWord

/-!
# Tests for admissible diagrams

Two colours give the Fuss–Catalan numbers `1, 1, 3, 12, …`; on two blocks the three diagrams
include the nested arcs, which a colouring without reflection forbids, and with three colours the
nested arcs are admissible too; one block has only the identity, and with one colour every
diagram is admissible.
-/

namespace TemperleyLiebB.FussCatalanAdmissibleSanity

open TemperleyLiebB FussCatalan

/-- Two blocks have exactly three admissible diagrams. -/
theorem natCard_two : Nat.card (AdmissibleDiagram 2 2) = 3 :=
  FussCatalan.natCard_colouredDiagram_two_two

/-- The diagram with two nested arcs on each edge is admissible on two blocks. -/
theorem exists_nest : ∃ D : AdmissibleDiagram 2 2, D.1 = FussCatalan.nest :=
  ⟨⟨FussCatalan.nest, by decide +kernel⟩, rfl⟩

/-- With three colours the second block runs backwards: all three nested arcs on each edge are
admissible on two blocks. -/
theorem exists_nest_three : ∃ D : AdmissibleDiagram 3 2, ∀ t,
    D.1.1 (Sum.inl t) = Sum.inl t.rev ∧ D.1.1 (Sum.inr t) = Sum.inr t.rev :=
  ⟨⟨Diagram.nestedArcs 3, by decide +kernel⟩, by decide +kernel⟩

/-- So two blocks of three colours have more admissible diagrams than the identity. -/
theorem nontrivial_three : Nontrivial (AdmissibleDiagram 3 2) :=
  ⟨ColouredDiagram.id (colour 3) (2 * 3), ⟨Diagram.nestedArcs 3, by decide +kernel⟩,
    fun h => absurd (congrArg (fun D => D.1.1 (Sum.inl 0)) h) (by decide +kernel)⟩

/-- Two colours give the Fuss–Catalan numbers: on three blocks there are `12` diagrams. -/
theorem natCard_fussCatalan :
    (∀ n, (2 * n + 1) * Nat.card (AdmissibleDiagram 2 n) = (3 * n).choose n) ∧
      Nat.card (AdmissibleDiagram 2 3) = 12 := by
  have h : ∀ n, (2 * n + 1) * Nat.card (AdmissibleDiagram 2 n) = (3 * n).choose n :=
    natCard_colouredDiagram_two
  refine ⟨h, ?_⟩
  have h3 := h 3
  have h84 : (3 * 3).choose 3 = 84 := by rfl
  rw [h84] at h3
  omega

/-- One block has one admissible diagram, the identity. -/
theorem eq_id_one {k : ℕ} [NeZero k] (D : AdmissibleDiagram k 1) :
    D = ColouredDiagram.id (colour k) (1 * k) :=
  FussCatalan.eq_id_of_one D

/-- With one colour the admissible diagrams are all diagrams. -/
theorem card_one_colour (n : ℕ) :
    Nat.card (AdmissibleDiagram 1 n) = Nat.card (Diagram (n * 1) (n * 1)) :=
  Nat.card_congr (Equiv.subtypeUnivEquiv fun D => FussCatalan.isColoured_one D)

end TemperleyLiebB.FussCatalanAdmissibleSanity
