import Canon.Topology.Knot.FiniteType.ChordDiagram.Bialgebra

noncomputable section

namespace ChordDiagramBialgebraExampleCrossedIndicator

open LinearChordDiagram ChordDiagram

theorem pair_lt_of_lt (D : LinearChordDiagram) {i : ℕ} (hi : i < 2 * D.degree) :
    D.pair i < 2 * D.degree := by
  by_contra h
  have h1 := (D.pair_eq_self (D.pair i)).2 (by omega)
  rw [D.pair_pair] at h1
  exact absurd ((D.pair_eq_self i).1 h1.symm) (by omega)

theorem cases_degree_two (D : LinearChordDiagram) (hD : D.degree = 2) :
    (D.pair 0 = 1 ∧ D.pair 1 = 0 ∧ D.pair 2 = 3 ∧ D.pair 3 = 2) ∨
    (D.pair 0 = 2 ∧ D.pair 1 = 3 ∧ D.pair 2 = 0 ∧ D.pair 3 = 1) ∨
    (D.pair 0 = 3 ∧ D.pair 1 = 2 ∧ D.pair 2 = 1 ∧ D.pair 3 = 0) := by
  have l0 := pair_lt_of_lt D (i := 0) (by omega)
  have l1 := pair_lt_of_lt D (i := 1) (by omega)
  have l2 := pair_lt_of_lt D (i := 2) (by omega)
  have l3 := pair_lt_of_lt D (i := 3) (by omega)
  have n0 := (D.pair_eq_self 0).not.2 (by omega)
  have n1 := (D.pair_eq_self 1).not.2 (by omega)
  have n2 := (D.pair_eq_self 2).not.2 (by omega)
  have n3 := (D.pair_eq_self 3).not.2 (by omega)
  have s : ∀ i j, D.pair i = j → D.pair j = i := fun i j h => h ▸ D.pair_pair i
  have s01 := s 0 1
  have s02 := s 0 2
  have s03 := s 0 3
  have s10 := s 1 0
  have s12 := s 1 2
  have s13 := s 1 3
  have s20 := s 2 0
  have s21 := s 2 1
  have s23 := s 2 3
  have s30 := s 3 0
  have s31 := s 3 1
  have s32 := s 3 2
  rw [hD] at l0 l1 l2 l3
  omega

def crossedTwo : LinearChordDiagram where
  degree := 2
  pair i := if i < 4 then (i + 2) % 4 else i
  pair_pair i := by split_ifs <;> omega
  pair_eq_self i := by split_ifs <;> omega

def crossedFlag : ChordDiagram → Prop :=
  Quot.lift (fun D => D.degree = 2 ∧ D.pair 0 = 2) fun D E h => by
    obtain ⟨hdeg, hrot⟩ := h
    refine propext ?_
    rw [hdeg]
    by_cases hD : D.degree = 2
    · have h0 := hrot 0 (by omega)
      rw [hD] at h0
      simp only [hD, true_and]
      rcases cases_degree_two D hD with ⟨a0, a1, -, -⟩ | ⟨a0, a1, -, -⟩ | ⟨a0, a1, -, -⟩ <;>
        simp only [Nat.reduceMul, Nat.zero_add, Nat.one_mod, a1, Nat.reduceAdd, Nat.reduceMod,
          Nat.reduceSub] at h0 <;> omega
    · simp only [hD, false_and]

def crossedIndicator : ChordDiagram → ℚ := fun C =>
  haveI := Classical.propDecidable (crossedFlag C)
  if crossedFlag C then 1 else 0

theorem crossedIndicator_mk (D : LinearChordDiagram) :
    crossedIndicator (ChordDiagram.mk D) = if D.degree = 2 ∧ D.pair 0 = 2 then 1 else 0 := by
  unfold crossedIndicator
  by_cases h : D.degree = 2 ∧ D.pair 0 = 2
  · rw [if_pos (show crossedFlag (ChordDiagram.mk D) from h), if_pos h]
  · rw [if_neg (show ¬ crossedFlag (ChordDiagram.mk D) from h), if_neg h]

theorem not_hasIsolatedChord_of_crossed (D : LinearChordDiagram) (hD : D.degree = 2)
    (h0 : D.pair 0 = 2) : ¬ D.HasIsolatedChord := by
  rintro ⟨i, hi, hk⟩
  rcases cases_degree_two D hD with ⟨a0, -, -, -⟩ | ⟨a0, a1, a2, a3⟩ | ⟨a0, -, -, -⟩
  · omega
  · have hi4 : i < 4 := by
      by_contra hc
      have := (D.pair_eq_self i).2 (by omega)
      omega
    interval_cases i
    · have := hk 1 (by omega) (by omega)
      omega
    · have := hk 2 (by omega) (by omega)
      omega
    · omega
    · omega
  · omega

theorem crossedIndicator_crossedTwo : crossedIndicator (ChordDiagram.mk crossedTwo) = 1 := by
  rw [crossedIndicator_mk, if_pos]
  exact ⟨rfl, rfl⟩

theorem crossedIndicator_isolatedChords_two :
    crossedIndicator (ChordDiagram.mk (isolatedChords 2)) = 0 := by
  rw [crossedIndicator_mk, if_neg]
  rintro ⟨-, h⟩
  exact absurd h (by decide)

theorem crossedIndicator_ne_zero : crossedIndicator ≠ 0 := fun h => by
  have := congrFun h (ChordDiagram.mk crossedTwo)
  rw [crossedIndicator_crossedTwo] at this
  exact one_ne_zero this

theorem not_forall_chord_crossedIndicator_eq_zero :
    ¬ ∀ D : LinearChordDiagram, 0 < D.degree → crossedIndicator (ChordDiagram.mk D) = 0 :=
  fun h => one_ne_zero ((crossedIndicator_crossedTwo).symm.trans (h crossedTwo (by decide)))

theorem flags_of_isFourTerm {D₁ D₂ D₃ D₄ : LinearChordDiagram} (hD : D₁.degree = 2)
    (h : IsFourTerm D₁ D₂ D₃ D₄) :
    (D₂.pair 0 = 2 ↔ D₃.pair 0 = 2) ∧ (D₄.pair 0 = 2 ↔ D₁.pair 0 = 2) := by
  obtain ⟨-, -, -, a, b, ha, hab, hb, h2, h3, h4⟩ := h
  have ha4 : a < 4 := by
    by_contra hc
    have := (D₁.pair_eq_self a).2 (by omega)
    omega
  rcases cases_degree_two D₁ hD with ⟨a0, a1, a2, a3⟩ | ⟨a0, a1, a2, a3⟩ | ⟨a0, a1, a2, a3⟩ <;>
    interval_cases a <;> simp only [a1, a2, a3] at hb <;> subst hb <;>
    first | omega | simp [h2, h3, h4, Equiv.swap_apply_def, a0, a1]

theorem crossedIndicator_fourTerm {D₁ D₂ D₃ D₄ : LinearChordDiagram}
    (h : IsFourTerm D₁ D₂ D₃ D₄) :
    crossedIndicator (ChordDiagram.mk D₂) - crossedIndicator (ChordDiagram.mk D₁) +
      crossedIndicator (ChordDiagram.mk D₄) - crossedIndicator (ChordDiagram.mk D₃) = 0 := by
  rw [crossedIndicator_mk, crossedIndicator_mk, crossedIndicator_mk, crossedIndicator_mk,
    h.1, h.2.1, h.2.2.1]
  by_cases h2 : D₁.degree = 2
  · obtain ⟨f23, f41⟩ := flags_of_isFourTerm h2 h
    simp only [h2, true_and, f23, f41]
    split_ifs <;> norm_num
  · simp only [h2, false_and, if_false, sub_zero, add_zero]

theorem crossedIndicator_eq_zero_of_degree_ne (C : ChordDiagram) (hC : C.degree ≠ 2) :
    crossedIndicator C = 0 := by
  induction C using Quot.ind with
  | mk D =>
    change crossedIndicator (ChordDiagram.mk D) = 0
    rw [crossedIndicator_mk, if_neg]
    rintro ⟨h, -⟩
    exact hC h

end ChordDiagramBialgebraExampleCrossedIndicator
