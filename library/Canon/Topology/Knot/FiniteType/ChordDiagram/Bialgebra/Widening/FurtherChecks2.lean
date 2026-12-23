import Canon.Topology.Knot.FiniteType.ChordDiagram.Bialgebra

noncomputable section

namespace ChordDiagramBialgebraFurtherChecks2

open LinearChordDiagram

/-- The partner of an endpoint is an endpoint: `i < 2n → pair i < 2n`.
Module: `Canon.Topology.Knot.FiniteType.ChordDiagram.Bialgebra`.
Catalogue: qt-def-space-of-chord-diagrams-modulo-four-term-relations. -/
theorem pair_lt_of_lt (D : LinearChordDiagram) {i : ℕ} (hi : i < 2 * D.degree) :
    D.pair i < 2 * D.degree := by
  by_contra h
  have h1 := (D.pair_eq_self (D.pair i)).2 (by omega)
  rw [D.pair_pair] at h1
  exact absurd ((D.pair_eq_self i).1 h1.symm) (by omega)

/-- The chord relation is symmetric: `pair i = j → pair j = i`.
Module: `Canon.Topology.Knot.FiniteType.ChordDiagram.Bialgebra`.
Catalogue: qt-def-space-of-chord-diagrams-modulo-four-term-relations. -/
theorem pair_symm (D : LinearChordDiagram) {i j : ℕ} (h : D.pair i = j) : D.pair j = i := by
  subst h
  exact D.pair_pair i

/-- A linear diagram of order `2` has its chords `{0,1},{2,3}` (isolated), `{0,2},{1,3}`
(crossing) or `{0,3},{1,2}` (nested).
Module: `Canon.Topology.Knot.FiniteType.ChordDiagram.Bialgebra`.
Catalogue: qt-def-space-of-chord-diagrams-modulo-four-term-relations. -/
theorem cases_degree_two (D : LinearChordDiagram) (hD : D.degree = 2) :
    (D.pair 0 = 1 ∧ D.pair 1 = 0 ∧ D.pair 2 = 3 ∧ D.pair 3 = 2) ∨
    (D.pair 0 = 2 ∧ D.pair 1 = 3 ∧ D.pair 2 = 0 ∧ D.pair 3 = 1) ∨
    (D.pair 0 = 3 ∧ D.pair 1 = 2 ∧ D.pair 2 = 1 ∧ D.pair 3 = 0) := by
  have l0 := pair_lt_of_lt D (i :=0) (by omega)
  have l1 := pair_lt_of_lt D (i :=1) (by omega)
  have l2 := pair_lt_of_lt D (i :=2) (by omega)
  have l3 := pair_lt_of_lt D (i :=3) (by omega)
  have n0 := (D.pair_eq_self 0).not.2 (by omega)
  have n1 := (D.pair_eq_self 1).not.2 (by omega)
  have n2 := (D.pair_eq_self 2).not.2 (by omega)
  have n3 := (D.pair_eq_self 3).not.2 (by omega)
  have s01 : D.pair 0 = 1 → D.pair 1 = 0 := pair_symm D
  have s02 : D.pair 0 = 2 → D.pair 2 = 0 := pair_symm D
  have s03 : D.pair 0 = 3 → D.pair 3 = 0 := pair_symm D
  have s10 : D.pair 1 = 0 → D.pair 0 = 1 := pair_symm D
  have s12 : D.pair 1 = 2 → D.pair 2 = 1 := pair_symm D
  have s13 : D.pair 1 = 3 → D.pair 3 = 1 := pair_symm D
  have s20 : D.pair 2 = 0 → D.pair 0 = 2 := pair_symm D
  have s21 : D.pair 2 = 1 → D.pair 1 = 2 := pair_symm D
  have s23 : D.pair 2 = 3 → D.pair 3 = 2 := pair_symm D
  have s30 : D.pair 3 = 0 → D.pair 0 = 3 := pair_symm D
  have s31 : D.pair 3 = 1 → D.pair 1 = 3 := pair_symm D
  have s32 : D.pair 3 = 2 → D.pair 2 = 3 := pair_symm D
  rw [hD] at l0 l1 l2 l3
  omega

/-- The linear diagram of order `2` with two crossing chords `{0,2},{1,3}`.
Module: `Canon.Topology.Knot.FiniteType.ChordDiagram.Bialgebra`.
Catalogue: qt-def-space-of-chord-diagrams-modulo-four-term-relations. -/
def crossedTwo : LinearChordDiagram where
  degree := 2
  pair i := if i < 4 then (i + 2) % 4 else i
  pair_pair i := by split_ifs <;> omega
  pair_eq_self i := by split_ifs <;> omega

/-- Whether a chord diagram has order `2` and crossing chords (read on a cut: endpoint `0` is joined
to endpoint `2`); a rotation does not change it.
Module: `Canon.Topology.Knot.FiniteType.ChordDiagram.Bialgebra`.
Catalogue: qt-def-space-of-chord-diagrams-modulo-four-term-relations. -/
def crossedTwoFlag : ChordDiagram → Bool :=
  Quot.lift (fun D => decide (D.degree = 2 ∧ D.pair 0 = 2)) fun D E h => by
    obtain ⟨hdeg, hrot⟩ := h
    refine decide_eq_decide.2 ?_
    rw [hdeg]
    by_cases hD : D.degree = 2
    · have h0 := hrot 0 (by omega)
      rw [hD] at h0
      simp only [hD, true_and]
      rcases cases_degree_two D hD with ⟨a0, a1, -, -⟩ | ⟨a0, a1, -, -⟩ | ⟨a0, a1, -, -⟩ <;>
        simp only [Nat.reduceMul, Nat.zero_add, Nat.one_mod, a1, Nat.reduceAdd, Nat.reduceMod,
          Nat.reduceSub] at h0 <;> omega
    · simp only [hD, false_and]

/-- The flag on the class of a linear diagram.
Module: `Canon.Topology.Knot.FiniteType.ChordDiagram.Bialgebra`.
Catalogue: qt-def-space-of-chord-diagrams-modulo-four-term-relations. -/
theorem crossedTwoFlag_mk (D : LinearChordDiagram) :
    crossedTwoFlag (ChordDiagram.mk D) = decide (D.degree = 2 ∧ D.pair 0 = 2) := rfl

/-- The nested diagram `{0,3},{1,2}` is the isolated diagram `Θ²` cut one endpoint later.
Module: `Canon.Topology.Knot.FiniteType.ChordDiagram.Bialgebra`.
Catalogue: qt-def-space-of-chord-diagrams-modulo-four-term-relations. -/
theorem mk_nested_eq (D : LinearChordDiagram) (hD : D.degree = 2)
    (h0 : D.pair 0 = 3) (h1 : D.pair 1 = 2) (h2 : D.pair 2 = 1) (h3 : D.pair 3 = 0) :
    ChordDiagram.mk D = ChordDiagram.mk (isolatedChords 2) := by
  refine (Quot.sound ⟨hD, fun i hi => ?_⟩).symm
  change i < 2 * 2 at hi
  interval_cases i
  · rw [h0]; rfl
  · rw [h1]; rfl
  · rw [h2]; rfl
  · rw [h3]; rfl

/-- There are exactly two chord diagrams of order `2` on the circle: `Θ²` (flag `false`) and the
crossing diagram (flag `true`).
Module: `Canon.Topology.Knot.FiniteType.ChordDiagram.Bialgebra`.
Catalogue: qt-def-space-of-chord-diagrams-modulo-four-term-relations. -/
def degreeTwoEquivBool : {C : ChordDiagram // C.degree = 2} ≃ Bool where
  toFun C := crossedTwoFlag C.1
  invFun b := if b then ⟨.mk crossedTwo, rfl⟩ else ⟨.mk (isolatedChords 2), rfl⟩
  left_inv := by
    rintro ⟨C, hC⟩
    induction C using Quot.ind with
    | mk D =>
    change D.degree = 2 at hC
    refine Subtype.ext ?_
    change (if crossedTwoFlag (ChordDiagram.mk D) then _ else _ :
      {C : ChordDiagram // C.degree = 2}).1 = ChordDiagram.mk D
    rw [crossedTwoFlag_mk]
    rcases cases_degree_two D hC with ⟨a0, a1, a2, a3⟩ | ⟨a0, a1, a2, a3⟩ | ⟨a0, a1, a2, a3⟩
    · simp only [hC, a0, true_and]
      refine congrArg ChordDiagram.mk (LinearChordDiagram.ext hC.symm (funext fun i => ?_))
      simp only [isolatedChords]
      by_cases hi : i < 4
      · rw [if_pos (by omega)]
        interval_cases i <;> simp [a0, a1, a2, a3]
      · rw [if_neg (by omega)]
        exact ((D.pair_eq_self i).2 (by omega)).symm
    · simp only [hC, a0, and_self, decide_true, ↓reduceIte]
      refine congrArg ChordDiagram.mk (LinearChordDiagram.ext hC.symm (funext fun i => ?_))
      simp only [crossedTwo]
      by_cases hi : i < 4
      · rw [if_pos hi]
        interval_cases i <;> simp [a0, a1, a2, a3]
      · rw [if_neg hi]
        exact ((D.pair_eq_self i).2 (by omega)).symm
    · simp only [hC, a0, true_and]
      exact (mk_nested_eq D hC a0 a1 a2 a3).symm
  right_inv b := by
    cases b <;> rfl

/-- In a 4T quadruple of order `2`, `D₂` and `D₃` have the same flag, and so have `D₄` and `D₁`.
Module: `Canon.Topology.Knot.FiniteType.ChordDiagram.Bialgebra`.
Catalogue: qt-def-space-of-chord-diagrams-modulo-four-term-relations. -/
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
    first | omega | simp [h2, h3, h4, Equiv.swap_apply_def, a0, a1, a2, a3]

/-- Every 4T relator of order `2` is zero: `fourTermRelators K 2 = ⊥`.
Module: `Canon.Topology.Knot.FiniteType.ChordDiagram.Bialgebra`.
Catalogue: qt-def-space-of-chord-diagrams-modulo-four-term-relations. -/
theorem fourTermRelators_two_eq_bot (R : Type*) [CommRing R] :
    ChordDiagram.fourTermRelators R 2 = ⊥ := by
  refine Submodule.span_eq_bot.2 ?_
  rintro _ ⟨D, hD, h4, rfl⟩
  obtain ⟨f23, f41⟩ := flags_of_isFourTerm (hD 0) h4
  have e23 : (⟨.mk (D 1), hD 1⟩ : {C : ChordDiagram // C.degree = 2}) = ⟨.mk (D 2), hD 2⟩ := by
    refine degreeTwoEquivBool.injective ?_
    change crossedTwoFlag (.mk (D 1)) = crossedTwoFlag (.mk (D 2))
    rw [crossedTwoFlag_mk, crossedTwoFlag_mk, hD 1, hD 2]
    exact decide_eq_decide.2 (and_congr_right fun _ => f23)
  have e41 : (⟨.mk (D 3), hD 3⟩ : {C : ChordDiagram // C.degree = 2}) = ⟨.mk (D 0), hD 0⟩ := by
    refine degreeTwoEquivBool.injective ?_
    change crossedTwoFlag (.mk (D 3)) = crossedTwoFlag (.mk (D 0))
    rw [crossedTwoFlag_mk, crossedTwoFlag_mk, hD 3, hD 0]
    exact decide_eq_decide.2 (and_congr_right fun _ => f41)
  rw [e23, e41]
  abel

/-- The order-`2` dimension check: `dim A^fr_2 = 2` over a field.
Module: `Canon.Topology.Knot.FiniteType.ChordDiagram.Bialgebra`.
Catalogue: qt-def-space-of-chord-diagrams-modulo-four-term-relations. -/
theorem finrank_framedModule_two (K : Type*) [Field K] :
    Module.finrank K (ChordDiagram.FramedModule K 2) = 2 := by
  rw [(Submodule.quotEquivOfEqBot _ (fourTermRelators_two_eq_bot K)).finrank_eq,
    (Finsupp.domLCongr degreeTwoEquivBool).finrank_eq, Module.finrank_finsupp_self,
    Fintype.card_bool]

end ChordDiagramBialgebraFurtherChecks2
