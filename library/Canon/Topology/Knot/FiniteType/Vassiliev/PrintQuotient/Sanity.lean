import Canon.Topology.Knot.FiniteType.Vassiliev.PrintQuotient
import Mathlib.Algebra.DualNumber

namespace PrintQuotientSanity

open LinearChordDiagram PrintQuotient

/-- Two diagrams of the same degree with the same partners below `2 deg` are equal. -/
theorem eq_of_pair_lt {D E : LinearChordDiagram} (hd : D.degree = E.degree)
    (h : ∀ i < 2 * D.degree, D.pair i = E.pair i) : D = E := by
  ext i
  · exact hd
  · by_cases hi : i < 2 * D.degree
    · exact h i hi
    · rw [(D.pair_eq_self i).2 (by omega), (E.pair_eq_self i).2 (by omega)]

/-- The degree-2 diagram `{0, 1}, {2, 3}`. -/
def parallel : LinearChordDiagram where
  degree := 2
  pair i := if i = 0 then 1 else if i = 1 then 0 else if i = 2 then 3 else if i = 3 then 2 else i
  pair_pair i := by
    rcases Nat.lt_or_ge i 4 with h | h
    · interval_cases i <;> decide
    · have : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 3 := by omega
      simp [this]
  pair_eq_self i := by split_ifs <;> omega

/-- The degree-2 diagram `{0, 3}, {1, 2}`. -/
def nested : LinearChordDiagram where
  degree := 2
  pair i := if i = 0 then 3 else if i = 3 then 0 else if i = 1 then 2 else if i = 2 then 1 else i
  pair_pair i := by
    rcases Nat.lt_or_ge i 4 with h | h
    · interval_cases i <;> decide
    · have : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 3 := by omega
      simp [this]
  pair_eq_self i := by split_ifs <;> omega

/-- The degree-2 diagram `{0, 2}, {1, 3}`. -/
def crossed : LinearChordDiagram where
  degree := 2
  pair i := if i = 0 then 2 else if i = 2 then 0 else if i = 1 then 3 else if i = 3 then 1 else i
  pair_pair i := by
    rcases Nat.lt_or_ge i 4 with h | h
    · interval_cases i <;> decide
    · have : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 3 := by omega
      simp [this]
  pair_eq_self i := by split_ifs <;> omega

/-- The degree-3 diagram `{0, 3}, {1, 4}, {2, 5}` (three pairwise crossing chords). -/
def k3 : LinearChordDiagram where
  degree := 3
  pair i := if i = 0 then 3 else if i = 3 then 0 else if i = 1 then 4 else if i = 4 then 1
    else if i = 2 then 5 else if i = 5 then 2 else i
  pair_pair i := by
    rcases Nat.lt_or_ge i 6 with h | h
    · interval_cases i <;> decide
    · have : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 3 ∧ i ≠ 4 ∧ i ≠ 5 := by omega
      simp only [this, if_false]
  pair_eq_self i := by split_ifs <;> omega

/-- The degree-3 diagram `{0, 2}, {1, 4}, {3, 5}`. -/
def h3 : LinearChordDiagram where
  degree := 3
  pair i := if i = 0 then 2 else if i = 2 then 0 else if i = 1 then 4 else if i = 4 then 1
    else if i = 3 then 5 else if i = 5 then 3 else i
  pair_pair i := by
    rcases Nat.lt_or_ge i 6 with h | h
    · interval_cases i <;> decide
    · have : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 3 ∧ i ≠ 4 ∧ i ≠ 5 := by omega
      simp only [this, if_false]
  pair_eq_self i := by split_ifs <;> omega

/-- The degree-3 diagram `{0, 4}, {1, 3}, {2, 5}` (a rotation of `h3`). -/
def h3Right : LinearChordDiagram where
  degree := 3
  pair i := if i = 0 then 4 else if i = 4 then 0 else if i = 1 then 3 else if i = 3 then 1
    else if i = 2 then 5 else if i = 5 then 2 else i
  pair_pair i := by
    rcases Nat.lt_or_ge i 6 with h | h
    · interval_cases i <;> decide
    · have : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 3 ∧ i ≠ 4 ∧ i ≠ 5 := by omega
      simp only [this, if_false]
  pair_eq_self i := by split_ifs <;> omega

/-- The degree-3 diagram `{0, 3}, {1, 5}, {2, 4}`. -/
def s2 : LinearChordDiagram where
  degree := 3
  pair i := if i = 0 then 3 else if i = 3 then 0 else if i = 1 then 5 else if i = 5 then 1
    else if i = 2 then 4 else if i = 4 then 2 else i
  pair_pair i := by
    rcases Nat.lt_or_ge i 6 with h | h
    · interval_cases i <;> decide
    · have : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 3 ∧ i ≠ 4 ∧ i ≠ 5 := by omega
      simp only [this, if_false]
  pair_eq_self i := by split_ifs <;> omega

/-- The degree-3 diagram `{0, 2}, {1, 5}, {3, 4}`. -/
def s3 : LinearChordDiagram where
  degree := 3
  pair i := if i = 0 then 2 else if i = 2 then 0 else if i = 1 then 5 else if i = 5 then 1
    else if i = 3 then 4 else if i = 4 then 3 else i
  pair_pair i := by
    rcases Nat.lt_or_ge i 6 with h | h
    · interval_cases i <;> decide
    · have : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 3 ∧ i ≠ 4 ∧ i ≠ 5 := by omega
      simp only [this, if_false]
  pair_eq_self i := by split_ifs <;> omega

/-- The diagram with one chord `{0, 1}`. -/
def oneChord : LinearChordDiagram where
  degree := 1
  pair i := if i = 0 then 1 else if i = 1 then 0 else i
  pair_pair i := by
    rcases Nat.lt_or_ge i 2 with h | h
    · interval_cases i <;> decide
    · have : i ≠ 0 ∧ i ≠ 1 := by omega
      simp [this]
  pair_eq_self i := by split_ifs <;> omega

/-- The character `D ↦ 2 ^ deg D` of `A(○)`. -/
noncomputable def twoPowDegree : ChordDiagramAlgebra ℚ →ₐ[ℚ] ℚ :=
  RingQuot.liftAlgHom ℚ ⟨liftMul ℚ (fun D => (2 : ℚ) ^ D.degree)
      (show (2 : ℚ) ^ empty.degree = 1 from pow_zero _)
      (fun D E => show (2 : ℚ) ^ (D.concat E).degree = _ from pow_add _ _ _),
    fun _ _ h => h.map_eq _
      (fun _ _ _ _ h => by rw [liftMul_of, liftMul_of, liftMul_of, liftMul_of, h.1, h.2.1, h.2.2.1])
      fun _ _ h => by rw [liftMul_of, liftMul_of, h.1]⟩

/-- An endpoint below `2 deg D` is paired below `2 deg D`. -/
theorem pair_lt {D : LinearChordDiagram} {i : ℕ} (hi : i < 2 * D.degree) :
    D.pair i < 2 * D.degree := by
  by_contra h
  have h1 := (D.pair_eq_self (D.pair i)).2 (by omega)
  rw [D.pair_pair] at h1
  exact absurd ((D.pair_eq_self i).1 h1.symm) (by omega)

/-- `i` is paired with `j` iff `j` is paired with `i`. -/
theorem pair_eq_comm {D : LinearChordDiagram} {i j : ℕ} : D.pair i = j ↔ D.pair j = i :=
  ⟨fun h => h ▸ D.pair_pair i, fun h => h ▸ D.pair_pair j⟩

/-- In degree 2, `0` is paired with `2` exactly when `1` is paired with `3`. -/
theorem pair_zero_eq_two_iff {D : LinearChordDiagram} (hD : D.degree = 2) :
    D.pair 0 = 2 ↔ D.pair 1 = 3 := by
  have h0 := pair_lt (D := D) (i := 0) (by omega)
  have h1 := pair_lt (D := D) (i := 1) (by omega)
  have n0 : D.pair 0 ≠ 0 := fun h => by have := (D.pair_eq_self 0).1 h; omega
  have n1 : D.pair 1 ≠ 1 := fun h => by have := (D.pair_eq_self 1).1 h; omega
  rw [hD] at h0 h1
  constructor
  · intro h
    have h2 := pair_eq_comm.1 h
    have a : D.pair 1 ≠ 0 := fun e => by have := pair_eq_comm.1 e; omega
    have b : D.pair 1 ≠ 2 := fun e => by have := pair_eq_comm.1 e; omega
    omega
  · intro h
    have h3 := pair_eq_comm.1 h
    have a : D.pair 0 ≠ 1 := fun e => by have := pair_eq_comm.1 e; omega
    have b : D.pair 0 ≠ 3 := fun e => by have := pair_eq_comm.1 e; omega
    omega

/-- Rotation preserves the crossed class `deg D = 2 ∧ pair 0 = 2`. -/
theorem crossed_class_iff_of_isRotation {D E : LinearChordDiagram} (h : D.IsCutShift E) :
    (D.degree = 2 ∧ D.pair 0 = 2) ↔ (E.degree = 2 ∧ E.pair 0 = 2) := by
  obtain ⟨hdeg, hE⟩ := h
  rw [hdeg]
  refine and_congr_right fun hD => ?_
  have h0 : E.pair 0 = (D.pair 1 + 3) % 4 := by simpa [hD] using hE 0 (by omega)
  have h1 := pair_lt (D := D) (i := 1) (by omega)
  rw [hD] at h1
  rw [pair_zero_eq_two_iff hD, h0]
  omega

/-- In degree 2, a chord `{a, b}` forces the other two endpoints `c, d` to be paired. -/
theorem pair_of_degree_two {D : LinearChordDiagram} (hD : D.degree = 2) {a b c d : ℕ}
    (hab : D.pair a = b) (ha : a < 4) (hb : b < 4) (hc : c < 4) (hd : d < 4) (h1 : a ≠ c)
    (h2 : b ≠ c) (h3 : c ≠ d) (h4 : a ≠ d) (h5 : b ≠ d) : D.pair c = d := by
  have hlt := pair_lt (D := D) (i := c) (by omega)
  have n : D.pair c ≠ c := fun h => by have := (D.pair_eq_self c).1 h; omega
  have na : D.pair c ≠ a := fun e => by have := pair_eq_comm.1 e; omega
  have hba := pair_eq_comm.1 hab
  have nab : b ≠ a := fun e => by rw [e] at hab; have := (D.pair_eq_self a).1 hab; omega
  have nb : D.pair c ≠ b := fun e => by have := pair_eq_comm.1 e; omega
  omega

/-- The algebra map `A(○) → ℚ[ε]` sending the empty diagram to `1`, the crossed class to
`ε` and every other diagram to `0`. -/
noncomputable def crossedCharacter : ChordDiagramAlgebra ℚ →ₐ[ℚ] DualNumber ℚ :=
  RingQuot.liftAlgHom ℚ ⟨liftMul ℚ (fun D =>
      if D.degree = 0 then (1 : DualNumber ℚ) else
        if D.degree = 2 ∧ D.pair 0 = 2 then DualNumber.eps else 0)
    (by simp [LinearChordDiagram.empty])
    (fun D E => by
      have hp : (D.concat E).pair 0 =
          if 0 < 2 * D.degree then D.pair 0 else E.pair 0 + 2 * D.degree := by
        simp [LinearChordDiagram.concat]
      rw [show (D.concat E).degree = D.degree + E.degree from rfl, hp]
      by_cases hD : D.degree = 0
      · simp [hD]
      have h0 := pair_lt (D := D) (i := 0) (by omega)
      by_cases hE : E.degree = 0
      · simp [hE, show 0 < 2 * D.degree by omega]
      have hn : ¬ (D.degree + E.degree = 2 ∧
          (if 0 < 2 * D.degree then D.pair 0 else E.pair 0 + 2 * D.degree) = 2) := by
        rintro ⟨h1, h2⟩
        rw [if_pos (by omega)] at h2
        omega
      rw [if_neg hD, if_neg hE, if_neg (show ¬ D.degree + E.degree = 0 by omega), if_neg hn]
      split_ifs <;> simp),
    fun _ _ h => h.map_eq _
    (fun D₁ D₂ D₃ D₄ h => by
      obtain ⟨h2, h3, h4, a, b, ha, hab, hpab, hD2, hD3, hD4⟩ := h
      rw [liftMul_of, liftMul_of, liftMul_of, liftMul_of]
      simp only [h2, h3, h4]
      by_cases hd : D₁.degree = 2
      · simp only [hd, OfNat.ofNat_ne_zero, if_false, true_and]
        have ha4 : a < 4 := by
          by_contra h
          have := (D₁.pair_eq_self a).2 (by omega)
          omega
        have hb4 : b < 4 := by have := pair_lt (D := D₁) (i := a) (by omega); omega
        have e2 := hD2 0
        have e3 := hD3 0
        have e4 := hD4 0
        interval_cases a <;> interval_cases b
        · have v0 := pair_of_degree_two hd hpab (c := 0) (d := 3) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          simp [Equiv.swap_apply_def, hpab] at e2 e3 e4
          simp [e2, e3, e4, v0]
        · have v0 := pair_of_degree_two hd hpab (c := 0) (d := 2) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          simp [Equiv.swap_apply_def, hpab] at e2 e3 e4
          simp [e2, e3, e4, v0]
        · have v0 := pair_of_degree_two hd hpab (c := 0) (d := 1) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          simp [Equiv.swap_apply_def, v0] at e2 e3 e4
          simp [e2, e3, e4, v0]
      · simp only [hd, false_and, if_false])
    fun _ _ h => by
      rw [liftMul_of, liftMul_of]
      simp only [h.1, crossed_class_iff_of_isRotation h]⟩

end PrintQuotientSanity

