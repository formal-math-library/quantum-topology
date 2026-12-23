import Canon.Topology.Knot.FiniteType.Vassiliev.PrintQuotient.Construction

namespace PrintQuotient

open LinearChordDiagram

/-- An endpoint below `2 deg D` is paired below `2 deg D`. -/
theorem pair_lt' {D : LinearChordDiagram} {i : ℕ} (hi : i < 2 * D.degree) :
    D.pair i < 2 * D.degree := by
  by_contra h
  have h1 := (D.pair_eq_self (D.pair i)).2 (by omega)
  rw [D.pair_pair] at h1
  exact absurd ((D.pair_eq_self i).1 h1.symm) (by omega)

/-- The chord `{a, b}` of a 4T quadruple has both ends below `2 deg`. -/
theorem lt_of_pair_eq {A : LinearChordDiagram} {a b : ℕ} (hab : a < b) (h : A.pair a = b) :
    b < 2 * A.degree := by
  by_contra hc
  have h1 := (A.pair_eq_self b).2 (by omega)
  rw [← h, A.pair_pair] at h1
  omega

/-- Above `2 deg`, connected sum with `Y` after is `Y` shifted. -/
theorem concat_pair_of_ge {A Y : LinearChordDiagram} {i : ℕ} (hi : 2 * A.degree ≤ i) :
    (A.concat Y).pair i = Y.pair (i - 2 * A.degree) + 2 * A.degree := by
  simp only [concat]
  rw [if_neg (by omega)]

/-- Below `2 deg`, connected sum with `Y` after is `A`. -/
theorem concat_pair_of_lt {A Y : LinearChordDiagram} {i : ℕ} (hi : i < 2 * A.degree) :
    (A.concat Y).pair i = A.pair i := by
  simp only [concat]
  rw [if_pos hi]

/-- The degree of a connected sum. -/
theorem concat_degree' (D E : LinearChordDiagram) :
    (D.concat E).degree = D.degree + E.degree := rfl

/-- A 4T quadruple stays one with a diagram put after each term. -/
theorem fourTermConcatRight : FourTermConcatRight := by
  intro Y A₁ A₂ A₃ A₄ h
  obtain ⟨h2d, h3d, h4d, a, b, ha0, hab, hpa, h2, h3, h4⟩ := h
  have hb := lt_of_pair_eq hab hpa
  refine ⟨by simp only [concat]; omega, by simp only [concat]; omega,
    by simp only [concat]; omega, a, b, ha0, hab, ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [concat_pair_of_lt (by omega), hpa]
  · by_cases hi : i < 2 * A₁.degree
    · have hs : Equiv.swap (a - 1) a i < 2 * A₁.degree := by
        rw [Equiv.swap_apply_def]; split_ifs <;> omega
      rw [concat_pair_of_lt (by omega), concat_pair_of_lt hs, h2 i]
    · rw [Equiv.swap_apply_of_ne_of_ne (x := i) (by omega) (by omega),
        concat_pair_of_ge (by omega), concat_pair_of_ge (by omega), h2d,
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  · by_cases hi : i < 2 * A₁.degree
    · have hs : (if i = b - 1 then a - 1 else if a - 1 ≤ i ∧ i < b - 1 then i + 1 else i) <
          2 * A₁.degree := by
        split_ifs <;> omega
      rw [concat_pair_of_lt (by omega), concat_pair_of_lt hs, h3 i]
    · have e1 : (if i = b - 1 then a - 1 else if a - 1 ≤ i ∧ i < b - 1 then i + 1 else i) = i := by
        split_ifs <;> omega
      rw [e1, concat_pair_of_ge (by omega), concat_pair_of_ge (by omega), h3d]
      beta_reduce
      split_ifs <;> omega
  · by_cases hi : i < 2 * A₁.degree
    · have hs : Equiv.swap (b - 1) b i < 2 * A₃.degree := by
        rw [Equiv.swap_apply_def]; split_ifs <;> omega
      rw [concat_pair_of_lt (by omega), concat_pair_of_lt hs, h4 i]
    · rw [Equiv.swap_apply_of_ne_of_ne (x := i) (by omega) (by omega),
        concat_pair_of_ge (by omega), concat_pair_of_ge (by omega), h4d, h3d,
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]

/-- Connected sum with `X` in front shifts the endpoints of `A` by `2 deg X`. -/
theorem concat_pair_shift {X A : LinearChordDiagram} (j : ℕ) :
    (X.concat A).pair (j + 2 * X.degree) = A.pair j + 2 * X.degree := by
  rw [concat_pair_of_ge (by omega), Nat.add_sub_cancel]

/-- A transposition commutes with a shift. -/
theorem swap_shift (x y z k : ℕ) :
    Equiv.swap (x + k) (y + k) (z + k) = Equiv.swap x y z + k := by
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  split_ifs <;> omega

/-- A 4T quadruple stays one with a diagram put in front of each term. -/
theorem fourTermConcatLeft : FourTermConcatLeft := by
  intro X A₁ A₂ A₃ A₄ h
  obtain ⟨h2d, h3d, h4d, a, b, ha0, hab, hpa, h2, h3, h4⟩ := h
  have hb := lt_of_pair_eq hab hpa
  refine ⟨by simp only [concat_degree']; omega, by simp only [concat_degree']; omega,
    by simp only [concat_degree']; omega, a + 2 * X.degree, b + 2 * X.degree, by omega,
    by omega, ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [concat_pair_shift, hpa]
  · rw [show a + 2 * X.degree - 1 = (a - 1) + 2 * X.degree by omega]
    by_cases hi : i < 2 * X.degree
    · have hx := pair_lt' hi
      rw [Equiv.swap_apply_of_ne_of_ne (x := i) (by omega) (by omega), concat_pair_of_lt hi,
        concat_pair_of_lt hi, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 * X.degree := ⟨i - 2 * X.degree, by omega⟩
      rw [swap_shift, concat_pair_shift, concat_pair_shift, swap_shift, h2 j]
  · by_cases hi : i < 2 * X.degree
    · have hx := pair_lt' hi
      have e1 : (if i = b + 2 * X.degree - 1 then a + 2 * X.degree - 1
          else if a + 2 * X.degree - 1 ≤ i ∧ i < b + 2 * X.degree - 1 then i + 1 else i) = i := by
        split_ifs <;> omega
      rw [e1, concat_pair_of_lt hi, concat_pair_of_lt hi]
      beta_reduce
      split_ifs <;> omega
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 * X.degree := ⟨i - 2 * X.degree, by omega⟩
      have e1 : (if j + 2 * X.degree = b + 2 * X.degree - 1 then a + 2 * X.degree - 1
          else if a + 2 * X.degree - 1 ≤ j + 2 * X.degree ∧
            j + 2 * X.degree < b + 2 * X.degree - 1 then j + 2 * X.degree + 1
          else j + 2 * X.degree) =
          (if j = b - 1 then a - 1 else if a - 1 ≤ j ∧ j < b - 1 then j + 1 else j) +
            2 * X.degree := by
        split_ifs <;> omega
      rw [e1, concat_pair_shift, concat_pair_shift, h3 j]
      beta_reduce
      split_ifs <;> omega
  · rw [show b + 2 * X.degree - 1 = (b - 1) + 2 * X.degree by omega]
    by_cases hi : i < 2 * X.degree
    · have hx := pair_lt' hi
      rw [Equiv.swap_apply_of_ne_of_ne (x := i) (by omega) (by omega), concat_pair_of_lt hi,
        concat_pair_of_lt hi, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 * X.degree := ⟨i - 2 * X.degree, by omega⟩
      rw [swap_shift, concat_pair_shift, concat_pair_shift, swap_shift, h4 j]

end PrintQuotient
