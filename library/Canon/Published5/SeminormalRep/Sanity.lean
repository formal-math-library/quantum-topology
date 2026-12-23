/-
Tests for the seminormal representations of the Hecke algebra.
-/
import Canon.Lemmas.Hecke.Seminormal.AdmissibleField
import Canon.Lemmas.Hecke.Seminormal.Bridge
import Canon.Lemmas.Hecke.Seminormal.Invariant
import Canon.Published5.SeminormalRep
import Mathlib.Algebra.Field.Rat

/-!
# Tests for the seminormal representations

The representations of one row and of one column are the two characters of the Hecke algebra, the
generators of the hook with three cells have the expected matrices, the formula is the published one
for the generators `q⁻¹ T_i`, the representations are irreducible and those of different diagrams
have no common part, and the Jucys–Murphy elements act by the quantum integers of the contents.
-/

namespace Published5.SeminormalRepSanity

open HeckeAlgebraB HeckeAlgebraB.Seminormal

variable {k : Type*} [Field k] {t : k} {m : ℕ} {μ : YoungDiagram}

/-- The number `2` is a generic parameter of the rational numbers. -/
theorem isGeneric_two : IsGeneric (2 : ℚ) := by
  have h := (isGeneric_iff_admissible (Units.mk0 (2 : ℚ) two_ne_zero)).2
    (ContentRep.admissible_of_pow_ne_one _ fun j hj h => by
      have h1 : (1 : ℚ) < 2 ^ j := one_lt_pow₀ (by norm_num) hj.ne'
      exact h1.ne' h)
  exact h

/-- On a diagram with one row every generator acts as the multiplication by `t`. -/
theorem T_of_row (ht : IsGeneric t) (hμ : μ.card = m) (h : ∀ c ∈ μ, c.1 = 0) (i : Fin (m - 1)) :
    seminormalRep ht hμ (HeckeAlgebraB.T (t - 1) t i) = t • 1 := by
  rw [seminormalRep_T, seminormalOperator_eq_conj ht hμ, sop_eq_of_row ht (ordConnected_cells μ)
    (fun a ha b hb => (h a ha).trans (h b hb).symm), map_smul]
  congr 1
  exact map_one ((Finsupp.domLCongr (Tableau.fillingEquiv hμ)).symm.conjAlgEquiv k)

/-- On a diagram with one column every generator acts as the multiplication by `-1`. -/
theorem T_of_column (ht : IsGeneric t) (hμ : μ.card = m) (h : ∀ c ∈ μ, c.2 = 0)
    (i : Fin (m - 1)) : seminormalRep ht hμ (HeckeAlgebraB.T (t - 1) t i) = -1 := by
  rw [seminormalRep_T, seminormalOperator_eq_conj ht hμ, sop_eq_of_col ht (ordConnected_cells μ)
    (fun a ha b hb => (h a ha).trans (h b hb).symm)]
  have h1 : (Finsupp.domLCongr (Tableau.fillingEquiv hμ)).symm.conjAlgEquiv k
      (1 : Module.End k (Std μ.cells m →₀ k)) = 1 := map_one _
  exact (map_neg _ _).trans (congrArg Neg.neg h1)

/-- The value of a generator on the basis vector of a tableau `T` that stays a standard tableau `S`
when the two numbers are exchanged. -/
theorem T_single (ht : IsGeneric t) (hμ : μ.card = m) (i : Fin (m - 1))
    (S T : StandardYoungTableau μ)
    (h : ∀ r c, S.entry r c = Equiv.swap (i + 1 : ℕ) (i + 2) (T.entry r c)) :
    seminormalRep ht hμ (HeckeAlgebraB.T (t - 1) t i) (Finsupp.single T 1) =
      (t ^ axialDistance T (i + 1) (i + 2) / qInt t (axialDistance T (i + 1) (i + 2))) •
          Finsupp.single T 1 +
        (qInt t (axialDistance T (i + 1) (i + 2) + 1) /
          qInt t (axialDistance T (i + 1) (i + 2))) • Finsupp.single S 1 := by
  have h' : (fun r c => Equiv.swap (i + 1 : ℕ) (i + 2) (T.entry r c)) = S.entry :=
    funext fun r => funext fun c => (h r c).symm
  rw [seminormalRep_T, seminormalOperator, Finsupp.linearCombination_single, one_smul, h',
    fillingVector_entry]

/-- The quantum integers `[2]`, `[3]`, `[-1]` and `[-2]`. -/
theorem qInt_values (ht : t ≠ 0) :
    qInt t 2 = 1 + t ∧ qInt t 3 = 1 + t + t ^ 2 ∧ qInt t (-1) = -t⁻¹ ∧
      qInt t (-2) = -(t⁻¹ ^ 2 * (1 + t)) := by
  have h2 : qInt t 2 = 1 + t := by
    simpa [Finset.sum_range_succ] using qInt_natCast t 2
  refine ⟨h2, by simpa [Finset.sum_range_succ] using qInt_natCast t 3, ?_, ?_⟩
  · rw [qInt_neg ht, qInt_one ht, zpow_neg_one, mul_one]
  · rw [qInt_neg ht, h2, zpow_neg, inv_pow, zpow_ofNat]

/-- The content of the number of a cell is the content of the cell. -/
theorem entryContent_entry (T : StandardYoungTableau μ) {c : ℕ × ℕ} (hc : c ∈ μ) :
    entryContent T (T.entry c.1 c.2) = c.2 - c.1 := by
  obtain ⟨h1, h2⟩ := Tableau.entry_pos_le T hc
  obtain ⟨j, hj⟩ : ∃ j, T.entry c.1 c.2 = j + 1 := ⟨_, (Nat.sub_add_cancel h1).symm⟩
  rw [hj, entryContent_eq rfl T ⟨j, by omega⟩, Tableau.cell_eq T rfl ⟨j, by omega⟩ hc hj]
  rfl

/-- In a tableau with three cells, two of which are beside and below the corner, the corner carries
`1` and there are no other cells. -/
theorem hook_entries (hμ : μ.card = 3) (T : StandardYoungTableau μ) (h1 : T.entry 0 1 ≠ 0)
    (h2 : T.entry 1 0 ≠ 0) : T.entry 0 0 = 1 ∧
      ∀ r c, (r, c) ≠ (0, 0) → (r, c) ≠ (0, 1) → (r, c) ≠ (1, 0) → T.entry r c = 0 := by
  have m1 : (0, 1) ∈ μ := not_not.1 fun h => h1 ((Tableau.entry_eq_zero_iff T 0 1).2 h)
  have m2 : (1, 0) ∈ μ := not_not.1 fun h => h2 ((Tableau.entry_eq_zero_iff T 1 0).2 h)
  have m0 : (0, 0) ∈ μ := μ.up_left_mem le_rfl (Nat.zero_le 1) m1
  have hcells : ({(0, 0), (0, 1), (1, 0)} : Finset (ℕ × ℕ)) = μ.cells :=
    Finset.eq_of_subset_of_card_le (by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl
      exacts [m0, m1, m2]) hμ.le
  constructor
  · obtain ⟨c, hc, h⟩ := Tableau.exists_cell T hμ 0
    have h3 := Tableau.entry_le_entry T hc (c := (0, 0))
      (Prod.mk_le_mk.2 ⟨Nat.zero_le _, Nat.zero_le _⟩)
    have h4 := (Tableau.entry_pos_le T m0).1
    simp only at h3 h4
    have h5 : T.entry c.1 c.2 = 1 := h
    omega
  · intro r c n0 n1 n2
    rw [Tableau.entry_eq_zero_iff, ← YoungDiagram.mem_cells, ← hcells]
    simp only [Finset.mem_insert, Finset.mem_singleton, n0, n1, n2, or_self, not_false_eq_true]

/-- **The representation of the hook with three cells.** Let `v` be the basis vector of the tableau
with rows `1 2` and `3`, and `w` the one of the tableau with rows `1 3` and `2`. The first generator
sends `v` to `t v` and `w` to `-w`; the second sends `v` to `(-v + t w) / (1 + t)` and `w` to
`((1 + t + t²) v + t² w) / (1 + t)`. -/
theorem T_hook (ht : IsGeneric t) (hμ : μ.card = 3) (S T : StandardYoungTableau μ)
    (hS : S.entry 0 1 = 2 ∧ S.entry 1 0 = 3) (hT : T.entry 0 1 = 3 ∧ T.entry 1 0 = 2)
    (v w : StandardYoungTableau μ →₀ k) (hv : v = Finsupp.single S 1)
    (hw : w = Finsupp.single T 1) :
    seminormalRep ht hμ (HeckeAlgebraB.T (t - 1) t (0 : Fin 2)) v = t • v ∧
      seminormalRep ht hμ (HeckeAlgebraB.T (t - 1) t (0 : Fin 2)) w = -w ∧
      seminormalRep ht hμ (HeckeAlgebraB.T (t - 1) t (1 : Fin 2)) v =
        (1 + t)⁻¹ • (-v + t • w) ∧
      seminormalRep ht hμ (HeckeAlgebraB.T (t - 1) t (1 : Fin 2)) w =
        (1 + t)⁻¹ • ((1 + t + t ^ 2) • v + t ^ 2 • w) := by
  obtain ⟨S1, S2⟩ := hS
  obtain ⟨T1, T2⟩ := hT
  obtain ⟨S0, Sn⟩ := hook_entries hμ S (S1 ▸ two_ne_zero) (S2 ▸ three_ne_zero)
  obtain ⟨T0, Tn⟩ := hook_entries hμ T (T1 ▸ three_ne_zero) (T2 ▸ two_ne_zero)
  have mem : ∀ {r c}, S.entry r c ≠ 0 → (r, c) ∈ μ := fun h =>
    not_not.1 fun h' => h ((Tableau.entry_eq_zero_iff S _ _).2 h')
  have m0 : (0, 0) ∈ μ := mem (S0 ▸ one_ne_zero)
  have m1 : (0, 1) ∈ μ := mem (S1 ▸ two_ne_zero)
  have m2 : (1, 0) ∈ μ := mem (S2 ▸ three_ne_zero)
  have a0 : entryContent S 1 = 0 := by simpa [S0] using entryContent_entry S m0
  have a1 : entryContent S 2 = 1 := by simpa [S1] using entryContent_entry S m1
  have a2 : entryContent S 3 = -1 := by simpa [S2] using entryContent_entry S m2
  have b0 : entryContent T 1 = 0 := by simpa [T0] using entryContent_entry T m0
  have b1 : entryContent T 3 = 1 := by simpa [T1] using entryContent_entry T m1
  have b2 : entryContent T 2 = -1 := by simpa [T2] using entryContent_entry T m2
  obtain ⟨h2, h3, hn1, hn2⟩ := qInt_values ht.ne_zero
  have h0 := ht.ne_zero
  have h1 := ht.one_add_ne_zero
  have hs : ∀ r c, T.entry r c = Equiv.swap 2 3 (S.entry r c) := fun r c => by
    by_cases n0 : (r, c) = (0, 0)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj n0
      rw [S0, T0]
      rfl
    by_cases n1 : (r, c) = (0, 1)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj n1
      rw [S1, T1, Equiv.swap_apply_left]
    by_cases n2 : (r, c) = (1, 0)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj n2
      rw [S2, T2, Equiv.swap_apply_right]
    rw [Sn r c n0 n1 n2, Tn r c n0 n1 n2]
    rfl
  subst hv hw
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hd : axialDistance S 1 2 = 1 := by rw [axialDistance, a0, a1, sub_zero]
    have hz : fillingVector k μ (fun r c => Equiv.swap 1 2 (S.entry r c)) = 0 := by
      rw [fillingVector, dif_neg]
      rintro ⟨U, hU⟩
      have h : U.entry 0 0 ≤ U.entry 0 1 := U.row_weak' Nat.one_pos m1
      have e0 : U.entry 0 0 = Equiv.swap 1 2 (S.entry 0 0) := congrFun (congrFun hU 0) 0
      have e1 : U.entry 0 1 = Equiv.swap 1 2 (S.entry 0 1) := congrFun (congrFun hU 0) 1
      rw [e0, e1, S0, S1, Equiv.swap_apply_left, Equiv.swap_apply_right] at h
      omega
    rw [seminormalRep_T, seminormalOperator, Finsupp.linearCombination_single, one_smul]
    change (t ^ axialDistance S 1 2 / qInt t (axialDistance S 1 2)) • _ +
      _ • fillingVector k μ (fun r c => Equiv.swap 1 2 (S.entry r c)) = _
    rw [hd, hz, smul_zero, add_zero, qInt_one h0, zpow_one, div_one]
  · have hd : axialDistance T 1 2 = -1 := by rw [axialDistance, b0, b2, sub_zero]
    rw [seminormalRep_T, seminormalOperator, Finsupp.linearCombination_single, one_smul]
    change (t ^ axialDistance T 1 2 / qInt t (axialDistance T 1 2)) • _ +
      (qInt t (axialDistance T 1 2 + 1) / _) • _ = _
    rw [hd, neg_add_cancel, qInt_zero, zero_div, zero_smul, add_zero, hn1, zpow_neg_one,
      div_neg, div_self (inv_ne_zero h0), neg_smul, one_smul]
  · have hd : axialDistance S 2 3 = -2 := by
      rw [axialDistance, a1, a2]
      norm_num
    refine (T_single ht hμ (1 : Fin 2) T S hs).trans ?_
    change (t ^ axialDistance S 2 3 / qInt t (axialDistance S 2 3)) • _ +
      (qInt t (axialDistance S 2 3 + 1) / qInt t (axialDistance S 2 3)) • _ = _
    rw [hd, show (-2 : ℤ) + 1 = -1 by norm_num, hn1, hn2, smul_add, smul_neg, ← neg_smul, smul_smul]
    congr 2
    · rw [zpow_neg, zpow_ofNat]
      field_simp
    · field_simp
  · have hd : axialDistance T 2 3 = 2 := by
      rw [axialDistance, b1, b2]
      norm_num
    have hs' : ∀ r c, S.entry r c = Equiv.swap 2 3 (T.entry r c) := fun r c => by
      rw [hs, Equiv.swap_apply_self]
    refine (T_single ht hμ (1 : Fin 2) S T hs').trans ?_
    change (t ^ axialDistance T 2 3 / qInt t (axialDistance T 2 3)) • _ +
      (qInt t (axialDistance T 2 3 + 1) / qInt t (axialDistance T 2 3)) • _ = _
    rw [hd, show (2 : ℤ) + 1 = 3 by norm_num, h2, h3, smul_add, smul_smul, smul_smul, add_comm]
    congr 2
    · field_simp
    · rw [zpow_ofNat]
      field_simp

/-- **The published formula.** For `t = q²` with `q² ≠ 1`, write `c` and `c'` for the powers of `q²`
with the contents of the numbers `i + 1` and `i + 2` of `T` as exponents. The element `σ = q⁻¹ T_i`
sends the basis vector of `T` to `(q - q⁻¹) c' / (c' - c)` times itself plus
`(q c' - q⁻¹ c) / (c' - c)` times the basis vector of `T` with the two numbers exchanged. -/
theorem published_formula (q : k) (hq : q ≠ 0) (h1 : q ^ 2 ≠ 1) (ht : IsGeneric (q ^ 2))
    (hμ : μ.card = m) (i : Fin (m - 1)) (T : StandardYoungTableau μ) (c c' : k)
    (hc : c = (q ^ 2) ^ entryContent T (i + 1)) (hc' : c' = (q ^ 2) ^ entryContent T (i + 2)) :
    seminormalRep ht hμ (q⁻¹ • HeckeAlgebraB.T (q ^ 2 - 1) (q ^ 2) i) (Finsupp.single T 1) =
      ((q - q⁻¹) * c' / (c' - c)) • Finsupp.single T 1 +
        ((q * c' - q⁻¹ * c) / (c' - c)) •
          fillingVector k μ fun r s => Equiv.swap (i + 1 : ℕ) (i + 2) (T.entry r s) := by
  have h0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
  have h1' : q ^ 2 - 1 ≠ 0 := sub_ne_zero.2 h1
  have hc0 : c ≠ 0 := hc ▸ zpow_ne_zero _ h0
  have hd : (q ^ 2) ^ axialDistance T (i + 1) (i + 2) = c' / c := by
    rw [axialDistance, zpow_sub₀ h0, ← hc, ← hc']
  have hQ : qInt (q ^ 2) (axialDistance T (i + 1) (i + 2)) = (c' / c - 1) / (q ^ 2 - 1) := by
    rw [qInt, if_neg h1, hd]
  have hQ' : qInt (q ^ 2) (axialDistance T (i + 1) (i + 2) + 1) =
      (q ^ 2 * (c' / c) - 1) / (q ^ 2 - 1) := by
    rw [qInt, if_neg h1, zpow_add_one₀ h0, hd, mul_comm]
  rw [map_smul, LinearMap.smul_apply, seminormalRep_T, seminormalOperator,
    Finsupp.linearCombination_single, one_smul, smul_add, smul_smul, smul_smul, hQ, hQ', hd]
  have e1 : c' / c - 1 = (c' - c) / c := by field_simp
  have e2 : q ^ 2 * (c' / c) - 1 = (q ^ 2 * c' - c) / c := by field_simp
  rw [e1, e2]
  congr 2
  · by_cases h : c' - c = 0
    · simp [h]
    · field_simp
  · by_cases h : c' - c = 0
    · simp [h]
    · field_simp

/-- Every endomorphism of the space of a diagram is the action of an element of the Hecke algebra
that acts by zero on the spaces of the other diagrams. -/
theorem exists_action (ht : IsGeneric t) (hμ : μ.card = m)
    (f : Module.End k (StandardYoungTableau μ →₀ k)) :
    ∃ x : HeckeAlgebraB k (t - 1) t m, seminormalRep ht hμ x = f ∧
      ∀ (ν : YoungDiagram) (hν : ν.card = m), μ ≠ ν → seminormalRep ht hν x = 0 := by
  classical
  obtain ⟨x, hx, -⟩ := existsUnique_seminormalRep_eq ht fun ν (_ : ν.card = m) =>
    if h : μ = ν then h ▸ f else 0
  exact ⟨x, by simpa using hx μ hμ, fun ν hν h => by simpa [h] using hx ν hν⟩

/-- **The representations are irreducible**: a subspace that is stable under the Hecke algebra is
zero or the whole space. -/
theorem irreducible (ht : IsGeneric t) (hμ : μ.card = m)
    (W : Submodule k (StandardYoungTableau μ →₀ k))
    (hW : ∀ x, ∀ w ∈ W, seminormalRep ht hμ x w ∈ W) : W = ⊥ ∨ W = ⊤ := by
  refine or_iff_not_imp_left.2 fun h => ?_
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff W).1 h
  obtain ⟨S, hS⟩ := Finsupp.ne_iff.1 hw0
  rw [Submodule.eq_top_iff']
  intro v
  obtain ⟨x, hx, -⟩ := exists_action ht hμ
    (LinearMap.toSpanSingleton k _ ((w S)⁻¹ • v) ∘ₗ Finsupp.lapply S)
  have h1 := hW x w hw
  rwa [hx, LinearMap.comp_apply, Finsupp.lapply_apply, LinearMap.toSpanSingleton_apply, smul_smul,
    mul_inv_cancel₀ hS, one_smul] at h1

/-- Between the spaces of two different diagrams there is no linear map but zero that commutes with
the Hecke algebra. -/
theorem disjoint (ht : IsGeneric t) (hμ : μ.card = m) {ν : YoungDiagram} (hν : ν.card = m)
    (h : μ ≠ ν) (f : (StandardYoungTableau μ →₀ k) →ₗ[k] StandardYoungTableau ν →₀ k)
    (hf : ∀ x v, f (seminormalRep ht hμ x v) = seminormalRep ht hν x (f v)) : f = 0 := by
  obtain ⟨x, hx, hx'⟩ := exists_action ht hμ 1
  refine LinearMap.ext fun v => ?_
  have h1 := hf x v
  rwa [hx, hx' ν hν h, Module.End.one_apply, LinearMap.zero_apply] at h1

/-- The Jucys–Murphy elements act on the basis vector of a tableau by the quantum integers of the
contents. -/
theorem jm_single (ht : IsGeneric t) (hμ : μ.card = m) (j : ℕ) (hj : j < m)
    (T : StandardYoungTableau μ) :
    seminormalRep ht hμ (jm t m j) (Finsupp.single T 1) =
      qInt t (entryContent T (j + 1)) • Finsupp.single T 1 := by
  have h := rep_jm_single_young ht μ j hj (Tableau.fillingEquiv hμ T)
  have hL : ∀ (e : (StandardYoungTableau μ →₀ k) ≃ₗ[k] (Std μ.cells m →₀ k)) f v,
      e.symm.conjAlgEquiv k f v = e.symm (f (e v)) := fun e f v => rfl
  rw [seminormalRep_eq_conj, hL, Finsupp.domLCongr_single]
  refine (congrArg _ h).trans ?_
  rw [map_smul, entryContent_eq hμ T ⟨j, hj⟩]
  congr 1
  simp

end Published5.SeminormalRepSanity
