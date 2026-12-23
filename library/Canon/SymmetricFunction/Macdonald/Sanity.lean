/-
Tests of Macdonald's symmetric functions and their principal specialisation.
-/
import Canon.Lemmas.SymmetricFunction.MacdonaldPairing
import Canon.Lemmas.SymmetricFunction.PrincipalSpecialization
import Canon.Lemmas.SymmetricFunction.SchurSmall
import Canon.Lemmas.SymmetricFunction.SmallDiagrams
import Canon.Lemmas.SymmetricFunction.TwoBoxes
import Canon.SymmetricFunction.Macdonald
import Mathlib.Tactic.LinearCombination

/-!
# Tests of the Macdonald functions

* the dominance order is reflexive and antisymmetric, a row of two boxes is above a column, and the
  diagrams with rows `3, 3` and `4, 1, 1` are incomparable;
* the Schur functions are orthonormal at `q = t`, and `⟨p₁, p₁⟩ = (1 - q) / (1 - t)`;
* exactly one Macdonald function for algebraically independent `q`, `t`; it is the Schur function
  at `q = t`; none of a row of two boxes at `q = 1`, and none at all at `t = 1` or `t = -1`;
* `P_∅ = 1`, `P_(1) = h₁`, `P_(1,1) = s_(1,1)` for all `q` and all `t` that are no roots of unity;
* at `q = 2`, `t = 3` the function `P_(2)` is `s_(2) + (1/5) s_(1,1)` and is not `s_(2)`, and its
  specialisation is that of Macdonald's evaluation formula;
* the principal specialisation at `a = t^N` is evaluation at `1, t, …, t^(N-1)`, it sends `p_k` to
  `(1 - a^k) / (1 - t^k)`, and its values on the Schur functions of two boxes are the hook-content
  products.
-/

noncomputable section

namespace SymmetricFunction.MacdonaldSanity

open MvPolynomial YoungDiagram SmallDiagrams

attribute [local instance] Classical.propDecidable

/-- The diagram of one box. -/
abbrev box : YoungDiagram := ofRowLens [1] (by decide)

/-- The diagram of a row of two boxes. -/
abbrev row : YoungDiagram := ofRowLens [2] (by decide)

/-- The diagram of a column of two boxes. -/
abbrev column : YoungDiagram := ofRowLens [1, 1] (by decide)

theorem row_lens :
    box.colLen 0 = 1 ∧ box.rowLen 0 = 1 ∧ row.colLen 0 = 1 ∧ row.rowLen 0 = 2 ∧
      column.colLen 0 = 2 ∧ column.rowLen 0 = 1 ∧ column.rowLen 1 = 1 := by
  refine ⟨colLen_eq fun i => ?_, rowLen_eq fun j => ?_, colLen_eq fun i => ?_,
    rowLen_eq fun j => ?_, colLen_eq fun i => ?_, rowLen_eq fun j => ?_, rowLen_eq fun j => ?_⟩
  all_goals first
    | (rcases i with _ | _ | i <;> simp [mem_ofRowLens])
    | (rcases j with _ | _ | j <;> simp [mem_ofRowLens])

theorem dominanceLE_refl (μ : YoungDiagram) : DominanceLE μ μ := ⟨rfl, fun _ => le_rfl⟩

/-- The dominance order is antisymmetric: the sums of the first rows determine a diagram. -/
theorem dominanceLE_antisymm {ν μ : YoungDiagram} (h : DominanceLE ν μ) (h' : DominanceLE μ ν) :
    ν = μ := by
  have e : ∀ k, ∑ i ∈ Finset.range k, ν.rowLen i = ∑ i ∈ Finset.range k, μ.rowLen i :=
    fun k => (h.2 k).antisymm (h'.2 k)
  have hr : ∀ i, ν.rowLen i = μ.rowLen i := fun i => by
    have := e (i + 1)
    rwa [Finset.sum_range_succ, Finset.sum_range_succ, e i, Nat.add_left_cancel_iff] at this
  ext ⟨i, j⟩
  rw [mem_cells, mem_cells, mem_iff_lt_rowLen, mem_iff_lt_rowLen, hr]

/-- The cell `(0, 0)` is in every diagram that has a cell. -/
theorem zero_mem {ν : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ ν) : ((0, 0) : ℕ × ℕ) ∈ ν :=
  ν.up_left_mem (Nat.zero_le c.1) (Nat.zero_le c.2) hc

/-- A diagram of at most one box is determined by its size. -/
theorem eq_box {ν : YoungDiagram} (h : ν.cells.card = 1) : ν = box := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 h
  have h0 : ((0, 0) : ℕ × ℕ) ∈ ν.cells := by
    simpa using zero_mem (show c ∈ ν from by simp [← mem_cells, hc])
  rw [hc, Finset.mem_singleton] at h0
  ext ⟨i, j⟩
  rw [hc, ← h0]
  rcases i with _ | i <;> rcases j with _ | j <;> simp [mem_ofRowLens]

/-- A diagram of two boxes is a row or a column. -/
theorem eq_row_or_column {ν : YoungDiagram} (h : ν.cells.card = 2) : ν = row ∨ ν = column := by
  obtain ⟨a, b, hab, hc⟩ := Finset.card_eq_two.1 h
  have mem : ∀ c : ℕ × ℕ, c ∈ ν ↔ c = a ∨ c = b := fun c => by simp [← mem_cells, hc]
  have ha : a ∈ ν := (mem a).2 (Or.inl rfl)
  have h0 := zero_mem ha
  -- one of the two boxes is the corner and the other one is next to it
  obtain ⟨d, hd0, hd⟩ : ∃ d : ℕ × ℕ, d ≠ (0, 0) ∧ ∀ c, c ∈ ν ↔ c = (0, 0) ∨ c = d := by
    rcases (mem _).1 h0 with e | e
    · exact ⟨b, fun hb => hab (e.symm.trans hb.symm), fun c => by rw [mem, ← e]⟩
    · exact ⟨a, fun h' => hab (h'.trans e), fun c => by rw [mem, ← e, or_comm]⟩
  obtain ⟨i, j⟩ := d
  have hd' : ((i, j) : ℕ × ℕ) ∈ ν := (hd _).2 (Or.inr rfl)
  by_cases hj : j = 0
  · subst hj
    have hi : i ≠ 0 := fun h' => hd0 (by rw [h'])
    have h1 : ((1, 0) : ℕ × ℕ) = (i, 0) :=
      ((hd _).1 (ν.up_left_mem (Nat.one_le_iff_ne_zero.2 hi) le_rfl hd')).resolve_left (by simp)
    right
    ext ⟨x, y⟩
    rw [mem_cells, hd, ← h1]
    rcases x with _ | _ | x <;> rcases y with _ | y <;> simp [mem_ofRowLens]
  · have h1 : ((0, 1) : ℕ × ℕ) = (i, j) :=
      ((hd _).1 (ν.up_left_mem (Nat.zero_le i) (Nat.one_le_iff_ne_zero.2 hj) hd')).resolve_left
        (by simp)
    left
    ext ⟨x, y⟩
    rw [mem_cells, hd, ← h1]
    rcases x with _ | x <;> rcases y with _ | _ | y <;> simp [mem_ofRowLens]

theorem card_values : box.cells.card = 1 ∧ row.cells.card = 2 ∧ column.cells.card = 2 := by
  decide

variable {K : Type*} [Field K] [CharZero K]

/-- The Schur function of a lowest diagram is its Macdonald function. -/
theorem of_minimal (q t : K) (ht : ∀ k : ℕ, t ^ (k + 1) ≠ 1) (μ : YoungDiagram)
    (h : ∀ ν, DominanceLE ν μ → ν = μ) : IsMacdonaldFunction q t μ (schur K μ) :=
  ⟨‹_›, ht, Finsupp.single μ 1, ⟨by simp, fun ν hν => by
    obtain rfl : ν = μ := by simpa using Finsupp.support_single_subset hν
    exact dominanceLE_refl ν, fun ν hν hne => absurd (h ν hν) hne⟩, by simp, fun c hc =>
    Finsupp.ext fun ν => by
      rcases eq_or_ne ν μ with rfl | hne
      · simp [hc.1]
      · rw [Finsupp.single_eq_of_ne hne]
        exact Finsupp.notMem_support_iff.1 fun hm => hne (h ν (hc.2.1 ν hm))⟩

/-- Example: `P_∅ = 1`. -/
theorem bot (q t : K) (ht : ∀ k : ℕ, t ^ (k + 1) ≠ 1) :
    IsMacdonaldFunction q t ⊥ (1 : MvPolynomial ℕ K) := by
  rw [← schur_bot K]
  refine of_minimal q t ht ⊥ fun ν hν => ?_
  ext c
  simp [Finset.card_eq_zero.1 (hν.1.trans Finset.card_empty)]

/-- Example: `P_(1) = h₁`. -/
theorem isMacdonaldFunction_box (q t : K) (ht : ∀ k : ℕ, t ^ (k + 1) ≠ 1) :
    IsMacdonaldFunction q t box (X 0) := by
  rw [← schur_row_eq_X K (μ := box) (n := 0) row_lens.1 row_lens.2.1]
  exact of_minimal q t ht box fun ν hν => eq_box (hν.1.trans card_values.1)

/-- Failing example: `0` is no Macdonald function. -/
theorem not_isMacdonaldFunction_zero :
    ∀ q t : ℚ, ¬ IsMacdonaldFunction q t box 0 := by
  intro q t
  rintro ⟨_, -, c, ⟨hc, hsupp, -⟩, hsum, -⟩
  have hsub : c.support ⊆ {box} := fun ν hν =>
    Finset.mem_singleton.2 (eq_box ((hsupp ν hν).1.trans card_values.1))
  rw [Finsupp.sum_of_support_subset c hsub _ (by simp), Finset.sum_singleton, hc, one_smul,
    schur_row_eq_X ℚ (n := 0) row_lens.1 row_lens.2.1] at hsum
  exact X_ne_zero 0 hsum.symm

/-- A row does not lie below a column. -/
theorem not_row_le_column : ¬ DominanceLE row column := by
  rintro ⟨-, h⟩
  have := h 1
  simp [row_lens] at this

/-- Example: `P_(1,1)` is the Schur function. -/
theorem isMacdonaldFunction_column (q t : K) (ht : ∀ k : ℕ, t ^ (k + 1) ≠ 1) :
    IsMacdonaldFunction q t column (schur K column) :=
  of_minimal q t ht column fun _ hν =>
    (eq_row_or_column (hν.1.trans card_values.2.2)).resolve_left fun h =>
      not_row_le_column (h ▸ hν)

theorem column_le_row : DominanceLE column row := by
  refine ⟨by rw [card_values.2.1, card_values.2.2], fun k => ?_⟩
  have hr : ∀ i, 1 ≤ i → row.rowLen i = 0 := fun i hi => rowLen_eq fun j => by
    rcases i with _ | i <;> simp_all [mem_ofRowLens]
  have hc : ∀ i, 2 ≤ i → column.rowLen i = 0 := fun i hi => rowLen_eq fun j => by
    rcases i with _ | _ | i <;> simp_all [mem_ofRowLens]
  match k with
  | 0 => simp
  | 1 => simp [row_lens]
  | k + 2 =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun i => row.rowLen i),
      Finset.sum_range_succ', Finset.sum_range_succ' (fun i => row.rowLen (i + 1))]
    simp [row_lens, hr 1 le_rfl, Finset.sum_eq_zero fun i (_ : i ∈ Finset.range k) =>
      hc (i + 1 + 1) (by omega), Finset.sum_eq_zero fun i (_ : i ∈ Finset.range k) =>
      hr (i + 1 + 1) (by omega)]

/-- Value: the dominance order is not total.  The first rows `3 < 4` and the first two rows
`6 > 5` compare in opposite directions. -/
theorem not_dominanceLE_six :
    ¬ DominanceLE (ofRowLens [3, 3] (by decide)) (ofRowLens [4, 1, 1] (by decide)) ∧
      ¬ DominanceLE (ofRowLens [4, 1, 1] (by decide)) (ofRowLens [3, 3] (by decide)) := by
  have h0 : (ofRowLens [3, 3] (by decide)).rowLen 0 = 3 := rowLen_eq fun j => by
    simp [mem_ofRowLens]
  have h1 : (ofRowLens [3, 3] (by decide)).rowLen 1 = 3 := rowLen_eq fun j => by
    simp [mem_ofRowLens]
  have h0' : (ofRowLens [4, 1, 1] (by decide)).rowLen 0 = 4 := rowLen_eq fun j => by
    simp [mem_ofRowLens]
  have h1' : (ofRowLens [4, 1, 1] (by decide)).rowLen 1 = 1 := rowLen_eq fun j => by
    simp [mem_ofRowLens]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h.2 2
    simp [Finset.sum_range_succ, h0, h1, h0', h1'] at this
  · have := h.2 1
    simp [h0, h0'] at this

/-- The expansions of the two diagrams of two boxes in power sums. -/
theorem coeff_values :
    (powerSumExpansion row).coeff (Finsupp.single 0 2) = 1 / 2 ∧
    (powerSumExpansion row).coeff (Finsupp.single 1 1) = 1 / 2 ∧
    (powerSumExpansion column).coeff (Finsupp.single 0 2) = 1 / 2 ∧
    (powerSumExpansion column).coeff (Finsupp.single 1 1) = -(1 / 2) := by
  have h : (Finsupp.single 1 1 : ℕ →₀ ℕ) ≠ Finsupp.single 0 2 := fun h => by
    simpa using DFunLike.congr_fun h 1
  simp [powerSumExpansion, specializePowerSum_schur_row, specializePowerSum_schur_column,
    coeff_X_pow, coeff_X, h, h.symm]

/-- The products of `s_(1,1)` with the two diagrams of two boxes. -/
theorem schurPairing_column (q t : K) (A : YoungDiagram) (hA : A = row ∨ A = column) :
    schurPairing q t A column =
      (((powerSumExpansion A).coeff (Finsupp.single 0 2) * (1 / 2) * 2 : ℚ) : K) *
          ((1 - q) / (1 - t)) ^ 2 +
        (((powerSumExpansion A).coeff (Finsupp.single 1 1) * -(1 / 2) * 2 : ℚ) : K) *
          ((1 - q ^ 2) / (1 - t ^ 2)) := by
  have h : (Finsupp.single 0 2 : ℕ →₀ ℕ) ≠ Finsupp.single 1 1 := fun h => by
    simpa using DFunLike.congr_fun h 1
  rw [schurPairing, Finset.sum_subset (s₂ := {Finsupp.single 0 2, Finsupp.single 1 1}),
    Finset.sum_pair h]
  · simp [coeff_values, cycleTypeCentralizer, Finsupp.prod_single_index]
  · intro α hα
    by_contra hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    refine MvPolynomial.mem_support_iff.1 hα ?_
    rcases hA with rfl | rfl <;>
      simp [powerSumExpansion, specializePowerSum_schur_row, specializePowerSum_schur_column,
        coeff_X_pow, coeff_X, Ne.symm hn.1, Ne.symm hn.2]
  · intro α _ hα
    simp [MvPolynomial.notMem_support_iff.1 hα]

theorem pairing_values :
    schurPairing (2 : ℚ) 3 row column = -(1 / 16) ∧
      schurPairing (2 : ℚ) 3 column column = 5 / 16 := by
  rw [schurPairing_column _ _ _ (Or.inl rfl), schurPairing_column _ _ _ (Or.inr rfl)]
  norm_num [coeff_values]

theorem row_ne_column : row ≠ column := fun h => by
  have := congrArg (fun μ => μ.colLen 0) h
  simp [row_lens] at this

/-- The number `3` is no root of unity. -/
theorem three_pow_ne_one : ∀ k : ℕ, (3 : ℚ) ^ (k + 1) ≠ 1 := fun k =>
  (one_lt_pow₀ (by norm_num) k.succ_ne_zero).ne'

/-- A combination below a row of two boxes has two terms. -/
theorem sum_row_column {M : Type*} [AddCommMonoid M] {q t : K} {c : YoungDiagram →₀ K}
    (hc : IsOrthogonalTriangular q t row c) (f : YoungDiagram → K → M) (hf : ∀ A, f A 0 = 0) :
    c.sum f = f row (c row) + f column (c column) := by
  rw [Finsupp.sum_of_support_subset c (s := {row, column}) (fun ν hν => by
    simpa using eq_row_or_column ((hc.2.1 ν hν).1.trans card_values.2.1)) f fun A _ => hf A,
    Finset.sum_pair row_ne_column]

/-- Value: at `q = 2`, `t = 3` one has `P_(2) = s_(2) + (1/5) s_(1,1)`. -/
theorem isMacdonaldFunction_row :
    IsMacdonaldFunction (2 : ℚ) 3 row (schur ℚ row + (1 / 5 : ℚ) • schur ℚ column) := by
  refine ⟨inferInstance, three_pow_ne_one, Finsupp.single row 1 + Finsupp.single column (1 / 5),
    ⟨by simp [row_ne_column], fun ν hν => ?_, fun ν hν hne => ?_⟩, ?_, fun c hc => ?_⟩
  · rcases Finset.mem_union.1 (Finsupp.support_add hν) with h | h <;>
      obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset h)
    · exact dominanceLE_refl _
    · exact column_le_row
  · obtain rfl := (eq_row_or_column (hν.1.trans card_values.2.1)).resolve_left hne
    rw [Finsupp.sum_add_index' (by simp) (by simp [add_mul])]
    simp [pairing_values]
    norm_num
  · rw [Finsupp.sum_add_index' (by simp) (by simp [add_smul])]
    simp
  · have h := hc.2.2 column column_le_row row_ne_column.symm
    rw [sum_row_column hc (fun A a => a * schurPairing (2 : ℚ) 3 A column) (by simp), hc.1,
      pairing_values.1, pairing_values.2] at h
    refine Finsupp.ext fun ν => ?_
    rcases eq_or_ne ν row with rfl | hrow
    · simp [hc.1, row_ne_column]
    rcases eq_or_ne ν column with rfl | hcol
    · simp [row_ne_column]
      linarith
    · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hrow, Finsupp.single_eq_of_ne hcol, add_zero]
      exact Finsupp.notMem_support_iff.1 fun hm =>
        ((eq_row_or_column ((hc.2.1 ν hm).1.trans card_values.2.1)).elim hrow hcol)

/-- Failing example: `s_(2)` is not `P_(2)` at `q = 2`, `t = 3`. -/
theorem not_isMacdonaldFunction_schur_row :
    ¬ IsMacdonaldFunction (2 : ℚ) 3 row (schur ℚ row) := by
  rintro ⟨_, -, c, ⟨hc, hsupp, horth⟩, hsum, -⟩
  have hsub : c.support ⊆ {row, column} := fun ν hν => by
    simpa using eq_row_or_column ((hsupp ν hν).1.trans card_values.2.1)
  have h0 : c column = 0 := by
    rw [Finsupp.sum_of_support_subset c hsub _ (by simp), Finset.sum_pair row_ne_column, hc,
      one_smul, left_eq_add, smul_eq_zero] at hsum
    refine hsum.resolve_right fun hz => ?_
    have := coeff_values.2.2.2
    rw [powerSumExpansion, hz, map_zero, MvPolynomial.coeff_zero] at this
    norm_num at this
  have := horth column column_le_row row_ne_column.symm
  rw [Finsupp.sum_of_support_subset c hsub _ (by simp), Finset.sum_pair row_ne_column, hc, h0,
    pairing_values.1] at this
  norm_num at this

/-- Value: at `q = t` the Schur functions are orthonormal. -/
theorem schurPairing_orthonormal {t : K} (ht : ∀ k : ℕ, t ^ (k + 1) ≠ 1) (A B : YoungDiagram) :
    schurPairing t t A B = if A = B then 1 else 0 :=
  schurPairing_self ht A B

/-- Value: `⟨p₁, p₁⟩ = (1 - q) / (1 - t)`, the norm of `P_(1)`. -/
theorem schurPairing_box (q t : K) : schurPairing q t box box = (1 - q) / (1 - t) := by
  have h : powerSumExpansion box = X 0 := by
    rw [powerSumExpansion, schur_row_eq_X ℚ (n := 0) row_lens.1 row_lens.2.1]
    simp [specializePowerSum, completeOfPowerSum]
  rw [schurPairing, h, support_X, Finset.sum_singleton, coeff_X]
  simp [cycleTypeCentralizer, Finsupp.prod_single_index]

/-- Value: for algebraically independent `q`, `t` every diagram has exactly one Macdonald
function. -/
theorem existsUnique_of_generic {q t : K} (hqt : AlgebraicIndependent ℚ ![q, t])
    (μ : YoungDiagram) : ∃! P, IsMacdonaldFunction q t μ P :=
  existsUnique_isMacdonaldFunction hqt μ

/-- Value: at `q = t` the Macdonald functions are the Schur functions. -/
theorem isMacdonaldFunction_diagonal {t : K} (ht : ∀ k : ℕ, t ^ (k + 1) ≠ 1) (μ : YoungDiagram) :
    IsMacdonaldFunction t t μ (schur K μ) :=
  isMacdonaldFunction_schur_self ht μ

/-- Failing example: at `q = 1` the product vanishes, so no function is the one of a row of two
boxes. -/
theorem not_isMacdonaldFunction_row_one (P : MvPolynomial ℕ ℚ) :
    ¬ IsMacdonaldFunction (1 : ℚ) 3 row P := by
  rintro ⟨_, -, c, -, -, huniq⟩
  have h0 : ∀ A, schurPairing (1 : ℚ) 3 A column = 0 := fun A => by
    rcases em (A = row ∨ A = column) with hA | hA
    · rw [schurPairing_column _ _ _ hA]
      simp
    · rw [schurPairing]
      refine Finset.sum_eq_zero fun α hα => ?_
      have hcard := weight_eq_card_of_coeff_ne_zero (MvPolynomial.mem_support_iff.1 hα)
      rw [show (coeff α (powerSumExpansion column)) = 0 from by_contra fun hne => hA
        (eq_row_or_column ((hcard.symm.trans (weight_eq_card_of_coeff_ne_zero hne)).trans
          card_values.2.2))]
      simp
  have h : ∀ x : ℚ, IsOrthogonalTriangular (1 : ℚ) 3 row
      (Finsupp.single row 1 + Finsupp.single column x) := fun x => by
    refine ⟨by simp [row_ne_column], fun ν hν => ?_, fun ν hν hne => ?_⟩
    · rcases Finset.mem_union.1 (Finsupp.support_add hν) with h' | h' <;>
        obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset h')
      · exact dominanceLE_refl _
      · exact column_le_row
    · obtain rfl := (eq_row_or_column (hν.1.trans card_values.2.1)).resolve_left hne
      simp [h0]
  have h1 := congrArg (fun d : YoungDiagram →₀ ℚ => d column)
    ((huniq _ (h 0)).trans (huniq _ (h 1)).symm)
  simp [row_ne_column] at h1

/-- Failing example: no function is a Macdonald function at `t = 1`. -/
theorem not_isMacdonaldFunction_root_of_unity (q : ℚ) (μ : YoungDiagram) (P : MvPolynomial ℕ ℚ) :
    ¬ IsMacdonaldFunction q 1 μ P := fun ⟨_, ht, _⟩ => ht 0 (one_pow 1)

/-- Failing example: no function is a Macdonald function at `t = -1`. -/
theorem not_isMacdonaldFunction_neg_one (q : ℚ) (μ : YoungDiagram) (P : MvPolynomial ℕ ℚ) :
    ¬ IsMacdonaldFunction q (-1) μ P := fun ⟨_, ht, _⟩ => ht 1 (by norm_num)

omit [CharZero K] in
/-- Value: at `a = t^N` the specialisation is evaluation at `1, t, …, t^(N-1)`. -/
theorem principalSpecialization_variables {t : K} (ht : ∀ k : ℕ, t ^ (k + 1) ≠ 1) (N m : ℕ) :
    principalSpecialization t (t ^ N) (X m) =
      JacobiTrudi.completeHom (fun i : Fin N => t ^ (i : ℕ)) (m + 1) :=
  principalSpecialization_pow_X ht N m

omit [CharZero K] in
/-- Value: a Schur function with more rows than variables vanishes. -/
theorem principalSpecialization_schur_eq_zero {t : K} (ht : ∀ k : ℕ, t ^ (k + 1) ≠ 1) (N : ℕ)
    (μ : YoungDiagram) (hN : N < μ.colLen 0) :
    principalSpecialization t (t ^ N) (schur K μ) = 0 :=
  JacobiTrudi.map_schur_completeHom_eq_zero (principalSpecialization t (t ^ N)).toRingHom
    (fun i : Fin N => t ^ (i : ℕ)) (fun m => principalSpecialization_pow_X ht N m) μ hN

omit [CharZero K] in
/-- Value: `p_k ↦ (1 - a^k) / (1 - t^k)`, also with a variable for `a`. -/
theorem principalSpecialization_powerSum_all {R : Type*} [CommRing R] [Algebra K R] {t : K}
    (ht : ∀ k : ℕ, t ^ (k + 1) ≠ 1) (a : R) (k : ℕ) :
    principalSpecialization t a (powerSum K (k + 1)) * algebraMap K R (1 - t ^ (k + 1)) =
      1 - a ^ (k + 1) :=
  principalSpecialization_powerSum ht a k

omit [CharZero K] in
/-- Values: the hook-content products of the two diagrams of two boxes. -/
theorem principalSpecialization_schur_two (t a : K) (h1 : 1 - t ≠ 0) (h2 : 1 - t ^ 2 ≠ 0) :
    principalSpecialization t a (schur K row) = (1 - a) * (1 - a * t) / ((1 - t) * (1 - t ^ 2)) ∧
      principalSpecialization t a (schur K column) =
        (1 - a) * (t - a) / ((1 - t) * (1 - t ^ 2)) := by
  rw [schur_row_eq_X K (n := 1) row_lens.2.2.1 row_lens.2.2.2.1,
    TwoBoxes.schur_column K, map_sub, map_mul]
  simp only [principalSpecialization, aeval_X, Finset.prod_range_succ, Finset.prod_range_zero,
    Algebra.algebraMap_self, RingHom.id_apply, one_mul, pow_zero, mul_one, pow_one, zero_add,
    Nat.reduceAdd]
  constructor
  · field_simp
  · field_simp
    ring

/-- Value: Macdonald's evaluation `ev(P_λ) = ∏ (t^l' - a q^a') / (1 - q^arm t^(leg+1))` at
`λ = (2)`, `q = 2`, `t = 3`. -/
theorem principalSpecialization_macdonald (a : ℚ) :
    principalSpecialization (3 : ℚ) a (schur ℚ row + (1 / 5 : ℚ) • schur ℚ column) =
      (1 - a) * (1 - 2 * a) / ((1 - 2 * 3) * (1 - 3)) := by
  obtain ⟨hr, hc⟩ := principalSpecialization_schur_two (3 : ℚ) a (by norm_num) (by norm_num)
  rw [map_add, map_smul, hr, hc, smul_eq_mul]
  ring

/-- Values: `h₁ ↦ (1 - a) / (1 - t)` and `h₂ ↦ 1 + t + t²` for two variables. -/
theorem principalSpecialization_values :
    (∀ t a : ℚ, principalSpecialization t a (X 0) = (1 - a) * (1 - t)⁻¹) ∧
      principalSpecialization (3 : ℚ) (3 ^ 2 : ℚ) (X 1) = 1 + 3 + 3 ^ 2 := by
  refine ⟨fun t a => by simp [principalSpecialization], ?_⟩
  simp [principalSpecialization, Finset.prod_range_succ]
  norm_num

/-- Value: `p₂ ↦ (1 - a²) / (1 - t²)`. -/
theorem principalSpecialization_powerSum_two (t a : K) (h1 : 1 - t ≠ 0) (h2 : 1 - t ^ 2 ≠ 0) :
    principalSpecialization t a (powerSum K 2) = (1 - a ^ 2) / (1 - t ^ 2) := by
  have h1' : powerSum K 1 = X 0 := by
    rw [powerSum]
    simp [complete]
  have h : powerSum K 2 = 2 * X 1 - X 0 * X 0 := by
    rw [powerSum, Fin.sum_univ_one, Fin.val_zero, h1']
    norm_num [complete]
    rfl
  rw [h, map_sub, map_mul, map_mul, map_ofNat]
  simp only [principalSpecialization, aeval_X, Finset.prod_range_succ, Finset.prod_range_zero,
    Algebra.algebraMap_self, RingHom.id_apply, one_mul]
  obtain ⟨-, h3⟩ := mul_ne_zero_iff.1 (show (1 - t) * (1 + t) ≠ 0 by convert h2 using 1; ring)
  rw [show (1 : K) - t ^ (1 + 1) = (1 - t) * (1 + t) by ring,
    div_eq_mul_inv, mul_inv]
  simp only [pow_zero, pow_one, mul_one, zero_add]
  linear_combination (1 - a) ^ 2 * (1 - t)⁻¹ ^ 2 * mul_inv_cancel₀ h3 +
    (1 - t)⁻¹ * (1 + t)⁻¹ * (1 - a ^ 2) * mul_inv_cancel₀ h1

/-- Value: `e₂ = h₁² - h₂` vanishes in one variable, where `a = t`. -/
theorem principalSpecialization_e_two :
    principalSpecialization (3 : ℚ) (3 : ℚ) (X 0 * X 0 - X 1) = 0 := by
  simp [principalSpecialization, Finset.prod_range_succ]
  norm_num

end SymmetricFunction.MacdonaldSanity

end
