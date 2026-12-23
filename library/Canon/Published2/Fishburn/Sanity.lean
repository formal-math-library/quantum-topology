import Canon.Algebra.BigOperators.QPochhammer
import Canon.Published2.Fishburn
import Canon.Topology.Knot.FiniteType.ChordDiagram.Bialgebra
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for regular chord diagrams and Fishburn matrices

* Regular means: no two chords with neighbouring left ends, and no two with neighbouring right ends,
  are nested. Chords next to one another are regular, and some regular diagrams have nested chords.
  A product of diagrams is regular exactly when its factors are.
* The numbers `ξ_0, …, ξ_4` are `1, 1, 2, 5, 15`, and Zagier's identity for their generating series
  holds up to this order.
* The Fishburn matrices of size 2 are the matrices `(a, b; 0, c)` with `a, c > 0`; the only one of
  size and weight `k` is the identity matrix. There are `ξ_3` matrices of weight 3.
-/

namespace Published2.FishburnSanity

open Fishburn Polynomial

/-! ### Regular diagrams -/

/-- Regular diagrams by neighbouring ends: chords with neighbouring left ends are not nested, and
chords with neighbouring right ends are not nested. -/
theorem isRegular_iff (D : LinearChordDiagram) : Fishburn.IsRegular D ↔
    (∀ i, i + 1 < D.pair (i + 1) → D.pair i ≤ D.pair (i + 1)) ∧
      ∀ i, D.pair i < i → D.pair (i + 1) < i + 1 → D.pair i ≤ D.pair (i + 1) := by
  constructor
  · refine fun h => ⟨fun i hi => ?_, fun i hi hi' => ?_⟩
    · by_contra hlt
      have := h i (i + 1) (by omega) hi (by omega)
      omega
    · by_contra hlt
      have := h (D.pair (i + 1)) (D.pair i) (by omega) (by rwa [D.pair_pair])
        (by rw [D.pair_pair, D.pair_pair]; omega)
      rw [D.pair_pair, D.pair_pair] at this
      omega
  · rintro ⟨hl, hr⟩ i j hij hj hji
    constructor
    · by_contra hlt
      obtain rfl : j = i + 1 := by omega
      have := hl i hj
      omega
    · by_contra hlt
      have h₁ : D.pair i = D.pair j + 1 := by omega
      have h₂ : D.pair (D.pair j + 1) = i := by rw [← h₁, D.pair_pair]
      have := hr (D.pair j) (by rwa [D.pair_pair]) (by omega)
      rw [D.pair_pair, h₂] at this
      omega

/-- Two chords one inside the other are not regular. -/
theorem not_isRegular_of_nested {D : LinearChordDiagram} (h₀ : D.pair 0 = 3) (h₁ : D.pair 1 = 2) :
    ¬ Fishburn.IsRegular D := fun h => by
  have := h 0 1 one_pos (by omega) (by omega)
  omega

/-- Neighbouring left ends are enough. -/
theorem not_isRegular_of_left {D : LinearChordDiagram} (h₀ : D.pair 0 = 4) (h₁ : D.pair 1 = 2) :
    ¬ Fishburn.IsRegular D := fun h => by
  have := h 0 1 one_pos (by omega) (by omega)
  omega

/-- Neighbouring right ends are enough. -/
theorem not_isRegular_of_right {D : LinearChordDiagram} (h₀ : D.pair 0 = 5) (h₁ : D.pair 2 = 4) :
    ¬ Fishburn.IsRegular D := fun h => by
  have := h 0 2 two_pos (by omega) (by omega)
  omega

/-- Chords next to one another are regular. -/
theorem isRegular_isolatedChords (n : ℕ) :
    Fishburn.IsRegular (LinearChordDiagram.isolatedChords n) := by
  intro i j hij hj hji
  simp only [LinearChordDiagram.isolatedChords] at hj hji
  split_ifs at hj hji <;> omega

/-- Nested chords may occur in a regular diagram: the chord `{3, 4}` lies inside `{1, 6}`. -/
theorem isRegular_of_pair {D : LinearChordDiagram} (hD : D.degree = 4) (h₀ : D.pair 0 = 2)
    (h₁ : D.pair 1 = 6) (h₃ : D.pair 3 = 4) (h₅ : D.pair 5 = 7) : Fishburn.IsRegular D := by
  have h₂ := h₀ ▸ D.pair_pair 0
  have h₆ := h₁ ▸ D.pair_pair 1
  have h₄ := h₃ ▸ D.pair_pair 3
  have h₇ := h₅ ▸ D.pair_pair 5
  intro i j hij hj hji
  have hi : i < 8 := by
    by_contra hi
    have := (D.pair_eq_self i).2 (by omega)
    omega
  have hj' : j < 8 := by
    by_contra hj'
    have := (D.pair_eq_self j).2 (by omega)
    omega
  interval_cases i <;> interval_cases j <;> omega

/-- A product is regular exactly when its factors are. -/
theorem isRegular_mul_iff (D E : LinearChordDiagram) :
    Fishburn.IsRegular (D * E) ↔ Fishburn.IsRegular D ∧ Fishburn.IsRegular E := by
  have hp (i : ℕ) : (D * E).pair i =
      if i < 2 * D.degree then D.pair i else E.pair (i - 2 * D.degree) + 2 * D.degree := rfl
  have hlt (i : ℕ) (hi : i < D.pair i) : D.pair i < 2 * D.degree := by
    by_contra h
    have h' := (D.pair_eq_self (D.pair i)).2 (by omega)
    rw [D.pair_pair] at h'
    omega
  refine ⟨fun h => ⟨fun i j hij hj hji => ?_, fun i j hij hj hji => ?_⟩, fun h i j hij hj hji => ?_⟩
  · have h₁ := hlt i (by omega)
    have := h i j hij (by rw [hp, if_pos (by omega)]; exact hj)
      (by rw [hp, hp, if_pos (by omega), if_pos (by omega)]; exact hji)
    rwa [hp, hp, if_pos (by omega), if_pos (by omega)] at this
  · have h₁ (k : ℕ) : (D * E).pair (k + 2 * D.degree) = E.pair k + 2 * D.degree := by
      rw [hp, if_neg (by omega), Nat.add_sub_cancel]
    have := h (i + 2 * D.degree) (j + 2 * D.degree) (by omega) (by rw [h₁]; omega)
      (by rw [h₁, h₁]; omega)
    rw [h₁, h₁] at this
    omega
  · simp only [hp] at hj hji ⊢
    by_cases hi : i < 2 * D.degree
    · simp only [hi, if_pos] at hji ⊢
      have h₁ := hlt i
      by_cases hj' : j < 2 * D.degree
      · simp only [hj', if_pos] at hj hji ⊢
        exact h.1 i j hij hj hji
      · simp only [hj', if_neg, not_false_eq_true] at hj hji ⊢
        omega
    · have hj' : ¬ j < 2 * D.degree := by omega
      simp only [hi, hj', if_neg, not_false_eq_true] at hj hji ⊢
      have := h.2 (i - 2 * D.degree) (j - 2 * D.degree) (by omega) (by omega) (by omega)
      omega

/-! ### Their number -/

/-- The condition of a regular diagram for an involution of `2n` points. -/
def Reg {n : ℕ} (f : Fin n → Fin n) : Prop :=
  (∀ i, f i ≠ i ∧ f (f i) = i) ∧
    ∀ i j, i < j → j < f j → f j < f i → (i : ℕ) + 1 < j ∧ (f j : ℕ) + 1 < f i

instance {n : ℕ} (f : Fin n → Fin n) : Decidable (Reg f) := by unfold Reg; infer_instance

/-- The partner of an end point of a chord is one of the `2n` end points. -/
theorem pair_lt (D : LinearChordDiagram) {i : ℕ} (hi : i < 2 * D.degree) :
    D.pair i < 2 * D.degree := by
  by_contra h
  have h1 := (D.pair_eq_self (D.pair i)).2 (by omega)
  rw [D.pair_pair] at h1
  exact absurd ((D.pair_eq_self i).1 h1.symm) (by omega)

/-- Regular linear chord diagrams with `d` chords are regular involutions of `2d` points. -/
theorem regularNumber_eq (d : ℕ) :
    regularNumber d = Nat.card {f : Fin (2 * d) → Fin (2 * d) // Reg f} := by
  let F (D : {D : LinearChordDiagram // D.degree = d ∧ Fishburn.IsRegular D}) (i : Fin (2 * d)) :
      Fin (2 * d) := ⟨D.1.pair i, by
    have := pair_lt D.1 (i := i) (by have := D.2.1; have := i.2; omega)
    have := D.2.1
    omega⟩
  refine Nat.card_congr (Equiv.ofBijective (fun D => ⟨F D, ?_, ?_⟩) ⟨?_, ?_⟩)
  · intro i
    refine ⟨fun h => ?_, Fin.ext (D.1.pair_pair i)⟩
    have h1 := (D.1.pair_eq_self i).1 (congrArg Fin.val h)
    have := D.2.1
    omega
  · exact fun i j h₁ h₂ h₃ => D.2.2 i j h₁ h₂ h₃
  · rintro ⟨D, hD, hr⟩ ⟨E, hE, hs⟩ h
    have h' : ∀ i < 2 * d, D.pair i = E.pair i := fun i hi =>
      congrArg Fin.val (congrFun (congrArg Subtype.val h) ⟨i, hi⟩)
    refine Subtype.ext (LinearChordDiagram.ext (hD.trans hE.symm) (funext fun i => ?_))
    by_cases hi : i < 2 * d
    · exact h' i hi
    · rw [(D.pair_eq_self i).2 (by omega), (E.pair_eq_self i).2 (by omega)]
  · rintro ⟨f, hf, hr⟩
    have hp (i : ℕ) (h : i < 2 * d) : (f ⟨i, h⟩ : ℕ) < 2 * d := (f ⟨i, h⟩).2
    refine ⟨⟨⟨d, fun i => if h : i < 2 * d then f ⟨i, h⟩ else i, fun i => ?_, fun i => ?_⟩, rfl, ?_⟩, ?_⟩
    · by_cases h : i < 2 * d
      · simp [h, (hf ⟨i, h⟩).2]
      · simp [h]
    · by_cases h : i < 2 * d
      · simp only [h, dif_pos]
        exact ⟨fun h' => ((hf ⟨i, h⟩).1 (Fin.ext h')).elim, fun h' => by omega⟩
      · simp only [h, dif_neg, not_false_eq_true, true_iff]
        exact not_lt.1 h
    · intro i j h₁ h₂ h₃
      dsimp only at h₂ h₃ ⊢
      by_cases hj : j < 2 * d
      · have hi : i < 2 * d := by omega
        simp only [hi, hj, dif_pos] at h₂ h₃ ⊢
        exact hr ⟨i, hi⟩ ⟨j, hj⟩ h₁ h₂ h₃
      · simp [hj] at h₂
    · refine Subtype.ext (funext fun i => Fin.ext ?_)
      exact dif_pos i.2

/-- The ways to continue the list `l` of the partners of the first points, the last one first, by
the partners of `m` more points, out of `n` points. -/
def search (n : ℕ) : ℕ → List ℕ → List (List ℕ)
  | 0, l => [l]
  | m + 1, l => (List.range n).flatMap fun k =>
      if (if k < l.length then l[l.length - 1 - k]! = l.length
        else l.length ≠ k ∧ k ∉ l ∧ l.length ∉ l) then search n m (k :: l) else []

/-- The search finds every involution of the `n` points without fixed points. -/
theorem mem_search {n : ℕ} {f : ℕ → ℕ} (hlt : ∀ j < n, f j < n) (hf : ∀ j < n, f j ≠ j)
    (hff : ∀ j < n, f (f j) = j) {m : ℕ} (hm : m ≤ n) :
    ((List.range n).map f).reverse ∈ search n m ((List.range (n - m)).map f).reverse := by
  induction m with
  | zero => simp [search]
  | succ m ih =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    have h1 : m + 1 + j - (m + 1) = j := by omega
    have h2 : m + 1 + j - m = j + 1 := by omega
    have h := ih (by omega)
    rw [h2, List.range_succ, List.map_append, List.reverse_append] at h
    rw [h1, search, List.mem_flatMap]
    refine ⟨f j, List.mem_range.2 (hlt j (by omega)), ?_⟩
    rw [if_pos]
    · exact h
    · simp only [List.length_reverse, List.length_map, List.length_range]
      split_ifs with h3
      · have h4 : ((List.range j).map f).reverse[j - 1 - f j]! = f (f j) := by
          have : j - 1 - f j < j := by omega
          have h5 : j - 1 - (j - 1 - f j) = f j := by omega
          simp [this, h5]
        rw [h4, hff j (by omega)]
      · simp only [List.mem_reverse, List.mem_map, List.mem_range, not_exists, not_and]
        refine ⟨(hf j (by omega)).symm, fun i hi e => ?_, fun i hi e => ?_⟩
        · have := congrArg f e
          rw [hff i (by omega), hff j (by omega)] at this
          omega
        · have := congrArg f e
          rw [hff i (by omega)] at this
          omega

/-- The map with the list `l` of values, the last one first. -/
def ofList (n : ℕ) (l : List ℕ) (i : Fin n) : Fin n :=
  if h : l[n - 1 - i]! < n then ⟨l[n - 1 - i]!, h⟩ else i

/-- The number `ξ_d` by a search. -/
theorem regularNumber_eq_card (d : ℕ) : regularNumber d =
    (((search (2 * d) (2 * d) []).map (ofList (2 * d))).filter fun f => Reg f).toFinset.card := by
  rw [regularNumber_eq]
  refine Nat.subtype_card _ fun f => ?_
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
  intro h
  let f' (i : ℕ) : ℕ := if hi : i < 2 * d then f ⟨i, hi⟩ else i
  have hf' (i : ℕ) (hi : i < 2 * d) : f' i = f ⟨i, hi⟩ := dif_pos hi
  have := mem_search (f := f') (m := 2 * d) (fun j hj => hf' j hj ▸ (f ⟨j, hj⟩).2)
    (fun j hj e => (h.1 ⟨j, hj⟩).1 (Fin.ext ((hf' j hj).symm.trans e)))
    (fun j hj => by rw [hf' j hj, hf' _ (f ⟨j, hj⟩).2, (h.1 ⟨j, hj⟩).2]) le_rfl
  rw [Nat.sub_self] at this
  refine List.mem_map.2 ⟨_, this, funext fun i => ?_⟩
  have h1 : ((List.range (2 * d)).map f').reverse[2 * d - 1 - i]! = f i := by
    have h2 : 2 * d - 1 - i < 2 * d := by omega
    have h3 : 2 * d - 1 - (2 * d - 1 - i) = (i : ℕ) := by omega
    simp [h2, h3, hf']
  rw [ofList, dif_pos (h1 ▸ (f i).2)]
  exact Fin.ext h1

/-- There is one diagram without chords. -/
theorem regularNumber_zero : regularNumber 0 = 1 := by
  rw [regularNumber_eq_card]
  decide +kernel

/-- There is one diagram with one chord. -/
theorem regularNumber_one : regularNumber 1 = 1 := by
  rw [regularNumber_eq_card]
  decide +kernel

/-- Of the three diagrams with two chords the nested one is excluded. -/
theorem regularNumber_two : regularNumber 2 = 2 := by
  rw [regularNumber_eq_card]
  decide +kernel

theorem regularNumber_three : regularNumber 3 = 5 := by
  rw [regularNumber_eq_card]
  decide +kernel

theorem regularNumber_four : regularNumber 4 = 15 := by
  rw [regularNumber_eq_card]
  decide +kernel

/-- **Zagier's identity** `∑ (1 - q) ⋯ (1 - qⁿ) = ∑ ξ_d (1 - q)ᵈ` for the terms with `d ≤ 4`; here
`X = 1 - q`. -/
theorem zagier : ∃ R : ℤ[X], ∑ n ∈ Finset.range 5, qPochhammerSelf (1 - X : ℤ[X]) n =
    ∑ d ∈ Finset.range 5, (regularNumber d : ℤ[X]) * X ^ d + X ^ 5 * R := by
  refine ⟨X ^ 5 - 9 * X ^ 4 + 35 * X ^ 3 - 76 * X ^ 2 + 97 * X - 67, ?_⟩
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, regularNumber_zero, regularNumber_one,
    regularNumber_two, regularNumber_three, regularNumber_four, qPochhammerSelf,
    Finset.prod_Icc_succ_top (Nat.le_add_left 1 _), Finset.Icc_eq_empty_of_lt zero_lt_one,
    Finset.prod_empty]
  norm_num
  ring

/-! ### Fishburn matrices -/

/-- The matrices of size two. -/
theorem mem_matrices_two_iff {n : ℕ} (M : Matrix (Fin 2) (Fin 2) ℕ) :
    M ∈ matrices 2 n ↔ M 1 0 = 0 ∧ M 0 0 + M 0 1 + M 1 1 = n ∧ M 0 0 ≠ 0 ∧ M 1 1 ≠ 0 := by
  have h : M.BlockTriangular id ↔ M 1 0 = 0 :=
    ⟨fun h => h (show (0 : Fin 2) < 1 by decide), fun h i j hij => by
      fin_cases i <;> fin_cases j <;> simp_all⟩
  rw [matrices, Set.mem_ofPred_eq, h]
  simp only [Fin.sum_univ_two, Fin.forall_fin_two, Fin.exists_fin_two]
  omega

/-- The only matrix of size and weight `k` is the identity matrix. -/
theorem matrices_self (k : ℕ) : matrices k k = {1} := by
  ext M
  constructor
  · rintro ⟨ht, hs, hr, hc⟩
    have h1 (i : Fin k) : 1 ≤ ∑ j, M i j := by
      obtain ⟨j, hj⟩ := hr i
      exact (Nat.one_le_iff_ne_zero.2 hj).trans (Finset.single_le_sum (by simp) (Finset.mem_univ j))
    have h2 (i : Fin k) : ∑ j, M i j = 1 := by
      refine ((Finset.sum_eq_sum_iff_of_le fun i _ => h1 i).1 ?_ i (Finset.mem_univ i)).symm
      simp [hs]
    have h3 {i j j' : Fin k} (hj : j ≠ j') : M i j + M i j' ≤ 1 := by
      rw [← h2 i, ← Finset.sum_pair hj]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have h4 (j : Fin k) : M j j ≠ 0 := by
      induction j using WellFoundedLT.induction with
      | ind j ih =>
        obtain ⟨i, hi⟩ := hc j
        rcases lt_trichotomy i j with h | rfl | h
        · have := h3 (i := i) h.ne
          have := ih i h
          omega
        · exact hi
        · exact (hi (ht h)).elim
    refine Set.mem_singleton_iff.2 (Matrix.ext fun i j => ?_)
    rw [Matrix.one_apply]
    split_ifs with h
    · subst h
      have := h2 i ▸ Finset.single_le_sum (f := M i) (by simp) (Finset.mem_univ i)
      have := h4 i
      omega
    · have := h3 (i := i) h
      have := h4 i
      omega
  · rintro rfl
    refine ⟨Matrix.blockTriangular_one, by simp [Matrix.one_apply], fun i => ⟨i, by simp⟩,
      fun i => ⟨i, by simp⟩⟩

/-- There is one matrix of size one and every positive weight. -/
theorem matrices_one {n : ℕ} (hn : n ≠ 0) : matrices 1 n = {!![n]} := by
  ext M
  constructor
  · rintro ⟨-, h, -⟩
    refine Matrix.ext fun i j => ?_
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    simpa using h
  · rintro rfl
    exact ⟨fun i j hij => absurd hij (by simp [Subsingleton.elim i j]), by simp,
      fun i => ⟨i, by simpa using hn⟩, fun i => ⟨i, by simpa using hn⟩⟩

/-- There are finitely many matrices of each size and weight. -/
theorem finite_matrices (k n : ℕ) : (matrices k n).Finite := by
  refine (Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Iic n).subset fun M hM i j => ?_
  have h1 := Finset.single_le_sum (f := fun i => ∑ j, M i j) (by simp) (Finset.mem_univ i)
  have h2 := Finset.single_le_sum (f := M i) (by simp) (Finset.mem_univ j)
  exact h2.trans (h1.trans hM.2.1.le)

/-- The size is at most the weight. -/
theorem matrices_eq_empty {k n : ℕ} (h : n < k) : matrices k n = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun M hM => ?_
  have h1 (i : Fin k) : 1 ≤ ∑ j, M i j := by
    obtain ⟨j, hj⟩ := hM.2.2.1 i
    exact (Nat.one_le_iff_ne_zero.2 hj).trans (Finset.single_le_sum (by simp) (Finset.mem_univ j))
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
  rw [hM.2.1] at h2
  simp at h2
  omega

/-- There are as many Fishburn matrices of weight 3 as regular diagrams with three chords. -/
theorem sum_ncard_matrices : ∑ k ∈ Finset.range 4, (matrices k 3).ncard = regularNumber 3 := by
  have h₀ : matrices 0 3 = ∅ := Set.eq_empty_of_forall_notMem fun M hM => by
    simpa using hM.2.1
  have h₂ : matrices 2 3 = ({!![1, 0; 0, 2], !![2, 0; 0, 1], !![1, 1; 0, 1]} :
      Finset (Matrix (Fin 2) (Fin 2) ℕ)) := by
    ext M
    rw [mem_matrices_two_iff]
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
      ← Matrix.ext_iff, Fin.forall_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    omega
  rw [regularNumber_three, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, h₀, matrices_one three_ne_zero, h₂, matrices_self, Set.ncard_empty,
    Set.ncard_singleton, Set.ncard_singleton, Set.ncard_coe_finset]
  decide

end Published2.FishburnSanity
