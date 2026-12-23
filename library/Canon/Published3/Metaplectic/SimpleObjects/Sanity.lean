/-
Tests for the highest weights and the quantum dimensions of the simple objects of SO(N)₂.
-/
import Canon.Published3.Metaplectic.SimpleObjects
import Canon.Published3.RootSystem.TypeB

/-!
# Tests for the simple objects of `SO(N)₂`

* The highest weights are the dominant weights `x` of `so_N` with `x_i + x_j ≤ 2` for `i < j` and
  `x_i ≤ 2`, each of them once.
* The highest weights in the basis of the fundamental weights: `0`, `2 λ_1`, `λ_1, …, λ_(r-1)`,
  `2 λ_r`, `λ_r` and `λ_1 + λ_r`; for `so_3` the weights `0`, `4`, `2`, `1`, `3` of `sl_2`.
* The quantum dimension is multiplicative for the fusion rules.
* The spinor objects are those of odd degree for a grading by `ℤ/2`: the tensor product of two
  simple objects consists of spinor objects exactly when one of the two is a spinor object and the
  other is not.
-/

namespace Published3.SimpleObjectsSanity

open Metaplectic TypeB

variable {N : ℕ} {hN : Odd N}

/-- A sum over all objects `Y_i`. -/
theorem sum_map_allY {A : Type*} [AddCommMonoid A] (f : Label N hN → A) :
    ((allY N).map f).sum = ∑ m ∈ Finset.Icc 1 ((N - 1) / 2), ((yOf N m).map f).sum :=
  map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom f)) _ _

/-- The quantum dimension of a single object `Y_m`. -/
theorem sum_map_yOf {m : ℕ} (h : IsIndex N m) :
    ((yOf N (hN := hN) m).map metaplecticDimension).sum = 2 := by
  rw [yOf, dif_pos h, Multiset.map_singleton, Multiset.sum_singleton]
  rfl

/-- The quantum dimension is multiplicative. -/
theorem metaplecticDimension_mul (a b : Label N hN) :
    metaplecticDimension a * metaplecticDimension b =
      ((fusion N a b).map metaplecticDimension).sum := by
  obtain ⟨k, hk⟩ := id hN
  have hY : ((allY N (hN := hN)).map metaplecticDimension).sum = N - 1 := by
    rw [sum_map_allY, Finset.sum_congr rfl fun m hm => sum_map_yOf (Finset.mem_Icc.1 hm),
      Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show (N - 1) / 2 + 1 - 1 = k by omega, hk]
    push_cast
    ring
  have hX : √(N : ℝ) * √N = N := Real.mul_self_sqrt (Nat.cast_nonneg N)
  have h1 : metaplecticDimension (.one : Label N hN) = 1 := rfl
  have h2 : metaplecticDimension (.Z : Label N hN) = 1 := rfl
  have h3 (i hi) : metaplecticDimension (.Y i hi : Label N hN) = 2 := rfl
  have h4 (a) : metaplecticDimension (.X a : Label N hN) = √N := rfl
  rcases a with _ | _ | ⟨i, hi⟩ | a <;> rcases b with _ | _ | ⟨j, hj⟩ | b <;>
    simp only [fusion, h1, h2, h3, h4, Multiset.map_singleton, Multiset.sum_singleton, one_mul,
      mul_one, hX]
  · have := hi.1
    have := hi.2
    have := hj.1
    have := hj.2
    split_ifs with h
    · rw [Multiset.map_add, Multiset.sum_add, sum_map_yOf (by constructor <;> omega)]
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
        Multiset.map_singleton, Multiset.sum_singleton, h1, h2]
      norm_num
    · rw [Multiset.map_add, Multiset.sum_add, sum_map_yOf (by constructor <;> omega),
        sum_map_yOf (by constructor <;> (unfold Nat.dist; omega))]
      norm_num
  · simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.map_singleton, Multiset.sum_singleton, h4, two_mul]
  · simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.map_singleton, Multiset.sum_singleton, h4, mul_two]
  · split_ifs <;> rw [Multiset.map_cons, Multiset.sum_cons, hY] <;> simp only [h1, h2] <;> ring

/-- The tensor product of two simple objects consists of spinor objects exactly when one of the two
is a spinor object and the other is not. -/
theorem isSpinorObject_iff_of_mem_fusion {a b c : Label N hN} (h : c ∈ fusion N a b) :
    IsSpinorObject c ↔ Xor (IsSpinorObject a) (IsSpinorObject b) := by
  have h1 : ¬ IsSpinorObject (.one : Label N hN) := fun ⟨_, h⟩ => nomatch h
  have h2 : ¬ IsSpinorObject (.Z : Label N hN) := fun ⟨_, h⟩ => nomatch h
  have h3 (i hi) : ¬ IsSpinorObject (.Y i hi : Label N hN) := fun ⟨_, h⟩ => nomatch h
  have h4 (a) : IsSpinorObject (.X a : Label N hN) := ⟨a, rfl⟩
  have h5 {m : ℕ} {c : Label N hN} (hc : c ∈ yOf N m) : ¬ IsSpinorObject c := by
    rw [yOf] at hc
    split_ifs at hc
    · rw [Multiset.mem_singleton.1 hc]
      exact h3 _ _
    · exact absurd hc (Multiset.notMem_zero c)
  have h6 {c : Label N hN} (hc : c ∈ allY N) : ¬ IsSpinorObject c := by
    obtain ⟨m, -, hm⟩ := Multiset.mem_sum.1 hc
    exact h5 hm
  rcases a with _ | _ | ⟨i, hi⟩ | a <;> rcases b with _ | _ | ⟨j, hj⟩ | b <;>
    simp only [fusion] at h <;>
    first
    | (rw [Multiset.mem_singleton.1 h]; simp only [h1, h2, h3, h4, xor_def]; tauto)
    | skip
  · refine iff_of_false ?_ (by simp only [h3, xor_def]; tauto)
    split_ifs at h
    · rcases Multiset.mem_add.1 h with h | h
      · rcases Multiset.mem_cons.1 h with rfl | h
        · exact h1
        · exact Multiset.mem_singleton.1 h ▸ h2
      · exact h5 h
    · exact (Multiset.mem_add.1 h).elim h5 h5
  · refine iff_of_true ?_ (by simp only [h3, h4, xor_def]; tauto)
    rcases Multiset.mem_cons.1 h with rfl | h
    · exact h4 0
    · exact Multiset.mem_singleton.1 h ▸ h4 1
  · refine iff_of_true ?_ (by simp only [h3, h4, xor_def]; tauto)
    rcases Multiset.mem_cons.1 h with rfl | h
    · exact h4 0
    · exact Multiset.mem_singleton.1 h ▸ h4 1
  · refine iff_of_false ?_ (by simp only [h4, xor_def]; tauto)
    split_ifs at h <;> rcases Multiset.mem_cons.1 h with rfl | h
    · exact h1
    · exact h6 h
    · exact h2
    · exact h6 h

/-- The highest weights are the dominant weights of `so_N` in the alcove. -/
theorem exists_metaplecticWeight_eq_iff (hN3 : 3 ≤ N) (x : Fin ((N - 1) / 2) → ℚ) :
    (∃ a : Label N hN, metaplecticWeight a = x) ↔
      Antitone x ∧ (∀ i, 0 ≤ x i ∧ x i ≤ 2) ∧ (∀ i j, i < j → x i + x j ≤ 2) ∧
        ((∀ i, ∃ k : ℤ, x i = k) ∨ ∀ i, ∃ k : ℤ, x i = k + 1 / 2) := by
  constructor
  · rintro ⟨_ | _ | ⟨m, hm⟩ | a, rfl⟩
    · exact ⟨fun i j h => le_rfl, fun i => ⟨le_rfl, zero_le_two⟩, fun i j h => by
        simp [metaplecticWeight], Or.inl fun i => ⟨0, by simp [metaplecticWeight]⟩⟩
    · refine ⟨fun i j h => ?_, fun i => ?_, fun i j h => ?_, Or.inl fun i => ?_⟩
      · have := Fin.le_def.1 h
        simp only [metaplecticWeight]
        split_ifs <;> first | (exfalso; omega) | norm_num
      · simp only [metaplecticWeight]
        split_ifs <;> norm_num
      · have := Fin.lt_def.1 h
        simp only [metaplecticWeight]
        split_ifs <;> first | (exfalso; omega) | norm_num
      · exact ⟨if (i : ℕ) = 0 then 2 else 0, by simp [metaplecticWeight]⟩
    · refine ⟨fun i j h => ?_, fun i => ?_, fun i j h => ?_, Or.inl fun i => ?_⟩
      · have := Fin.le_def.1 h
        simp only [metaplecticWeight]
        split_ifs <;> first | (exfalso; omega) | norm_num
      · simp only [metaplecticWeight]
        split_ifs <;> norm_num
      · simp only [metaplecticWeight]
        split_ifs <;> norm_num
      · exact ⟨if (i : ℕ) < m then 1 else 0, by simp [metaplecticWeight]⟩
    · have ha : (a : ℕ) = 0 ∨ (a : ℕ) = 1 := by omega
      refine ⟨fun i j h => ?_, fun i => ?_, fun i j h => ?_, Or.inr fun i => ?_⟩
      · have := Fin.le_def.1 h
        simp only [metaplecticWeight]
        rcases ha with ha | ha <;> rw [ha] <;> split_ifs <;> first | (exfalso; omega) | norm_num
      · simp only [metaplecticWeight]
        rcases ha with ha | ha <;> rw [ha] <;> split_ifs <;> norm_num
      · have := Fin.lt_def.1 h
        simp only [metaplecticWeight]
        rcases ha with ha | ha <;> rw [ha] <;> split_ifs <;> first | (exfalso; omega) | norm_num
      · exact ⟨if (i : ℕ) = 0 then (a : ℕ) else 0, by simp [metaplecticWeight, add_comm]⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have hr : 0 < (N - 1) / 2 := by omega
    have hpos (i : Fin ((N - 1) / 2)) (hi : (i : ℕ) ≠ 0) : ⟨0, hr⟩ < i :=
      Fin.lt_def.2 (Nat.pos_of_ne_zero hi)
    have hz (i : Fin ((N - 1) / 2)) (hi : (i : ℕ) = 0) : i = ⟨0, hr⟩ := Fin.ext hi
    rcases h4 with h4 | h4 <;> choose k hk using h4
    · have h1' (i j) (h : i ≤ j) : k j ≤ k i := by
        have := h1 h
        rw [hk, hk] at this
        exact_mod_cast this
      have h2' (i) : 0 ≤ k i ∧ k i ≤ 2 := by
        have := h2 i
        rw [hk] at this
        exact_mod_cast this
      have h3' (i j) (h : i < j) : k i + k j ≤ 2 := by
        have := h3 i j h
        rw [hk, hk] at this
        exact_mod_cast this
      by_cases h02 : k ⟨0, hr⟩ = 2
      · refine ⟨.Z, funext fun i => ?_⟩
        rw [hk]
        simp only [metaplecticWeight]
        split_ifs with hi
        · rw [hz i hi, h02]
          rfl
        · have := h3' _ _ (hpos i hi)
          rw [show k i = 0 by have := h2' i; omega]
          rfl
      · have h01 (i) : k i ≤ 1 := by
          have := h1' ⟨0, hr⟩ i (Fin.le_def.2 (Nat.zero_le _))
          have := h2' ⟨0, hr⟩
          omega
        by_cases h0 : ∃ i, k i = 1
        · obtain ⟨i, hi⟩ := h0
          have hS : ({i | k i = 1} : Finset _).Nonempty := ⟨i, by simpa using hi⟩
          have hm := Finset.max'_mem _ hS
          obtain ⟨m, hmS⟩ : ∃ m, m = Finset.max' _ hS := ⟨_, rfl⟩
          rw [← hmS] at hm
          refine ⟨.Y (m + 1) ⟨Nat.succ_pos _, m.2⟩, funext fun i => ?_⟩
          have hm1 : k m = 1 := by simpa using hm
          have hi := h2' i
          have hi1 := h01 i
          rw [hk]
          simp only [metaplecticWeight]
          split_ifs with him
          · have := h1' i m (Fin.le_def.2 (Nat.le_of_lt_succ him))
            rw [show k i = 1 by omega]
            rfl
          · by_cases hi' : k i = 1
            · have : i ≤ m := hmS ▸ Finset.le_max' _ i (by simpa using hi')
              exact absurd (Nat.lt_succ_of_le (Fin.le_def.1 this)) him
            · rw [show k i = 0 by omega]
              rfl
        · refine ⟨.one, funext fun i => ?_⟩
          have hi := h2' i
          have hi1 := h01 i
          rw [hk, show k i = 0 by have : k i ≠ 1 := fun h => h0 ⟨i, h⟩; omega]
          rfl
    · have h2' (i) : 0 ≤ k i ∧ k i ≤ 1 := by
        have := h2 i
        rw [hk] at this
        constructor
        · have h : (-1 : ℚ) < k i := by linarith
          have : (-1 : ℤ) < k i := by exact_mod_cast h
          omega
        · have h : (k i : ℚ) < 2 := by linarith
          have : k i < 2 := by exact_mod_cast h
          omega
      have h3' (i : Fin ((N - 1) / 2)) (h : (i : ℕ) ≠ 0) : k i = 0 := by
        have h5 := h3 _ _ (hpos i h)
        have h6 := h1 (hpos i h).le
        rw [hk, hk] at h5 h6
        have h5' : (k ⟨0, hr⟩ : ℚ) + k i ≤ 1 := by linarith
        have h6' : (k i : ℚ) ≤ k ⟨0, hr⟩ := by linarith
        have h7 : k ⟨0, hr⟩ + k i ≤ 1 := by exact_mod_cast h5'
        have h8 : k i ≤ k ⟨0, hr⟩ := by exact_mod_cast h6'
        have := h2' i
        omega
      have h0 := h2' ⟨0, hr⟩
      refine ⟨.X ⟨(k ⟨0, hr⟩).toNat, by omega⟩, funext fun i => ?_⟩
      rw [hk]
      simp only [metaplecticWeight]
      split_ifs with hi
      · rw [hz i hi, add_comm]
        congr 1
        exact_mod_cast Int.toNat_of_nonneg h0.1
      · rw [h3' i hi]
        norm_num

/-- The weight `c λ_i`. -/
theorem weightCoordinates_single {n : ℕ} (i l : Fin n) (c : ℤ) :
    weightCoordinates n (Pi.single i c) l = c * fundamentalWeight n i l := by
  change ∑ j, ((Pi.single i c : Fin n → ℤ) j : ℚ) * fundamentalWeight n j l = _
  rw [Finset.sum_eq_single i (fun j _ h => by rw [Pi.single_eq_of_ne h, Int.cast_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]

/-- The simple objects of `SO(3)₂` have the weights `0`, `4`, `2`, `1` and `3` of `sl_2`. -/
theorem metaplecticWeight_three (hN : Odd 3) (h1 : IsIndex 3 1) :
    metaplecticWeight (.one : Label 3 hN) = weightCoordinates 1 (Pi.single 0 0) ∧
      metaplecticWeight (.Z : Label 3 hN) = weightCoordinates 1 (Pi.single 0 4) ∧
      metaplecticWeight (.Y 1 h1 : Label 3 hN) = weightCoordinates 1 (Pi.single 0 2) ∧
      metaplecticWeight (.X 0 : Label 3 hN) = weightCoordinates 1 (Pi.single 0 1) ∧
      metaplecticWeight (.X 1 : Label 3 hN) = weightCoordinates 1 (Pi.single 0 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> funext l <;> rw [weightCoordinates_single] <;>
    (obtain rfl : l = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _) <;>
    simp [metaplecticWeight, fundamentalWeight] <;> norm_num

/-- The objects `Y_i` of `SO(7)₂` have the weights `(1, 0, 0)`, `(1, 1, 0)` and `(1, 1, 1)`. -/
theorem metaplecticWeight_Y_seven :
    metaplecticWeight (.Y 1 (by decide) : Label 7 (by decide)) = ![1, 0, 0] ∧
      metaplecticWeight (.Y 2 (by decide) : Label 7 (by decide)) = ![1, 1, 0] ∧
      metaplecticWeight (.Y 3 (by decide) : Label 7 (by decide)) = ![1, 1, 1] := by
  decide

/-- The object `Z` has the weight `2 λ_1`. -/
theorem metaplecticWeight_Z (h : 0 < (N - 1) / 2) (h' : 5 ≤ N) :
    metaplecticWeight (.Z : Label N hN) = weightCoordinates _ (Pi.single ⟨0, h⟩ 2) := by
  funext l
  rw [weightCoordinates_single]
  simp only [metaplecticWeight, fundamentalWeight, Fin.le_def]
  split_ifs <;> first | (exfalso; omega) | norm_num

/-- The object `Y_i` has the weight `λ_i` for `i < r`, and `2 λ_r` for `i = r`. -/
theorem metaplecticWeight_Y {i : ℕ} (hi : IsIndex N i) (h : i - 1 < (N - 1) / 2) :
    metaplecticWeight (.Y i hi : Label N hN) =
      weightCoordinates _ (Pi.single ⟨i - 1, h⟩ (if i = (N - 1) / 2 then 2 else 1)) := by
  funext l
  have := hi.1
  have := l.2
  rw [weightCoordinates_single]
  simp only [metaplecticWeight, fundamentalWeight, Fin.le_def]
  split_ifs <;> first | (exfalso; omega) | norm_num

/-- The two objects `X` have the weights `λ_r` and `λ_1 + λ_r`. -/
theorem metaplecticWeight_X (a : Fin 2) (h : 0 < (N - 1) / 2) (h' : 5 ≤ N) :
    metaplecticWeight (.X a : Label N hN) =
      weightCoordinates _ (Pi.single ⟨0, h⟩ (a : ℤ) +
        Pi.single ⟨(N - 1) / 2 - 1, Nat.sub_lt h Nat.one_pos⟩ 1) := by
  funext l
  have := l.2
  rw [map_add, Pi.add_apply, weightCoordinates_single, weightCoordinates_single]
  simp only [metaplecticWeight, fundamentalWeight, Fin.le_def]
  split_ifs <;> first | (exfalso; omega) | (push_cast; ring)

end Published3.SimpleObjectsSanity
