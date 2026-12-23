/-
Tests of a round of Bareiss's fraction-free elimination.
-/
import Mathlib.Tactic
import Canon.Lemmas.Matrix.Bareiss
import Canon.Published3.LinearAlgebra.BareissRound

/-!
# Fraction-free elimination, tested

The rounds on a matrix of integers of size three are computed. On a square matrix of integers whose
leading minors do not vanish the rounds end with the determinant, so all the divisions are exact.
-/

namespace Published3.BareissRoundSanity

open Matrix

/-- The first round on a matrix of size three. -/
theorem bareissRound_first :
    bareissRound 1 (!![2, 1, 1; 4, 3, 3; 8, 7, 9] : Matrix (Fin 3) (Fin 3) ℤ) =
      !![2, 2; 6, 10] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The second round divides by the pivot `2` of the first one, and leaves the determinant `4` of
the matrix at the start. -/
theorem bareissRound_second :
    bareissRound 2 (!![2, 2; 6, 10] : Matrix (Fin 2) (Fin 2) ℤ) = !![4] := by
  ext i j
  fin_cases i; fin_cases j
  decide

/-- A round on a matrix with more columns than rows. -/
theorem bareissRound_rectangular :
    bareissRound 1 (!![3, 1, 5; 2, 4, 7] : Matrix (Fin 2) (Fin 3) ℤ) = !![10, 11] := by
  ext i j
  fin_cases i; fin_cases j <;> decide

/-- On a matrix of size two the first round gives the determinant. -/
theorem bareissRound_one {R : Type*} [EuclideanDomain R] (A : Matrix (Fin 2) (Fin 2) R) :
    bareissRound 1 A 0 0 = A.det := by
  simp [bareissRound, det_fin_two, mul_comm]

/-- On a matrix of size three the first two rounds give the determinant, if the first pivot is not
zero. -/
theorem bareissRound_bareissRound {R : Type*} [EuclideanDomain R] (A : Matrix (Fin 3) (Fin 3) R)
    (hA : A 0 0 ≠ 0) : bareissRound (A 0 0) (bareissRound 1 A) 0 0 = A.det := by
  have h : ∀ i j, bareissRound 1 A i j = A 0 0 * A i.succ j.succ - A i.succ 0 * A 0 j.succ :=
    fun i j => by simp [bareissRound]
  rw [bareissRound, of_apply, h, h, h, h, det_fin_three]
  refine (EuclideanDomain.eq_div_of_mul_eq_right hA ?_).symm
  simp
  ring

/-- A round commutes with the transposition of the matrix. -/
theorem bareissRound_transpose {R : Type*} [EuclideanDomain R] {m n : ℕ} (p : R)
    (A : Matrix (Fin (m + 1)) (Fin (n + 1)) R) : bareissRound p Aᵀ = (bareissRound p A)ᵀ := by
  ext i j
  simp [bareissRound, mul_comm]

/-- The last entry that the elimination of a square matrix leaves, for the previous pivot `p`. -/
def lastEntry {R : Type*} [EuclideanDomain R] :
    (n : ℕ) → R → Matrix (Fin (n + 1)) (Fin (n + 1)) R → R
  | 0, _, A => A 0 0
  | n + 1, p, A => lastEntry n (A 0 0) (bareissRound p A)

/-- The rounds on integers are those on rational numbers, as long as the pivots do not vanish. -/
theorem cast_lastEntry (N : ℕ → ℕ → ℤ) (m : ℕ) : ∀ (k : ℕ) (p : ℤ)
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ),
    (p : ℚ) = (Bareiss.step^[k] ((1 : ℚ), fun a b => (N a b : ℚ))).1 → p ≠ 0 →
    (∀ i j, (B i j : ℚ) = (Bareiss.step^[k] ((1 : ℚ), fun a b => (N a b : ℚ))).2 i j) →
    (∀ l < k + m, (Bareiss.step^[l] ((1 : ℚ), fun a b => (N a b : ℚ))).2 0 0 ≠ 0) →
    ((lastEntry m p B : ℤ) : ℚ) = (Bareiss.step^[k + m] ((1 : ℚ), fun a b => (N a b : ℚ))).2 0 0 := by
  induction m with
  | zero => exact fun k p B _ _ hB _ => hB 0 0
  | succ m ih =>
    intro k p B hp hp0 hB hpiv
    rw [lastEntry, show k + (m + 1) = k + 1 + m by omega]
    have h00 : (B 0 0 : ℚ) = (Bareiss.step^[k] ((1 : ℚ), fun a b => (N a b : ℚ))).2 0 0 := hB 0 0
    refine ih (k + 1) (B 0 0) (bareissRound p B) ?_ ?_ ?_ ?_
    · rw [Function.iterate_succ_apply']
      exact h00
    · intro h
      exact hpiv k (by omega) (by rw [← h00, h, Int.cast_zero])
    · intro i j
      obtain ⟨z, hz, -⟩ := Bareiss.exists_int_iterate_step_snd (k + 1) N
        (fun l hl => hpiv l (by omega)) i j
      have hz' := hz
      rw [Function.iterate_succ_apply'] at hz'
      have hq : (((B 0 0 * B i.succ j.succ - B i.succ 0 * B 0 j.succ : ℤ) : ℚ)) = (p * z : ℤ) := by
        have h1 := hB i.succ j.succ
        have h2 := hB i.succ 0
        have h3 := hB 0 j.succ
        simp only [Bareiss.step] at hz'
        rw [← hp] at hz'
        have hp1 : (p : ℚ) ≠ 0 := by exact_mod_cast hp0
        rw [div_eq_iff hp1] at hz'
        push_cast
        rw [h00, h1, h2, h3, mul_comm (p : ℚ), ← hz']
        simp
      have hq' : B 0 0 * B i.succ j.succ - B i.succ 0 * B 0 j.succ = p * z := by exact_mod_cast hq
      rw [hz, bareissRound, of_apply, hq']
      congr 1
      exact mul_div_cancel_left₀ _ hp0
    · intro l hl
      exact hpiv l (by omega)

/-- **Fraction-free elimination ends with the determinant**: on a square matrix of integers whose
leading minors do not vanish, the entry that the rounds leave is the determinant. -/
theorem lastEntry_eq_det {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hA : ∀ (k : ℕ) (hk : k ≤ n + 1), (A.submatrix (Fin.castLE hk) (Fin.castLE hk)).det ≠ 0) :
    lastEntry n 1 A = A.det := by
  classical
  set N : ℕ → ℕ → ℤ := fun a b => if h : a < n + 1 ∧ b < n + 1 then A ⟨a, h.1⟩ ⟨b, h.2⟩ else 0
    with hN
  have hNA : ∀ i j : Fin (n + 1), N i j = A i j := fun i j => by
    rw [hN]
    exact dif_pos ⟨i.2, j.2⟩
  have hpiv : ∀ k < n + 1, (Bareiss.step^[k] ((1 : ℚ), fun a b => (N a b : ℚ))).2 0 0 ≠ 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk h0
      have h := Bareiss.iterate_step_snd k (fun a b => (N a b : ℚ))
        (fun l hl => ih l hl (by omega)) 0 0
      rw [h0] at h
      refine hA (1 + k) (by omega) ?_
      have hc : ((A.submatrix (Fin.castLE (show 1 + k ≤ n + 1 by omega))
          (Fin.castLE (show 1 + k ≤ n + 1 by omega))).det : ℚ) = 0 := by
        rw [h, Int.cast_det]
        congr 1
        ext a b
        have ha : (if (a : ℕ) < k then (a : ℕ) else 0 + k) = a := by
          split_ifs <;> omega
        have hb : (if (b : ℕ) < k then (b : ℕ) else 0 + k) = b := by
          split_ifs <;> omega
        simp only [Bareiss.corner, of_apply, ha, hb, map_apply, submatrix_apply]
        rw [← hNA]
        rfl
      exact_mod_cast hc
  have h := cast_lastEntry N n 0 1 A (by simp) one_ne_zero (fun i j => by simp [hNA])
    (fun l hl => hpiv l (by omega))
  rw [zero_add, Bareiss.iterate_step_snd n _ (fun l hl => hpiv l (by omega))] at h
  rw [add_comm 1 n] at h
  have hdet : (A.det : ℚ) = (Bareiss.corner (fun a b => (N (if a < n then a else 0 + n)
      (if b < n then b else 0 + n) : ℚ)) (n + 1)).det := by
    rw [Int.cast_det]
    congr 1
    ext a b
    have ha : (if (a : ℕ) < n then (a : ℕ) else 0 + n) = a := by
      split_ifs <;> omega
    have hb : (if (b : ℕ) < n then (b : ℕ) else 0 + n) = b := by
      split_ifs <;> omega
    simp only [Bareiss.corner, of_apply, ha, hb, map_apply, hNA]
  exact_mod_cast h.trans hdet.symm

end Published3.BareissRoundSanity
