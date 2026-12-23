import Canon.Published2.GlWeight
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.LinearCombination

/-!
# Tests for Weyl's dimension formula

The formula gives the dimensions of the exterior powers, of the symmetric powers and of the adjoint
representation of `GL_3`. It is a quotient of two determinants of Vandermonde and an integer.
-/

namespace Published2.GlWeight.Sanity

/-- Property. The sum of the entries of the staircase is the number of the positive roots. -/
theorem sum_staircase (n : ℕ) : ∑ i, staircase n i = n.choose 2 := by
  rw [← Equiv.sum_comp Fin.revPerm, Nat.choose_two_right, ← Finset.sum_range_id, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.revPerm_apply, staircase, Fin.val_rev]
  lia

/-- Property. The staircase decreases by `1` from each place to the next. -/
theorem staircase_succ {n : ℕ} (i : Fin n) :
    staircase (n + 1) i.castSucc = staircase (n + 1) i.succ + 1 := by
  simp only [staircase, Fin.val_castSucc, Fin.val_succ]
  lia

private theorem cast_staircase {n : ℕ} (i : Fin n) : (staircase n i : ℚ) = n - 1 - i := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 i.pos
  rw [staircase, Nat.add_sub_cancel, Nat.cast_sub (Nat.le_of_lt_succ i.2)]
  push_cast
  ring

/-- Property. The first row of the product in Weyl's formula. -/
theorem weylDimension_cons {n : ℕ} (a : ℤ) (γ : Fin n → ℤ) :
    weylDimension (Fin.cons a γ) = (∏ j : Fin n, (a - γ j) / ((j : ℚ) + 1)) * weylDimension γ := by
  rw [weylDimension, Fin.prod_univ_succ, Fin.prod_Ioi_zero]
  simp only [Fin.prod_Ioi_succ, Fin.cons_zero, Fin.cons_succ, weylDimension, cast_staircase]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => congrArg _ ?_
    rw [Fin.val_succ, Fin.val_zero]
    push_cast
    ring
  · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => congrArg _ ?_
    rw [Fin.val_succ, Fin.val_succ]
    push_cast
    ring

/-- Property. The trivial representation, with `γ = δ`, has dimension `1`. -/
theorem weylDimension_staircase (n : ℕ) : weylDimension (fun i => (staircase n i : ℤ)) = 1 := by
  refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j hj => ?_
  rw [Int.cast_natCast, Int.cast_natCast, div_self]
  rw [Finset.mem_Ioi, Fin.lt_def] at hj
  rw [sub_ne_zero, Nat.cast_injective.ne_iff, staircase, staircase]
  lia

/-- Property. The dimension is a quotient of two determinants of Vandermonde. -/
theorem weylDimension_eq_vandermonde {n : ℕ} (γ : Fin n → ℤ) :
    weylDimension γ = (Matrix.vandermonde fun i => (γ i : ℚ)).det /
      (Matrix.vandermonde fun i => (staircase n i : ℚ)).det := by
  simp only [Matrix.det_vandermonde, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  rw [← neg_sub, ← neg_sub (staircase n j : ℚ), neg_div_neg_eq]

/-- Property. Exchanging entries of `γ` changes the sign. -/
theorem weylDimension_perm {n : ℕ} (γ : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) :
    weylDimension (γ ∘ σ) = σ.sign * weylDimension γ := by
  rw [weylDimension_eq_vandermonde, weylDimension_eq_vandermonde, ← mul_div_assoc]
  exact congrArg (· / _) (Matrix.det_permute σ (Matrix.vandermonde fun i => (γ i : ℚ)))

/-- Property. The dimension is an integer. -/
theorem exists_int {n : ℕ} (γ : Fin n → ℤ) : ∃ d : ℤ, weylDimension γ = d := by
  cases n with
  | zero => exact ⟨1, by simp [weylDimension]⟩
  | succ n =>
    obtain ⟨d, hd⟩ := Matrix.superFactorial_dvd_vandermonde_det γ
    have h1 : (Matrix.vandermonde fun i => (γ i : ℚ)).det = n.superFactorial * d := by
      have h := congrArg (Int.cast : ℤ → ℚ) hd
      rw [Int.cast_mul, Int.cast_natCast, Int.cast_det] at h
      rw [← h]
      exact congrArg Matrix.det (funext₂ fun i j => by simp [Matrix.vandermonde_apply])
    have h2 : (Matrix.vandermonde fun i => (staircase (n + 1) i : ℚ)).det =
        (Fin.revPerm : Equiv.Perm (Fin (n + 1))).sign * n.superFactorial := by
      rw [← Matrix.det_vandermonde_id_eq_superFactorial, ← Matrix.det_permute]
      refine congrArg Matrix.det (funext₂ fun i j => ?_)
      simp [staircase, Matrix.vandermonde_apply, Fin.val_rev]
    refine ⟨(Fin.revPerm : Equiv.Perm (Fin (n + 1))).sign * d, ?_⟩
    have h3 : (n.superFactorial : ℚ) ≠ 0 := by
      rw [← Matrix.det_vandermonde_id_eq_superFactorial, Matrix.det_vandermonde_ne_zero_iff]
      exact Nat.cast_injective.comp Fin.val_injective
    rw [weylDimension_eq_vandermonde, h1, h2]
    obtain h | h := Int.units_eq_one_or (Fin.revPerm : Equiv.Perm (Fin (n + 1))).sign <;> rw [h]
    all_goals
      push_cast
      field_simp

/-- Property. The dimension is positive for strictly decreasing `γ`. -/
theorem weylDimension_pos {n : ℕ} {γ : Fin n → ℤ} (hγ : StrictAnti γ) : 0 < weylDimension γ := by
  refine Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => ?_
  rw [Finset.mem_Ioi] at hj
  have h : staircase n j < staircase n i := by
    rw [Fin.lt_def] at hj
    rw [staircase, staircase]
    lia
  exact div_pos (sub_pos.2 (Int.cast_lt.2 (hγ hj))) (sub_pos.2 (Nat.cast_lt.2 h))

/-- Property. The dimension is `0` when two entries of `γ` are equal. -/
theorem weylDimension_eq_zero {n : ℕ} {γ : Fin n → ℤ} (hγ : ¬ γ.Injective) :
    weylDimension γ = 0 := by
  simp only [Function.Injective, not_forall] at hγ
  obtain ⟨i, j, h, hij⟩ := hγ
  rw [weylDimension_eq_vandermonde, Matrix.det_vandermonde_eq_zero_iff.2
    ⟨i, j, congrArg Int.cast h, hij⟩, zero_div]

/-- Example. The representation of `GL_3` on the matrices of trace `0` has the highest weight
`(1, 0, -1)` and dimension `8`. -/
theorem weylDimension_adjoint : weylDimension ![3, 1, -1] = 8 := by
  norm_num [weylDimension, staircase, Fin.prod_univ_succ, Fin.prod_Ioi_zero, Fin.prod_Ioi_succ]

/-- Example. The exterior power `⋀^d` of the space `ℚ^n` has the highest weight
`(1, …, 1, 0, …, 0)`, with `d` entries `1`. -/
theorem weylDimension_exterior {n d : ℕ} (hd : d ≤ n) :
    weylDimension (fun i : Fin n => (staircase n i : ℤ) + if (i : ℕ) < d then 1 else 0) =
      Module.finrank ℚ (⋀[ℚ]^d (Fin n → ℚ)) := by
  rw [exteriorPower.finrank_eq, Module.finrank_fin_fun]
  induction n generalizing d with
  | zero => simp [Nat.le_zero.1 hd, weylDimension]
  | succ n ih =>
    cases d with
    | zero => simpa using weylDimension_staircase (n + 1)
    | succ d =>
      have hn : d ≤ n := Nat.succ_le_succ_iff.1 hd
      have h (n : ℕ) (hn : d ≤ n) :
          ∏ j : Fin n, (if (j : ℕ) < d then 1 else ((j : ℚ) + 2) / (j + 1)) = (n + 1) / (d + 1) := by
        induction n, hn using Nat.le_induction with
        | base => 
          rw [div_self (Nat.cast_add_one_ne_zero d)]
          exact Finset.prod_eq_one fun j _ => if_pos j.2
        | succ n hn ih =>
          rw [Fin.prod_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last, ih, hn.not_gt, if_false]
          have := Nat.cast_add_one_ne_zero (R := ℚ) n
          have := Nat.cast_add_one_ne_zero (R := ℚ) d
          push_cast
          field_simp
          ring
      have h1 : (fun i : Fin (n + 1) => (staircase (n + 1) i : ℤ) + if (i : ℕ) < d + 1 then 1 else 0) =
          Fin.cons (n + 1 : ℤ) fun i : Fin n => (staircase n i : ℤ) + if (i : ℕ) < d then 1 else 0 := by
        funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · simp [staircase]
        · simp [staircase, Nat.sub_sub, add_comm]
      have h2 := congrArg (Nat.cast : ℕ → ℚ) (Nat.add_one_mul_choose_eq n d)
      push_cast at h2
      rw [h1, weylDimension_cons, ih hn]
      refine (congrArg (· * _) ((Finset.prod_congr rfl fun j _ => ?_).trans (h n hn))).trans ?_
      · have := Nat.cast_add_one_ne_zero (R := ℚ) j
        push_cast
        rw [cast_staircase]
        split_ifs
        · field_simp
          ring
        · ring
      · rw [div_mul_eq_mul_div, div_eq_iff (Nat.cast_add_one_ne_zero d), h2]

/-- Example. The symmetric power of degree `d` of a space with the basis `x_0, …, x_n` has the
highest weight `(d, 0, …, 0)`; the monomials of degree `d` are a basis. -/
theorem weylDimension_symmetric (n d : ℕ) :
    weylDimension (fun i => (staircase (n + 1) i : ℤ) + if i = 0 then (d : ℤ) else 0) =
      Fintype.card (Sym (Fin (n + 1)) d) := by
  have h (n : ℕ) : ∏ j : Fin n, ((d : ℚ) + j + 1) / (j + 1) = (n + d).choose d := by
    induction n with
    | zero => simp
    | succ n ih => 
      have h1 := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_succ_eq (n + d) d)
      rw [Nat.add_right_comm, Nat.add_sub_cancel] at h1
      push_cast at h1
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ih]
      rw [mul_div_assoc', div_eq_iff (Nat.cast_add_one_ne_zero n)]
      linear_combination h1
  have h1 : (fun i => (staircase (n + 1) i : ℤ) + if i = 0 then (d : ℤ) else 0) =
      Fin.cons (n + d : ℤ) fun i : Fin n => (staircase n i : ℤ) := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [staircase]
    · simp [staircase, Nat.sub_sub, add_comm]
  rw [h1, weylDimension_cons, weylDimension_staircase, mul_one, Sym.card_sym_eq_choose,
    Fintype.card_fin, Nat.add_right_comm, Nat.add_sub_cancel, ← h]
  refine Finset.prod_congr rfl fun j _ => congrArg (· / _) ?_
  push_cast
  rw [cast_staircase]
  ring

end Published2.GlWeight.Sanity
