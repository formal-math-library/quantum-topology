import Canon.Topology.Knot.TriplyGraded.PoincareSeries
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.HahnSeries.Multiplication

namespace TriplyGraded

open HahnSeries

/-- The coefficient at `(e, j, f)` is the dimension of the piece in tridegree
`(e - 2j - f, j, f)`. -/
theorem poincareSeries_coeff (k : Type*) [Field k] (V : ℤ × ℤ × ℤ → Type*)
    [∀ d, AddCommGroup (V d)] [∀ d, Module k (V d)] [∀ d, FiniteDimensional k (V d)]
    (hV : ∃ m : ℤ × ℤ × ℤ, ∀ d, Nontrivial (V d) → m ≤ (d.1 + 2 * d.2.1 + d.2.2, d.2.1, d.2.2))
    (x : ℤ × ℤ × ℤ) :
    (poincareSeries k V hV).coeff x =
      Module.finrank k (V (x.1 - 2 * x.2.1 - x.2.2, x.2.1, x.2.2)) :=
  rfl

/-- A nontrivial `Fin n → k` has `0 < n`. -/
theorem pos_of_nontrivial_fin {k : Type*} {n : ℕ} (h : Nontrivial (Fin n → k)) : 0 < n := by
  obtain ⟨f, g, hfg⟩ := h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd (funext fun i => i.elim0) hfg
  · exact hn

/-- A lower bound on the support of `n` is the lower bound `hV` of the family `Fin (n d) → k`. -/
theorem fin_bound (k : Type*) (n : ℤ × ℤ × ℤ → ℕ) (m : ℤ × ℤ × ℤ)
    (h : ∀ d, 0 < n d → m ≤ (d.1 + 2 * d.2.1 + d.2.2, d.2.1, d.2.2)) :
    ∃ m : ℤ × ℤ × ℤ, ∀ d, Nontrivial (Fin (n d) → k) →
      m ≤ (d.1 + 2 * d.2.1 + d.2.2, d.2.1, d.2.2) :=
  ⟨m, fun d hd => h d (pos_of_nontrivial_fin hd)⟩

/-- On a hand-built family `Fin (n d) → k`, the coefficient at `(e, j, f)` is
`n (e - 2j - f, j, f)`. -/
theorem poincareSeries_fin_coeff (k : Type*) [Field k] (n : ℤ × ℤ × ℤ → ℕ)
    (hV : ∃ m : ℤ × ℤ × ℤ, ∀ d, Nontrivial (Fin (n d) → k) →
      m ≤ (d.1 + 2 * d.2.1 + d.2.2, d.2.1, d.2.2)) (x : ℤ × ℤ × ℤ) :
    (poincareSeries k (fun d => Fin (n d) → k) hV).coeff x =
      n (x.1 - 2 * x.2.1 - x.2.2, x.2.1, x.2.2) := by
  rw [poincareSeries_coeff]
  exact congrArg _ (Module.finrank_fin_fun k)

/-- Multiplying by `1 - q` subtracts the coefficient two steps down in the `q^{1/2}` exponent. -/
theorem coeff_mul_one_sub_q (X : HahnSeries (ℤ × ℤ × ℤ) ℤ) (x : ℤ × ℤ × ℤ) :
    (X * (1 - q)).coeff x = X.coeff x - X.coeff (x - (2, 0, 0)) := by
  rw [mul_sub, mul_one, coeff_sub, q, coeff_mul_single, mul_one]

theorem monomials_coeff :
    Q.coeff (1, 0, 0) = 1 ∧ A.coeff (2, 1, 0) = 1 ∧ T.coeff (1, 0, 1) = 1 ∧
      q.coeff (2, 0, 0) = 1 ∧ a.coeff (0, 1, 0) = 1 ∧ t.coeff (0, 0, 2) = 1 ∧
      Q.coeff (0, 0, 0) = 0 ∧ A.coeff (0, 1, 0) = 0 ∧ t.coeff (2, 0, 2) = 0 := by
  simp [Q, A, T, q, a, t]

/-- One dimension in tridegree `(i, j, l)`, none elsewhere. -/
def dimLine (i j l : ℤ) (d : ℤ × ℤ × ℤ) : ℕ := if d = (i, j, l) then 1 else 0

theorem dimLine_bound (k : Type*) (i j l : ℤ) :
    ∃ m : ℤ × ℤ × ℤ, ∀ d, Nontrivial (Fin (dimLine i j l d) → k) →
      m ≤ (d.1 + 2 * d.2.1 + d.2.2, d.2.1, d.2.2) :=
  fin_bound k _ (i + 2 * j + l, j, l) fun d hd => by
    unfold dimLine at hd
    split_ifs at hd with h
    · subst h; exact le_rfl
    · exact absurd hd (lt_irrefl 0)

/-- The family of `P_{R_1}`: dimension `1` in `(2m, 0, 0)` and in `(2m − 2, 1, 0)` for `m ≥ 0`. -/
def dimR1 (d : ℤ × ℤ × ℤ) : ℕ :=
  if (d.2.2 = 0 ∧ d.2.1 = 0 ∧ 0 ≤ d.1 ∧ d.1 % 2 = 0) ∨
      (d.2.2 = 0 ∧ d.2.1 = 1 ∧ -2 ≤ d.1 ∧ d.1 % 2 = 0) then 1 else 0

theorem dimR1_bound (k : Type*) :
    ∃ m : ℤ × ℤ × ℤ, ∀ d, Nontrivial (Fin (dimR1 d) → k) →
      m ≤ (d.1 + 2 * d.2.1 + d.2.2, d.2.1, d.2.2) :=
  fin_bound k dimR1 (0, 0, 0) fun d hd => by
    unfold dimR1 at hd
    refine Prod.mk_le_mk.2 ⟨?_, Prod.mk_le_mk.2 ⟨?_, ?_⟩⟩ <;> split_ifs at hd <;> omega

/-- The family of `P_{R_2}`: dimension `C(2, j)·(m + 1)` in `(2m − 2j, j, 0)` for `0 ≤ j ≤ 2` and
`m ≥ 0` (so `m = (i + 2j)/2`). -/
def dimR2 (d : ℤ × ℤ × ℤ) : ℕ :=
  if d.2.2 = 0 ∧ (d.2.1 = 0 ∨ d.2.1 = 1 ∨ d.2.1 = 2) ∧ 0 ≤ d.1 + 2 * d.2.1 ∧ d.1 % 2 = 0 then
    Nat.choose 2 d.2.1.toNat * ((d.1 + 2 * d.2.1) / 2 + 1).toNat
  else 0

theorem dimR2_bound (k : Type*) :
    ∃ m : ℤ × ℤ × ℤ, ∀ d, Nontrivial (Fin (dimR2 d) → k) →
      m ≤ (d.1 + 2 * d.2.1 + d.2.2, d.2.1, d.2.2) :=
  fin_bound k dimR2 (0, 0, 0) fun d hd => by
    unfold dimR2 at hd
    refine Prod.mk_le_mk.2 ⟨?_, Prod.mk_le_mk.2 ⟨?_, ?_⟩⟩ <;> split_ifs at hd <;> omega

/-- The family of `P_{B_s}` at `n = 2`: dimension `m + 1` in `(2m + 1, 0, 0)` for `m ≥ 0`,
`2m + 3` in `(2m − 1, 1, 0)` for `m ≥ −1`, `m + 1` in `(2m − 5, 2, 0)` for `m ≥ 0`. -/
def dimBs (d : ℤ × ℤ × ℤ) : ℕ :=
  if d.2.2 = 0 ∧ d.2.1 = 0 ∧ 1 ≤ d.1 ∧ d.1 % 2 = 1 then ((d.1 - 1) / 2 + 1).toNat
  else if d.2.2 = 0 ∧ d.2.1 = 1 ∧ -3 ≤ d.1 ∧ d.1 % 2 = 1 then (d.1 + 4).toNat
  else if d.2.2 = 0 ∧ d.2.1 = 2 ∧ -5 ≤ d.1 ∧ d.1 % 2 = 1 then ((d.1 + 5) / 2 + 1).toNat
  else 0

theorem dimBs_bound (k : Type*) :
    ∃ m : ℤ × ℤ × ℤ, ∀ d, Nontrivial (Fin (dimBs d) → k) →
      m ≤ (d.1 + 2 * d.2.1 + d.2.2, d.2.1, d.2.2) :=
  fin_bound k dimBs (-1, 0, 0) fun d hd => by
    unfold dimBs at hd
    refine Prod.mk_le_mk.2 ⟨?_, Prod.mk_le_mk.2 ⟨?_, ?_⟩⟩ <;> split_ifs at hd <;> omega

/-- A line in tridegree `(i, j, l)`, any integers, has the series
`single (i + 2j + l, j, l) 1`. -/
theorem poincareSeries_line (k : Type*) [Field k] (i j l : ℤ) :
    poincareSeries k (fun d => Fin (dimLine i j l d) → k) (dimLine_bound k i j l) =
      single (i + 2 * j + l, j, l) 1 := by
  ext ⟨e, b, f⟩
  rw [poincareSeries_fin_coeff, coeff_single]
  simp only [dimLine, Prod.mk.injEq, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  split_ifs <;> first | rfl | omega

/-- At `(−3, 1, 2)`, the series is `single (1, 1, 2) 1 = Q * a * t`. -/
theorem poincareSeries_line_neg_three_one_two (k : Type*) [Field k] :
    poincareSeries k (fun d => Fin (dimLine (-3) 1 2 d) → k) (dimLine_bound k (-3) 1 2) =
      single (1, 1, 2) 1 ∧
    poincareSeries k (fun d => Fin (dimLine (-3) 1 2 d) → k) (dimLine_bound k (-3) 1 2) =
      Q * a * t := by
  rw [poincareSeries_line]
  exact ⟨by norm_num, by norm_num [Q, a, t, single_mul_single, Prod.mk_add_mk]⟩

/-- At `(1, 0, 0)` the series is `Q`. -/
theorem poincareSeries_line_Q (k : Type*) [Field k] :
    poincareSeries k (fun d => Fin (dimLine 1 0 0 d) → k) (dimLine_bound k 1 0 0) = Q := by
  rw [poincareSeries_line, Q]; norm_num

/-- T1 at `(0, 1, 0)`: the series is `A`. -/
theorem poincareSeries_line_A (k : Type*) [Field k] :
    poincareSeries k (fun d => Fin (dimLine 0 1 0 d) → k) (dimLine_bound k 0 1 0) = A := by
  rw [poincareSeries_line, A]; norm_num

/-- At `(0, 0, 1)`: the series is `T`. -/
theorem poincareSeries_line_T (k : Type*) [Field k] :
    poincareSeries k (fun d => Fin (dimLine 0 0 1 d) → k) (dimLine_bound k 0 0 1) = T := by
  rw [poincareSeries_line, T]; norm_num

/-- At `(0, 0, 2)`, the series is `T * T = t * q`, and it is not `t`. -/
theorem poincareSeries_line_T_sq (k : Type*) [Field k] :
    poincareSeries k (fun d => Fin (dimLine 0 0 2 d) → k) (dimLine_bound k 0 0 2) = T * T ∧
    poincareSeries k (fun d => Fin (dimLine 0 0 2 d) → k) (dimLine_bound k 0 0 2) = t * q ∧
    poincareSeries k (fun d => Fin (dimLine 0 0 2 d) → k) (dimLine_bound k 0 0 2) ≠ t := by
  rw [poincareSeries_line]
  refine ⟨by norm_num [T, single_mul_single, Prod.mk_add_mk],
    by norm_num [t, q, single_mul_single, Prod.mk_add_mk], fun h => ?_⟩
  have := congrArg (fun s : HahnSeries (ℤ × ℤ × ℤ) ℤ => s.coeff (0, 0, 2)) h
  simp [t] at this

theorem poincareSeries_line_one (k : Type*) [Field k] :
    poincareSeries k (fun d => Fin (dimLine 0 0 0 d) → k) (dimLine_bound k 0 0 0) = 1 := by
  rw [poincareSeries_line]
  rfl

/-- The family of `P_{R_1}` has `P · (1 − q) = 1 + a`. -/
theorem poincareSeries_R1 (k : Type*) [Field k] :
    poincareSeries k (fun d => Fin (dimR1 d) → k) (dimR1_bound k) * (1 - q) = 1 + a := by
  ext ⟨e, b, f⟩
  rw [coeff_mul_one_sub_q]
  repeat rw [poincareSeries_fin_coeff]
  simp only [coeff_add, coeff_one, a, coeff_single, dimR1, Prod.mk_sub_mk, sub_zero,
    Prod.mk_eq_zero, Prod.mk.injEq, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  split_ifs <;> omega

/-- T3: the family of `P_{R_2}` has `P · (1 − q)^2 = (1 + a)^2`. -/
theorem poincareSeries_R2 (k : Type*) [Field k] :
    poincareSeries k (fun d => Fin (dimR2 d) → k) (dimR2_bound k) * (1 - q) ^ 2 =
      (1 + a) ^ 2 := by
  ext ⟨e, b, f⟩
  rw [sq, sq, ← mul_assoc]
  simp only [coeff_mul_one_sub_q]
  repeat rw [poincareSeries_fin_coeff]
  simp only [add_mul, mul_add, one_mul, mul_one,
    a, single_mul_single, coeff_add, coeff_one, coeff_single, dimR2, Prod.mk_sub_mk,
    Prod.mk_add_mk, sub_zero, Prod.mk_eq_zero, Prod.mk.injEq]
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ (b ≠ 0 ∧ b ≠ 1 ∧ b ≠ 2)) with
    rfl | rfl | rfl | ⟨h0, h1, h2⟩
  · simp [Int.ofNat_toNat]
    split_ifs <;> omega
  · simp [Int.ofNat_toNat]
    split_ifs <;> omega
  · simp [Int.ofNat_toNat]
    split_ifs <;> omega
  · simp [h0, h1, h2]

/-- The family of `P_{B_s}` at `n = 2` has `P · (1 − q)^2 = (1 + a)(Q + Q^{−3} A)`, with
`Q^{−3} = single (−3, 0, 0) 1`. -/
theorem poincareSeries_Bs (k : Type*) [Field k] :
    poincareSeries k (fun d => Fin (dimBs d) → k) (dimBs_bound k) * (1 - q) ^ 2 =
      (1 + a) * (Q + single (-3, 0, 0) 1 * A) := by
  ext ⟨e, b, f⟩
  rw [sq, ← mul_assoc]
  simp only [coeff_mul_one_sub_q]
  repeat rw [poincareSeries_fin_coeff]
  simp only [add_mul, mul_add, one_mul, mul_one,
    a, Q, A, single_mul_single, coeff_add, coeff_single, dimBs, Prod.mk_sub_mk, Prod.mk_add_mk,
    sub_zero, Prod.mk.injEq]
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ (b ≠ 0 ∧ b ≠ 1 ∧ b ≠ 2)) with
    rfl | rfl | rfl | ⟨h0, h1, h2⟩
  · simp [Int.ofNat_toNat]
    split_ifs <;> omega
  · simp [Int.ofNat_toNat]
    split_ifs <;> omega
  · simp [Int.ofNat_toNat]
    split_ifs <;> omega
  · simp [h0, h1, h2]

theorem Q_add_Q_neg_three_mul_A :
    Q + single (-3, 0, 0) 1 * A = Q + a * single (-1, 0, 0) 1 := by
  norm_num [A, a, single_mul_single, Prod.mk_add_mk]

/-- `q = Q^2` (pdf p. 14). -/
theorem q_eq_Q_mul_Q : q = Q * Q := by
  norm_num [q, Q, single_mul_single, Prod.mk_add_mk]

/-- `t = T^2 Q^{−2}` (pdf p. 14), with `Q^{−2} = single (−2, 0, 0) 1`. -/
theorem t_eq_T_mul_T_mul_Q_neg_two : t = T * T * single (-2, 0, 0) 1 := by
  norm_num [t, T, single_mul_single, Prod.mk_add_mk]

/-- `a = A Q^{−2}` (pdf p. 14), with `Q^{−2} = single (−2, 0, 0) 1`. -/
theorem a_eq_A_mul_Q_neg_two : a = A * single (-2, 0, 0) 1 := by
  norm_num [a, A, single_mul_single, Prod.mk_add_mk]

end TriplyGraded
