import Canon.RingTheory.ClusterAlgebra.Basic
import Canon.Cluster.ExchangeMatrix
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

open ClusterAlgebra

namespace ClusterAlgebra.BasicSanity

/-- Agreement: over `ℚ`, `Matrix.mutate` is the source's formula (2.1), with `|·|` and `/ 2`. -/
theorem mutate_eq_source_formula {I I' : Type*} [DecidableEq I] [DecidableEq I']
    (B : Matrix (I ⊕ I') I ℚ) (k : I) (i : I ⊕ I') (j : I) :
    B.mutate k i j = if i = .inl k ∨ j = k then -B i j else
      B i j + (|B i k| * B (.inl k) j + B i k * |B (.inl k) j|) / 2 := by
  have key : ∀ a b : ℚ,
      max a 0 * max b 0 - max (-a) 0 * max (-b) 0 = (|a| * b + a * |b|) / 2 := by
    intro a b
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [max_eq_left ha, max_eq_left hb, max_eq_right (neg_nonpos.2 ha),
        max_eq_right (neg_nonpos.2 hb), abs_of_nonneg ha, abs_of_nonneg hb]; ring
    · rw [max_eq_left ha, max_eq_right hb, max_eq_right (neg_nonpos.2 ha),
        max_eq_left (neg_nonneg.2 hb), abs_of_nonneg ha, abs_of_nonpos hb]; ring
    · rw [max_eq_right ha, max_eq_left hb, max_eq_left (neg_nonneg.2 ha),
        max_eq_right (neg_nonpos.2 hb), abs_of_nonpos ha, abs_of_nonneg hb]; ring
    · rw [max_eq_right ha, max_eq_right hb, max_eq_left (neg_nonneg.2 ha),
        max_eq_left (neg_nonneg.2 hb), abs_of_nonpos ha, abs_of_nonpos hb]; ring
  unfold Matrix.mutate
  rw [Matrix.of_apply]
  split_ifs
  · rfl
  · rw [add_sub_assoc, key]

/-- The linear `A₃` exchange matrix `1 → 2 → 3` with one row `(0, 1, 0)`. -/
def bA3 : Matrix (Fin 3 ⊕ Fin 1) (Fin 3) ℤ :=
  Matrix.fromRows !![0, 1, 0; -1, 0, 1; 0, -1, 0] !![0, 1, 0]

/-- Mutating the linear `A₃` matrix at the middle vertex gives the oriented 3-cycle, and
the row `(0, 1, 0)` becomes `(0, -1, 1)`. -/
theorem mutate_A3 :
    bA3.mutate 1 = Matrix.fromRows !![0, -1, 1; 1, 0, -1; -1, 1, 0] !![0, -1, 1] := by
  ext (i | i) j <;> fin_cases i <;> fin_cases j <;> decide

/-- Matrix mutation in direction `k` negates the row `k` and the column `k`. -/
theorem mutate_apply_of_eq {I I' R : Type*} [Ring R] [LinearOrder R] [DecidableEq I]
    [DecidableEq I'] (B : Matrix (I ⊕ I') I R) (k : I) (i : I ⊕ I') (j : I)
    (h : i = .inl k ∨ j = k) : B.mutate k i j = -B i j := by
  unfold Matrix.mutate
  rw [Matrix.of_apply, if_pos h]

/-- Over a linearly ordered field, such as `ℝ`, an entry off the row `k` and the column `k` is
changed by `(|b_ik| b_kj + b_ik |b_kj|) / 2`. -/
theorem mutate_apply_of_ne {I I' R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [DecidableEq I] [DecidableEq I'] (B : Matrix (I ⊕ I') I R) (k : I) {i : I ⊕ I'} {j : I}
    (hi : i ≠ .inl k) (hj : j ≠ k) :
    B.mutate k i j = B i j + (|B i k| * B (.inl k) j + B i k * |B (.inl k) j|) / 2 := by
  have key : ∀ a b : R,
      max a 0 * max b 0 - max (-a) 0 * max (-b) 0 = (|a| * b + a * |b|) / 2 := by
    intro a b
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [max_eq_left ha, max_eq_left hb, max_eq_right (neg_nonpos.2 ha),
        max_eq_right (neg_nonpos.2 hb), abs_of_nonneg ha, abs_of_nonneg hb]; ring
    · rw [max_eq_left ha, max_eq_right hb, max_eq_right (neg_nonpos.2 ha),
        max_eq_left (neg_nonneg.2 hb), abs_of_nonneg ha, abs_of_nonpos hb]; ring
    · rw [max_eq_right ha, max_eq_left hb, max_eq_left (neg_nonneg.2 ha),
        max_eq_right (neg_nonpos.2 hb), abs_of_nonpos ha, abs_of_nonneg hb]; ring
    · rw [max_eq_right ha, max_eq_right hb, max_eq_left (neg_nonneg.2 ha),
        max_eq_left (neg_nonneg.2 hb), abs_of_nonpos ha, abs_of_nonpos hb]; ring
  unfold Matrix.mutate
  rw [Matrix.of_apply, if_neg (not_or.2 ⟨hi, hj⟩), add_sub_assoc, key]

/-- Matrix mutation in a fixed direction is an involution. -/
theorem mutate_mutate {I I' R : Type*} [Ring R] [LinearOrder R] [DecidableEq I]
    [DecidableEq I'] (B : Matrix (I ⊕ I') I R) (k : I) : (B.mutate k).mutate k = B := by
  ext i j
  by_cases h : i = .inl k ∨ j = k
  · rw [mutate_apply_of_eq _ k i j h, mutate_apply_of_eq _ k i j h, neg_neg]
  · have e : ∀ C : Matrix (I ⊕ I') I R, C.mutate k i j =
        C i j + max (C i k) 0 * max (C (.inl k) j) 0 -
          max (-C i k) 0 * max (-C (.inl k) j) 0 := by
      intro C
      unfold Matrix.mutate
      rw [Matrix.of_apply, if_neg h]
    rw [e (B.mutate k), e B, mutate_apply_of_eq B k i k (Or.inr rfl),
      mutate_apply_of_eq B k (.inl k) j (Or.inl rfl), neg_neg, neg_neg]
    abel

/-- The principal part of a mutated matrix is the mutation of the principal part: the rows
outside the column labels do not enter it. -/
theorem toRows₁_mutate_fromRows {I I' R : Type*} [Ring R] [LinearOrder R] [DecidableEq I]
    [DecidableEq I'] (B : Matrix I I R) (C : Matrix I' I R) (k : I) :
    ((Matrix.fromRows B C).mutate k).toRows₁ =
      ((Matrix.fromRows B (0 : Matrix Empty I R)).mutate k).toRows₁ := by
  ext i j
  simp [Matrix.toRows₁, Matrix.mutate]

/-- A rational matrix with a half-integer entry: two exchangeable rows and one further row. -/
def bHalf : Matrix (Fin 2 ⊕ Fin 1) (Fin 2) ℚ :=
  Matrix.fromRows !![0, 1 / 2; -3, 0] !![1 / 2, 1 / 3]

/-- Value: mutating `bHalf` in direction `0` negates the row and the column `0`, and the
remaining entry `1/3` of the last row becomes `1/3 + (|1/2| · 1/2 + 1/2 · |1/2|) / 2 = 7/12`. -/
theorem bHalf_mutate :
    bHalf.mutate 0 = Matrix.fromRows !![0, -1 / 2; 3, 0] !![-1 / 2, 7 / 12] := by
  ext (i | i) j <;> fin_cases i <;> fin_cases j <;>
    simp [bHalf, Matrix.mutate] <;> norm_num

/-- Mutations in two different directions need not commute: on the linear `A₃` matrix the
entry in row `0` and column `2` distinguishes the two orders. -/
theorem mutate_A3_not_comm : (bA3.mutate 1).mutate 0 ≠ (bA3.mutate 0).mutate 1 := by
  intro h
  have h1 := congrFun (congrFun h (.inl 0)) 2
  revert h1
  decide

/-- The toy mutation `n → n + 1` on `ℕ`. -/
abbrev pentagonStep : ℕ → ℕ → Prop := fun a b => b = a + 1

/-- The toy relabelling `n ~ n'` iff `n ≡ n' (mod 5)`. -/
abbrev pentagonRelabel : ℕ → ℕ → Prop := fun a b => a % 5 = b % 5

/-- The toy exchange graph. -/
abbrev pentagon : SimpleGraph (ExchangeGraphVertex pentagonStep pentagonRelabel 0) :=
  exchangeGraph pentagonStep pentagonRelabel 0

/-- `n` as an element of the mutation class of `0`. -/
def pt (n : ℕ) : {t // Relation.ReflTransGen pentagonStep 0 t} :=
  ⟨n, Nat.rec (motive := fun n => Relation.ReflTransGen pentagonStep 0 n)
    Relation.ReflTransGen.refl (fun _ ih => ih.tail rfl) n⟩

/-- The vertex of `n`. -/
def pv (n : ℕ) : ExchangeGraphVertex pentagonStep pentagonRelabel 0 := Quot.mk _ (pt n)

/-- The residue mod 5 of a vertex. -/
def pres : ExchangeGraphVertex pentagonStep pentagonRelabel 0 → ℕ :=
  Quot.lift (fun t => t.1 % 5) fun _ _ h => h

/-- Characterisation: a mutation gives the edge `0 — 1`, and the relabelling `5 ~ 0` closes the
cycle with the edge `4 — 0`. -/
theorem pentagon_adj : pentagon.Adj (pv 0) (pv 1) ∧ pentagon.Adj (pv 4) (pv 0) := by
  simp only [pentagon, exchangeGraph, SimpleGraph.fromRel_adj]
  exact ⟨⟨fun h => absurd (congrArg pres h) (by decide), Or.inl ⟨pt 0, pt 1, rfl, rfl, rfl⟩⟩,
    ⟨fun h => absurd (congrArg pres h) (by decide),
      Or.inl ⟨pt 4, pt 5, rfl, Quot.sound rfl, rfl⟩⟩⟩

/-- Non-instance: `0` and `2` are mutation-equivalent but are not joined by an edge, since edges
are single mutations and not mutation sequences. -/
theorem pentagon_not_adj : ¬ pentagon.Adj (pv 0) (pv 2) := by
  simp only [pentagon, exchangeGraph, SimpleGraph.fromRel_adj]
  rintro ⟨-, ⟨p, q, hp, hq, hpq⟩ | ⟨p, q, hp, hq, hpq⟩⟩
  · have h1 := congrArg pres hp
    have h2 := congrArg pres hq
    change p.1 % 5 = 0 % 5 at h1
    change q.1 % 5 = 2 % 5 at h2
    change q.1 = p.1 + 1 at hpq
    omega
  · have h1 := congrArg pres hp
    have h2 := congrArg pres hq
    change p.1 % 5 = 2 % 5 at h1
    change q.1 % 5 = 0 % 5 at h2
    change q.1 = p.1 + 1 at hpq
    omega

/-- The exchange matrix of type `A₂` with principal coefficients, `B̃ = (B; I₂)` with
`B = (0 1; -1 0)`: the `4 × 2` integer matrix with exchangeable rows `Fin 2` first and the frozen
(coefficient) rows `Fin 2` after. -/
def bA2 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℤ := Matrix.fromRows !![0, 1; -1, 0] 1

/-- Test (Proposition 2.3 (1), (3) and the principal-coefficient computation): mutating `B̃` in
direction `1` gives the principal part `(0 -1; 1 0)` and the coefficient rows `(-1 1; 0 1)`. -/
theorem bA2_mutate : bA2.mutate 0 = Matrix.fromRows !![0, -1; 1, 0] !![-1, 1; 0, 1] := by
  ext (i | i) j <;> fin_cases i <;> fin_cases j <;> decide

/-- The two forms of the bracket of matrix mutation agree on integers: the difference of the
products of the positive and of the negative parts is half of `|a| b + a |b|`. -/
theorem max_mul_max_sub_eq_ediv (a b : ℤ) :
    max a 0 * max b 0 - max (-a) 0 * max (-b) 0 = (|a| * b + a * |b|) / 2 := by
  have key : |a| * b + a * |b| = 2 * (max a 0 * max b 0 - max (-a) 0 * max (-b) 0) := by
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
      simp [abs_of_nonneg, abs_of_nonpos, ha, hb] <;> ring
  rw [key, Int.mul_ediv_cancel_left _ two_ne_zero]

/-- Link with the matrix mutation of exchange matrices whose columns are labelled by some of the
row labels: on integer matrices `Matrix.mutate` is `Cluster.matrixMutation` for the inclusion of
the column labels among the row labels. -/
theorem mutate_eq_matrixMutation {I I' : Type*} [DecidableEq I] [DecidableEq I']
    (B : Matrix (I ⊕ I') I ℤ) (k : I) : B.mutate k = Cluster.matrixMutation Sum.inl B k := by
  ext i j
  unfold Matrix.mutate Cluster.matrixMutation
  rw [Matrix.of_apply, Matrix.of_apply]
  refine if_congr Iff.rfl rfl ?_
  rw [add_sub_assoc, max_mul_max_sub_eq_ediv]

end ClusterAlgebra.BasicSanity
