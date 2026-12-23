import Canon.RingTheory.ClusterAlgebra.MatrixType
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace RankTwoProcedure

open ClusterAlgebra

/-- Every sequence satisfying `IsRankTwoXRecursion` is the one that the inductive procedure of
(59) produces from its own `x₁, x₂`: it equals
`rankTwoXSequence b c x₁ x₂` at every `m`.
Catalogue: qt-def-rank-two-cluster-algebra-recursion. -/
theorem isRankTwoXRecursion_eq_rankTwoXSequence {F : Type*} [Field F] (b c : ℕ) (x : ℤ → F)
    (h : IsRankTwoXRecursion b c x) : ∀ m, x m = rankTwoXSequence b c (x 1) (x 2) m := by
  obtain ⟨hn, hr⟩ := h
  have fwd : ∀ n : ℕ, rankTwoXAux b c (x 1) (x 2) n = (x ((n : ℤ) + 1), x ((n : ℤ) + 2)) := by
    intro n
    induction n with
    | zero => simp [rankTwoXAux]
    | succ n ih =>
      have hev : (if Even ((n : ℤ) + 2) then b else c) = if n % 2 = 0 then b else c := by
        by_cases hn2 : n % 2 = 0
        · rw [if_pos hn2, if_pos]; rw [Int.even_iff]; omega
        · rw [if_neg hn2, if_neg]; rw [Int.even_iff]; omega
      have e := hr ((n : ℤ) + 2)
      rw [show (n : ℤ) + 2 - 1 = n + 1 by ring, show (n : ℤ) + 2 + 1 = n + 1 + 2 by ring,
        hev] at e
      simp only [rankTwoXAux, ih]
      push_cast
      refine Prod.ext ?_ ?_
      · show x ((n : ℤ) + 2) = x ((n : ℤ) + 1 + 1)
        exact congrArg x (by ring)
      · show (1 + x ((n : ℤ) + 2)) ^ (if n % 2 = 0 then b else c) / x ((n : ℤ) + 1) =
          x ((n : ℤ) + 1 + 2)
        rw [eq_comm, eq_div_iff (hn _), mul_comm]
        exact e
  have bwd : ∀ n : ℕ, rankTwoXAux c b (x 2) (x 1) n = (x (2 - (n : ℤ)), x (1 - (n : ℤ))) := by
    intro n
    induction n with
    | zero => simp [rankTwoXAux]
    | succ n ih =>
      have hev : (if Even (1 - (n : ℤ)) then b else c) = if n % 2 = 0 then c else b := by
        by_cases hn2 : n % 2 = 0
        · rw [if_pos hn2, if_neg]; rw [Int.even_iff]; omega
        · rw [if_neg hn2, if_pos]; rw [Int.even_iff]; omega
      have e := hr (1 - (n : ℤ))
      rw [show 1 - (n : ℤ) - 1 = 1 - (n + 1) by ring, show 1 - (n : ℤ) + 1 = 2 - n by ring,
        hev] at e
      simp only [rankTwoXAux, ih]
      push_cast
      refine Prod.ext ?_ ?_
      · show x (1 - (n : ℤ)) = x (2 - ((n : ℤ) + 1))
        exact congrArg x (by ring)
      · show (1 + x (1 - (n : ℤ))) ^ (if n % 2 = 0 then c else b) / x (2 - (n : ℤ)) =
          x (1 - ((n : ℤ) + 1))
        rw [eq_comm, eq_div_iff (hn _)]
        exact e
  intro m
  unfold rankTwoXSequence
  split_ifs with hm
  · rw [fwd]
    show x m = x (((m - 1).toNat : ℤ) + 1)
    rw [Int.toNat_of_nonneg (by omega)]
    ring_nf
  · rw [bwd]
    show x m = x (2 - ((2 - m).toNat : ℤ))
    rw [Int.toNat_of_nonneg (by omega)]
    ring_nf

/-- Over `ℚ`, `b = c = 1`: the `5`-periodic sequence `1, -1, 0, -1, -2` (at `m ≡ 1, …, 5`) has
`x₁, x₂ ∈ ℚ*` and satisfies every relation of the source, but it has the
zero term `x₃`, so it fails `IsRankTwoXRecursion`; and it is not the procedure's output: there
`x₅ = (1 + x₄) / x₃` is a division by `0`, which `rankTwoXSequence` reads as `0`, while the
sequence has `x₅ = -2`.
Catalogue: qt-def-rank-two-cluster-algebra-recursion. -/
theorem rankTwo_relations_zero_term : ∀ x : ℤ → ℚ,
    (∀ m, x m = if m % 5 = 1 then 1 else if m % 5 = 2 then -1 else if m % 5 = 3 then 0
      else if m % 5 = 4 then -1 else -2) →
    (x 1 ≠ 0 ∧ x 2 ≠ 0 ∧ ∀ m, x (m - 1) * x (m + 1) = (1 + x m) ^ (if Even m then 1 else 1)) ∧
      ¬ IsRankTwoXRecursion 1 1 x ∧ rankTwoXSequence 1 1 (x 1) (x 2) 5 ≠ x 5 := by
  intro x hx
  have h1 : x 1 = 1 := by rw [hx]; norm_num
  have h2 : x 2 = -1 := by rw [hx]; norm_num
  have h3 : x 3 = 0 := by rw [hx]; norm_num
  have h5 : x 5 = -2 := by rw [hx]; norm_num
  refine ⟨⟨by rw [h1]; norm_num, by rw [h2]; norm_num, fun m => ?_⟩,
    fun h => h.1 3 h3, ?_⟩
  · rw [hx (m - 1), hx (m + 1), hx m, ite_self, pow_one]
    have e1 : (m - 1) % 5 = (m % 5 + 4) % 5 := by omega
    have e2 : (m + 1) % 5 = (m % 5 + 1) % 5 := by omega
    rw [e1, e2]
    rcases (by omega : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4)
      with h | h | h | h | h <;> simp only [h] <;> norm_num
  · rw [h1, h2, h5]
    have e : rankTwoXSequence 1 1 (1 : ℚ) (-1) 5 = 0 := by
      norm_num [rankTwoXSequence]
      rw [show Int.toNat 4 = 4 from rfl]
      norm_num [rankTwoXAux]
    rw [e]
    norm_num

end RankTwoProcedure
