/-
Tests for the fusion rules of the 2D2 subfactor.
-/
import Canon.FusionRules.SmallRank
import Canon.Lemmas.TopologicalTheories.Subfactor.TwoDTwo.Fusion
import Canon.Published3.Subfactor.TwoDTwoFusion
import Canon.Published3.Subfactor.TwoDTwoGraph
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the fusion rules of the 2D2 subfactor

* in every ring, two elements with the three relations multiply by the table;
* the table is associative with a unit, and every label has a dual;
* `T` and `S` generate Fibonacci rules; the table is not commutative;
* powers of the golden ratio are the dimensions, and `1 + TST` has the dimension `3 + √5`;
* tensoring with `1 + TST` counts the paths of length two in the principal graph with ten vertices.
-/

namespace Published3.TwoDTwoFusionSanity

open Published3.Subfactor

/-- In every ring, elements `t` and `s` with `t² = 1 + t`, `s² = 1 + s` and `tst = sts` have
products given by the table. -/
theorem mul_of_relations {A : Type*} [Ring A] {t s : A} (ht : t * t = 1 + t) (hs : s * s = 1 + s)
    (hts : t * s * t = s * t * s) (i j : Fin 6) :
    ![1, t, s, t * s, s * t, t * s * t] i * ![1, t, s, t * s, s * t, t * s * t] j =
      ∑ l, twoDTwoFusion i j l • ![1, t, s, t * s, s * t, t * s * t] l := by
  have ht' (x : A) : t * (t * x) = x + t * x := by rw [← mul_assoc, ht, add_mul, one_mul]
  have hs' (x : A) : s * (s * x) = x + s * x := by rw [← mul_assoc, hs, add_mul, one_mul]
  have hst : s * (t * s) = t * (s * t) := by rw [← mul_assoc, ← hts, mul_assoc]
  have hst' (x : A) : s * (t * (s * x)) = t * (s * (t * x)) := by
    rw [← mul_assoc t s x, ← mul_assoc s, hst, mul_assoc, mul_assoc]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_succ, twoDTwoFusion, mul_assoc, mul_add, two_mul, ht, hs, ht', hs', hst,
      hst'] <;>
    abel

/-- The table is associative. -/
theorem assoc : ∀ i j k m : Fin 6, ∑ l, twoDTwoFusion i j l * twoDTwoFusion l k m =
    ∑ l, twoDTwoFusion j k l * twoDTwoFusion i l m := by
  decide +kernel

/-- The label `0` is a unit. -/
theorem unit : ∀ i l : Fin 6, twoDTwoFusion 0 i l = (if l = i then 1 else 0) ∧
    twoDTwoFusion i 0 l = if l = i then 1 else 0 := by
  decide

/-- Every label has a dual: `TS` and `ST` are dual to each other and the others to themselves. -/
theorem dual : ∀ i j : Fin 6, twoDTwoFusion i j 0 = if j = ![0, 1, 2, 4, 3, 5] i then 1 else 0 := by
  decide

/-- The labels `1, T` and the labels `1, S` have the Fibonacci rules. -/
theorem fibonacci : ∀ i j l : Fin 2,
    twoDTwoFusion (![0, 1] i) (![0, 1] j) (![0, 1] l) = FusionRules.fibonacci i j l ∧
      twoDTwoFusion (![0, 2] i) (![0, 2] j) (![0, 2] l) = FusionRules.fibonacci i j l := by
  decide

/-- The rules are not commutative: `T` and `S` do not commute. -/
theorem not_comm : twoDTwoFusion 1 2 ≠ twoDTwoFusion 2 1 := by
  decide

/-- The dimensions `1, φ, φ, φ², φ², φ³` are multiplicative. -/
theorem dimension (i j : Fin 6) :
    Real.goldenRatio ^ (![0, 1, 1, 2, 2, 3] i : ℕ) * Real.goldenRatio ^ (![0, 1, 1, 2, 2, 3] j : ℕ) =
      ∑ l, (twoDTwoFusion i j l : ℝ) * Real.goldenRatio ^ (![0, 1, 1, 2, 2, 3] l : ℕ) := by
  have h := mul_of_relations (t := Real.goldenRatio) (s := Real.goldenRatio)
    (by rw [← sq, Real.goldenRatio_sq, add_comm]) (by rw [← sq, Real.goldenRatio_sq, add_comm]) rfl i j
  have e (φ : ℝ) (l : Fin 6) : ![1, φ, φ, φ * φ, φ * φ, φ * φ * φ] l =
      φ ^ (![0, 1, 1, 2, 2, 3] l : ℕ) := by
    fin_cases l <;> simp <;> ring
  simpa only [e, nsmul_eq_mul] using h

/-- The algebra `1 + TST` has the dimension `3 + √5`, the index of the subfactor. -/
theorem index : 1 + Real.goldenRatio ^ 3 = 3 + √5 := by
  have h := Real.goldenRatio_sq
  have h' : Real.goldenRatio * 2 = 1 + √5 := div_mul_cancel₀ _ two_ne_zero
  linear_combination (Real.goldenRatio + 1) * h + h'

/-- The product with `1 + TST` counts the paths of length two in the principal graph, whose vertices
`0, 5, 8, 7, 6, 2` of even distance are the objects `1, T, S, TS, ST, TST`. -/
theorem principal_graph : ∀ i j : Fin 6, twoDTwoFusion i 0 j + twoDTwoFusion i 5 j =
    ∑ w, twoDTwoGraph.adj (![0, 5, 8, 7, 6, 2] i) w * twoDTwoGraph.adj w (![0, 5, 8, 7, 6, 2] j) := by
  decide +kernel

/-- The products with `1 + TST` on the right are those of
`FarTopology.Subfactor.TwoDTwo.rightTable`, which lists the objects in the order
`1, TST, T, TS, ST, S`. -/
theorem rightTable : ∀ i j : Fin 6, twoDTwoFusion i 0 j + twoDTwoFusion i 5 j =
    FarTopology.Subfactor.TwoDTwo.rightTable (![0, 2, 5, 3, 4, 1] i) (![0, 2, 5, 3, 4, 1] j) := by
  decide

end Published3.TwoDTwoFusionSanity
