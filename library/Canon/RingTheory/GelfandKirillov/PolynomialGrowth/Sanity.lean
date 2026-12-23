import Canon.RingTheory.GelfandKirillov.PolynomialGrowth
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Countable.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Polynomial.Basic

open Polynomial Filter Topology

namespace PolynomialGrowthSanity

variable (k : Type) [Field k]

/-- The polynomials of degree `≤ m` form a finite-dimensional space. -/
theorem finite_degreeLE (m : ℕ) : Module.Finite k (degreeLE k (m : WithBot ℕ)) := by
  rw [← degreeLT_succ_eq_degreeLE]
  exact Module.Finite.equiv (degreeLTEquiv k (m + 1)).symm

/-- The polynomials of degree `≤ m` form a space of dimension `m + 1`. -/
theorem finrank_degreeLE (m : ℕ) :
    Module.finrank k (degreeLE k (m : WithBot ℕ)) = m + 1 := by
  rw [← degreeLT_succ_eq_degreeLE, (degreeLTEquiv k (m + 1)).finrank_eq, Module.finrank_fin_fun]

/-- A polynomial with natural coefficients is eventually beaten by `2ⁿ`. -/
theorem exists_eval_lt_two_pow (P : ℕ[X]) : ∃ n : ℕ, P.eval n < 2 ^ n := by
  have h : Tendsto (fun n : ℕ => ((P.eval n : ℕ) : ℝ) / 2 ^ n) atTop (𝓝 0) := by
    have e : (fun n : ℕ => ((P.eval n : ℕ) : ℝ) / 2 ^ n) = fun n : ℕ =>
        ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i : ℝ) * ((n : ℝ) ^ i / 2 ^ n) := by
      funext n
      rw [eval_eq_sum_range, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      ring
    rw [e]
    have := tendsto_finsetSum (Finset.range (P.natDegree + 1)) fun i _ =>
      (tendsto_pow_const_div_const_pow_of_one_lt i one_lt_two).const_mul (P.coeff i : ℝ)
    simpa using this
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds zero_lt_one)).exists
  refine ⟨n, ?_⟩
  rw [div_lt_one (by positivity)] at hn
  exact_mod_cast hn

/-- Agreement: the degree filtration `Rₙ = {p : deg p ≤ n}` of `k[X]` exhibits polynomial
growth, with `dim Rₙ = n + 1`. -/
theorem isPolynomialGrowthFiltration_degreeLE :
    IsPolynomialGrowthFiltration k fun n : ℕ => degreeLE k (n : WithBot ℕ) where
  isAlgebraFiltration :=
    { le_succ := fun i => degreeLE_mono (by exact_mod_cast Nat.le_succ i)
      exhaustive := fun p => ⟨p.natDegree, mem_degreeLE.2 degree_le_natDegree⟩
      mul_le := fun i j => Submodule.mul_le.2 fun p hp q hq => mem_degreeLE.2 <|
        (degree_mul_le p q).trans <| by
          have := add_le_add (mem_degreeLE.1 hp) (mem_degreeLE.1 hq)
          exact_mod_cast this }
  one_mem := mem_degreeLE.2 degree_one_le
  finite := fun n => finite_degreeLE k n
  growth := ⟨X + 1, fun n => by simp [finrank_degreeLE]⟩

/-- Non-instance: the constant filtration `Rₙ = k[X]` is increasing, exhaustive, multiplicative
and contains `k`, but its pieces are infinite-dimensional, so it does not exhibit polynomial
growth (although `Module.finrank` of each piece is `0`). -/
theorem not_isPolynomialGrowthFiltration_top :
    ¬ IsPolynomialGrowthFiltration k fun _ : ℕ => (⊤ : Submodule k k[X]) := by
  intro h
  have : Module.Finite k (⊤ : Submodule k k[X]) := h.finite 0
  exact Polynomial.not_finite (R := k) (Module.Finite.equiv Submodule.topEquiv)

/-- Non-instance: the filtration `Rₙ = {p : deg p < 2ⁿ}` of `k[X]` satisfies every standing
assumption (finite-dimensional pieces, `k ⊂ R₀`, `Rᵢ Rⱼ ⊂ Rᵢ₊ⱼ`) but `dim Rₙ = 2ⁿ` is not
bounded by a polynomial. -/
theorem not_isPolynomialGrowthFiltration_exponential :
    ¬ IsPolynomialGrowthFiltration k fun n : ℕ => degreeLE k ((2 ^ n - 1 : ℕ) : WithBot ℕ) := by
  intro h
  obtain ⟨P, hP⟩ := h.growth
  obtain ⟨n, hn⟩ := exists_eval_lt_two_pow P
  have h1 := hP n
  simp only [finrank_degreeLE, Nat.sub_add_cancel Nat.one_le_two_pow] at h1
  omega

/-- Non-instance: the filtration `Rₙ = {p : deg p < n}` of `k[X]` is increasing, exhaustive and
multiplicative, with finite-dimensional pieces of dimension `n`, but `R₀ = 0` does not contain
`k`. -/
theorem not_isPolynomialGrowthFiltration_degreeLT :
    ¬ IsPolynomialGrowthFiltration k fun n : ℕ => degreeLT k n := by
  intro h
  have := mem_degreeLT.1 h.one_mem
  simp at this

/-- Agreement: the polynomial ring `k[X]` has polynomial growth, although it also carries an
admissible filtration of exponential growth. -/
theorem hasPolynomialGrowth_polynomial : Algebra.HasPolynomialGrowth k k[X] :=
  ⟨_, isPolynomialGrowthFiltration_degreeLE k⟩

/-- Degenerate case: every finite-dimensional `k`-algebra has polynomial growth, including the
zero algebra; the constant filtration `Rₙ = R` has `dim Rₙ = dim R`. -/
theorem hasPolynomialGrowth_of_finite (R : Type) [Ring R] [Algebra k R] [Module.Finite k R] :
    Algebra.HasPolynomialGrowth k R :=
  ⟨fun _ => ⊤,
    { isAlgebraFiltration :=
        { le_succ := fun _ => le_rfl
          exhaustive := fun _ => ⟨0, Submodule.mem_top⟩
          mul_le := fun _ _ => le_top }
      one_mem := Submodule.mem_top
      finite := fun _ => Module.Finite.equiv Submodule.topEquiv.symm
      growth := ⟨C (Module.finrank k R), fun n => by simp [finrank_top]⟩ }⟩

/-- Non-instance: the `𝔽₂`-algebra `ℕ → 𝔽₂` of all sequences does not have polynomial growth,
since an algebra of polynomial growth is a countable union of finite-dimensional subspaces while
`ℕ → 𝔽₂` is uncountable. -/
theorem not_hasPolynomialGrowth_sequences :
    ¬ Algebra.HasPolynomialGrowth (ZMod 2) (ℕ → ZMod 2) := by
  rintro ⟨F, hF⟩
  have hc : ∀ i, Countable (F i) := fun i => by
    have := hF.finite i
    have : Finite (F i) := Module.finite_of_finite (ZMod 2)
    infer_instance
  have hcount : Countable (ℕ → ZMod 2) :=
    Function.Surjective.countable (f := fun p : Σ i, F i => (p.2 : ℕ → ZMod 2)) fun x => by
      obtain ⟨i, hi⟩ := hF.isAlgebraFiltration.exhaustive x
      exact ⟨⟨i, ⟨x, hi⟩⟩, rfl⟩
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → ZMod 2)
  obtain ⟨m, hm⟩ := hg fun n => g n n + 1
  have := congrFun hm m
  simp at this

/-- Degenerate instance: the constant filtration `F n = ℚ` of the one-dimensional algebra
`R = ℚ` exhibits polynomial growth of degree `0`, with `dim F n = 1`. -/
theorem isPolynomialGrowthFiltration_top_rat :
    IsPolynomialGrowthFiltration ℚ fun _ : ℕ => (⊤ : Submodule ℚ ℚ) where
  isAlgebraFiltration :=
    { le_succ := fun _ => le_rfl
      exhaustive := fun _ => ⟨0, Submodule.mem_top⟩
      mul_le := fun _ _ => le_top }
  one_mem := Submodule.mem_top
  finite := fun _ => Module.Finite.equiv Submodule.topEquiv.symm
  growth := ⟨C (Module.finrank ℚ ℚ), fun n => by simp [finrank_top]⟩

/-- Genuine instance: the degree filtration `F n = {p | deg p ≤ n}` of `ℚ[X]` exhibits
polynomial growth, `dim F n = n + 1`; it is the source's filtration by products of at most `n`
generators for the one-generator algebra `ℚ[X]`. -/
theorem isPolynomialGrowthFiltration_degreeLE_rat :
    IsPolynomialGrowthFiltration ℚ fun n : ℕ => degreeLE ℚ (n : WithBot ℕ) :=
  isPolynomialGrowthFiltration_degreeLE ℚ

/-- The pieces of the degree filtration of `ℚ[X]` have unbounded dimension, so the
genuine instance is not the degenerate one. -/
theorem finrank_degreeLE_rat_unbounded (N : ℕ) :
    ∃ n : ℕ, N < Module.finrank ℚ (degreeLE ℚ (n : WithBot ℕ)) :=
  ⟨N, by rw [finrank_degreeLE]; omega⟩

/-- `X ∉ F 0`, so `F 0 ⊊ F 1` in the degree filtration of `ℚ[X]`. -/
theorem X_notMem_degreeLE_rat_zero : (X : ℚ[X]) ∉ degreeLE ℚ ((0 : ℕ) : WithBot ℕ) := by
  intro h
  rw [mem_degreeLE, degree_X] at h
  exact absurd (WithBot.coe_le_coe.1 (by exact_mod_cast h :
    ((1 : ℕ) : WithBot ℕ) ≤ ((0 : ℕ) : WithBot ℕ))) (by norm_num)

end PolynomialGrowthSanity
