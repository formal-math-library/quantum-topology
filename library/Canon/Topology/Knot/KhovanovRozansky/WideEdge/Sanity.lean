import Canon.Topology.Knot.KhovanovRozansky.WideEdge
import Canon.Algebra.Homology.MatrixFactorization.Basic.Sanity
import Canon.KhovanovRozansky.Resolution
import Canon.Lemmas.KhovanovRozansky.Degree
import Canon.Lemmas.KhovanovRozansky.FourEdgesGraph
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic

/-!
# Tests for the potential and the quotients of a wide edge of a graph

* Every wide edge of a marked graph has two different edges leaving it and two different edges
  entering it.  Once these are named `1`, `2` and `3`, `4`, in either order, the potential is the
  potential of a crossing with these four marks and the quotients are the polynomials
  `KhovanovRozansky.wideEdgeU₁`, `KhovanovRozansky.wideEdgeU₂` of the matrices of a resolution.
* The potential is homogeneous of degree `2 n + 2` and the quotients of the degrees `2 n` and
  `2 n - 2`.  They write the potential through `x₁ + x₂ - x₃ - x₄` and `x₁ x₂ - x₃ x₄`, satisfy
  their two defining equations, with `g` given by the series of the source, and are determined
  by them where the divisors are not zero.
* The values for `n = 1` and `n = 2` at every wide edge, and on the graph of one wide edge with
  four edges to the boundary: there the potential is not zero and another pair also writes it
  through the two generators.
-/

namespace KhovanovRozansky

open MvPolynomial MatrixFactorization DiscCurves

/-! ### The polynomials of four variables -/

/-- The value `g(s, p)` of the polynomial `g` with `g(x + y, x y) = xⁿ⁺¹ + yⁿ⁺¹`, for `n = 1`:
`s² - 2 p`. -/
theorem powerSumPoly_one {A : Type*} [CommRing A] (s p : A) :
    powerSumPoly 1 s p = s ^ 2 - 2 * p := by
  show (Polynomial.dickson 1 p 2).eval s = s ^ 2 - 2 * p
  rw [Polynomial.dickson_two]
  simp
  ring

/-- The value `g(s, p)` for `n = 2`: `s³ - 3 s p`. -/
theorem powerSumPoly_two_eq {A : Type*} [CommRing A] (s p : A) :
    powerSumPoly 2 s p = s ^ 3 - 3 * s * p := by
  have h : Polynomial.dickson 1 p 3
      = Polynomial.X * Polynomial.dickson 1 p 2 - Polynomial.C p * Polynomial.dickson 1 p 1 :=
    Polynomial.dickson_add_two 1 p 1
  show (Polynomial.dickson 1 p 3).eval s = s ^ 3 - 3 * s * p
  rw [h, Polynomial.dickson_two, Polynomial.dickson_one]
  simp
  ring

/-- For four variables the divisor `x₀ + x₁ - x₂ - x₃` is not zero. -/
theorem X_add_X_sub_X_sub_X_ne_zero :
    (X 0 + X 1 - (X 2 + X 3) : MvPolynomial (Fin 4) ℚ) ≠ 0 := by
  intro h
  have h1 := congrArg (eval ![(1 : ℚ), 0, 0, 0]) h
  simp at h1

/-- For four variables the divisor `x₀ x₁ - x₂ x₃` is not zero. -/
theorem X_mul_X_sub_X_mul_X_ne_zero :
    (X 0 * X 1 - X 2 * X 3 : MvPolynomial (Fin 4) ℚ) ≠ 0 := by
  intro h
  have h1 := congrArg (eval ![(1 : ℚ), 1, 0, 0]) h
  simp at h1

/-- For `n = 1`, the case of `sl(2)`: `u₁ = x₁ + x₂ + x₃ + x₄` and `u₂ = -2`. -/
theorem wideEdgeU_one {A : Type*} [CommRing A] [Algebra ℚ A] (x₁ x₂ x₃ x₄ : A) :
    wideEdgeU₁ 1 x₁ x₂ x₃ x₄ = x₁ + x₂ + x₃ + x₄ ∧ wideEdgeU₂ 1 x₁ x₂ x₃ x₄ = -2 := by
  have h1 : wideEdgeU₁ 1 (X 0 : MvPolynomial (Fin 4) ℚ) (X 1) (X 2) (X 3)
      = X 0 + X 1 + X 2 + X 3 := by
    refine mul_right_cancel₀ X_add_X_sub_X_sub_X_ne_zero ?_
    rw [wideEdgeU₁_mul, powerSumPoly_one, powerSumPoly_one]
    ring
  have h2 : wideEdgeU₂ 1 (X 0 : MvPolynomial (Fin 4) ℚ) (X 1) (X 2) (X 3) = -2 := by
    refine mul_right_cancel₀ X_mul_X_sub_X_mul_X_ne_zero ?_
    rw [wideEdgeU₂_mul, powerSumPoly_one, powerSumPoly_one]
    ring
  have e1 := map_wideEdgeU₁ (aeval (R := ℚ) ![x₁, x₂, x₃, x₄]).toRingHom 1 (X 0) (X 1) (X 2) (X 3)
  have e2 := map_wideEdgeU₂ (aeval (R := ℚ) ![x₁, x₂, x₃, x₄]).toRingHom 1 (X 0) (X 1) (X 2) (X 3)
  rw [h1] at e1
  rw [h2] at e2
  simp [map_ofNat] at e1 e2
  exact ⟨e1.symm, e2.symm⟩

/-- For `n = 2`, the case of `sl(3)`:
`u₁ = (x₁ + x₂)² + (x₁ + x₂)(x₃ + x₄) + (x₃ + x₄)² - 3 x₁ x₂` and `u₂ = -3 (x₃ + x₄)`. The
second one contains the entering edges only: the two ends of the wide edge do not enter alike. -/
theorem wideEdgeU_two {A : Type*} [CommRing A] [Algebra ℚ A] (x₁ x₂ x₃ x₄ : A) :
    wideEdgeU₁ 2 x₁ x₂ x₃ x₄
        = (x₁ + x₂) ^ 2 + (x₁ + x₂) * (x₃ + x₄) + (x₃ + x₄) ^ 2 - 3 * (x₁ * x₂) ∧
      wideEdgeU₂ 2 x₁ x₂ x₃ x₄ = -3 * (x₃ + x₄) := by
  have h1 : wideEdgeU₁ 2 (X 0 : MvPolynomial (Fin 4) ℚ) (X 1) (X 2) (X 3)
      = (X 0 + X 1) ^ 2 + (X 0 + X 1) * (X 2 + X 3) + (X 2 + X 3) ^ 2 - 3 * (X 0 * X 1) := by
    refine mul_right_cancel₀ X_add_X_sub_X_sub_X_ne_zero ?_
    rw [wideEdgeU₁_mul, powerSumPoly_two_eq, powerSumPoly_two_eq]
    ring
  have h2 : wideEdgeU₂ 2 (X 0 : MvPolynomial (Fin 4) ℚ) (X 1) (X 2) (X 3)
      = -3 * (X 2 + X 3) := by
    refine mul_right_cancel₀ X_mul_X_sub_X_mul_X_ne_zero ?_
    rw [wideEdgeU₂_mul, powerSumPoly_two_eq, powerSumPoly_two_eq]
    ring
  have e1 := map_wideEdgeU₁ (aeval (R := ℚ) ![x₁, x₂, x₃, x₄]).toRingHom 2 (X 0) (X 1) (X 2) (X 3)
  have e2 := map_wideEdgeU₂ (aeval (R := ℚ) ![x₁, x₂, x₃, x₄]).toRingHom 2 (X 0) (X 1) (X 2) (X 3)
  rw [h1] at e1
  rw [h2] at e2
  simp [map_ofNat] at e1 e2
  exact ⟨e1.symm, by rw [← e2]; ring⟩

/-! ### The series of the source for the polynomial `g` -/

/-- The recurrence `D_{m+2} = x D_{m+1} - a D_m` of the Dickson polynomials holds for the sums of
the terms `c(m, i) (-a)ⁱ x^(m - 2 i)`, for integers `c(m, i)` that are `1` for `i = 0`, vanish for
`m < 2 i` and satisfy the rule `c(m + 2, i + 1) = c(m + 1, i + 1) + c(m, i)`. -/
theorem sum_dickson_terms_add_two {A : Type*} [CommRing A] (a x : A) (c : ℕ → ℕ → ℤ) (m : ℕ)
    (c0 : ∀ k, 1 ≤ k → c k 0 = 1) (ctop : ∀ k i, k < 2 * i → c k i = 0)
    (crec : ∀ i, c (m + 2) (i + 1) = c (m + 1) (i + 1) + c m i) :
    ∑ i ∈ Finset.range (m + 3), (c (m + 2) i : A) * ((-a) ^ i * x ^ (m + 2 - 2 * i))
      = x * ∑ i ∈ Finset.range (m + 2), (c (m + 1) i : A) * ((-a) ^ i * x ^ (m + 1 - 2 * i))
        - a * ∑ i ∈ Finset.range (m + 1), (c m i : A) * ((-a) ^ i * x ^ (m - 2 * i)) := by
  rw [Finset.sum_range_succ' _ (m + 2), Finset.sum_range_succ _ (m + 1),
    Finset.sum_range_succ' _ (m + 1), mul_add x, Finset.mul_sum, Finset.mul_sum,
    ctop (m + 2) (m + 1 + 1) (by omega), c0 (m + 2) (by omega), c0 (m + 1) (by omega)]
  simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, add_zero, pow_zero, mul_zero,
    Nat.sub_zero]
  rw [add_sub_right_comm, ← Finset.sum_sub_distrib, pow_succ' x (m + 1)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [crec i]
  have e1 : m + 2 - 2 * (i + 1) = m - 2 * i := by omega
  rcases Nat.lt_or_ge (2 * i) m with h | h
  · have e2 : m - 2 * i = (m + 1 - 2 * (i + 1)) + 1 := by omega
    rw [e1, e2]
    push_cast
    ring
  · rw [ctop (m + 1) (i + 1) (by omega), e1]
    push_cast
    ring

/-- Value. The Dickson polynomial of the first kind of degree `m ≥ 1` with parameter `a` has at
`x` the value `∑_{i ≤ m} (2 C(m - i, i) - C(m - i - 1, i)) (-a)ⁱ x^(m - 2 i)`, where the terms
with `m < 2 i` vanish. -/
theorem dickson_eval_eq_sum {A : Type*} [CommRing A] (a x : A) (m : ℕ) (hm : 1 ≤ m) :
    (Polynomial.dickson 1 a m).eval x = ∑ i ∈ Finset.range (m + 1),
      ((2 * (m - i).choose i - (m - i - 1).choose i : ℤ) : A) * ((-a) ^ i * x ^ (m - 2 * i)) := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ → ℤ,
      ∀ k i, c k i = 2 * (k - i).choose i - (k - i - 1).choose i := ⟨_, fun _ _ => rfl⟩
  have c0 : ∀ k, 1 ≤ k → c k 0 = 1 := by
    intro k _
    rw [hc]
    simp
  have ctop : ∀ k i, k < 2 * i → c k i = 0 := by
    intro k i h
    rw [hc, Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
    simp
  have crec : ∀ k i, 1 ≤ k → c (k + 2) (i + 1) = c (k + 1) (i + 1) + c k i := by
    intro k i hk
    rcases lt_or_ge i k with h | h
    · obtain ⟨j, rfl⟩ : ∃ j, k = i + j + 1 := ⟨k - i - 1, by omega⟩
      rw [hc, hc, hc]
      have e1 : i + j + 1 + 2 - (i + 1) = j + 1 + 1 := by omega
      have e2 : i + j + 1 + 1 - (i + 1) = j + 1 := by omega
      have e3 : i + j + 1 - i = j + 1 := by omega
      rw [e1, e2, e3]
      simp only [Nat.add_sub_cancel]
      rw [Nat.choose_succ_succ' (j + 1) i, Nat.choose_succ_succ' j i]
      push_cast
      ring
    · rw [ctop (k + 2) (i + 1) (by omega), ctop (k + 1) (i + 1) (by omega), ctop k i (by omega)]
      rfl
  have main : ∀ k,
      ((Polynomial.dickson 1 a (k + 1)).eval x
          = ∑ i ∈ Finset.range (k + 2), (c (k + 1) i : A) * ((-a) ^ i * x ^ (k + 1 - 2 * i)))
        ∧ ((Polynomial.dickson 1 a (k + 2)).eval x
          = ∑ i ∈ Finset.range (k + 3), (c (k + 2) i : A) * ((-a) ^ i * x ^ (k + 2 - 2 * i))) := by
    intro k
    induction k with
    | zero =>
      constructor
      · simp [Finset.sum_range_succ, hc, Polynomial.dickson_one]
        norm_num
      · simp [Finset.sum_range_succ, hc]
        ring
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [sum_dickson_terms_add_two a x c (k + 1) c0 ctop (fun i => crec (k + 1) i (by omega)),
        ← ih.1, ← ih.2, Polynomial.dickson_add_two]
      simp
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h := (main k).1
  simp only [hc] at h
  exact h

/-- Value. The series of the source for the polynomial `g`: over a `ℚ`-algebra, the Dickson
polynomial of the first kind of degree `n + 1` with parameter `s₂` has at `s₁` the value
`s₁ⁿ⁺¹ + (n + 1) ∑_{1 ≤ i ≤ (n + 1) / 2} ((-1)ⁱ / i) C(n - i, i - 1) s₂ⁱ s₁^(n + 1 - 2 i)`. -/
theorem dickson_eval_eq_series {A : Type*} [CommRing A] [Algebra ℚ A] (n : ℕ) (s₁ s₂ : A) :
    (Polynomial.dickson 1 s₂ (n + 1)).eval s₁
      = s₁ ^ (n + 1) + (n + 1 : A) * ∑ i ∈ Finset.Icc 1 ((n + 1) / 2),
          algebraMap ℚ A ((-1) ^ i / i * (n - i).choose (i - 1))
            * (s₂ ^ i * s₁ ^ (n + 1 - 2 * i)) := by
  rw [dickson_eval_eq_sum s₂ s₁ (n + 1) (by omega)]
  have hsub : insert 0 (Finset.Icc 1 ((n + 1) / 2)) ⊆ Finset.range (n + 1 + 1) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_range] at hi ⊢
    omega
  rw [← Finset.sum_subset hsub, Finset.sum_insert (by simp), Finset.mul_sum]
  · congr 1
    · simp
    · refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      obtain ⟨N, rfl⟩ : ∃ N, n = N + (k + 1) := ⟨n - (k + 1), by omega⟩
      have e1 : N + (k + 1) + 1 - (k + 1) = N + 1 := by omega
      rw [e1]
      simp only [Nat.add_sub_cancel]
      have hq : ((2 * (N + 1).choose (k + 1) - N.choose (k + 1) : ℤ) : ℚ) * (-1) ^ (k + 1)
          = ((N + (k + 1) : ℕ) + 1 : ℚ) * ((-1) ^ (k + 1) / ((k + 1 : ℕ) : ℚ) * N.choose k) := by
        have hk : (k + 1 : ℚ) ≠ 0 := by positivity
        have ha : (N + 1 : ℚ) * N.choose k = (N + 1).choose (k + 1) * (k + 1 : ℚ) := by
          exact_mod_cast Nat.add_one_mul_choose_eq N k
        have hp : ((N + 1).choose (k + 1) : ℚ) = N.choose k + N.choose (k + 1) := by
          exact_mod_cast Nat.choose_succ_succ' N k
        have hc : (2 * (N + 1).choose (k + 1) - N.choose (k + 1) : ℚ)
            = (N + (k + 1) + 1) * N.choose k / (k + 1) := by
          rw [eq_div_iff hk]
          linear_combination (k + 1 : ℚ) * hp - ha
        push_cast
        rw [hc]
        ring
      calc ((2 * (N + 1).choose (k + 1) - N.choose (k + 1) : ℤ) : A)
            * ((-s₂) ^ (k + 1) * s₁ ^ (N + (k + 1) + 1 - 2 * (k + 1)))
          = algebraMap ℚ A (((2 * (N + 1).choose (k + 1) - N.choose (k + 1) : ℤ) : ℚ)
              * (-1) ^ (k + 1)) * (s₂ ^ (k + 1) * s₁ ^ (N + (k + 1) + 1 - 2 * (k + 1))) := by
            rw [map_mul, map_pow, map_neg, map_one, map_intCast, neg_pow s₂]
            ring
        _ = ((N + (k + 1) : ℕ) + 1 : A) * (algebraMap ℚ A ((-1) ^ (k + 1) / ((k + 1 : ℕ) : ℚ)
              * N.choose k) * (s₂ ^ (k + 1) * s₁ ^ (N + (k + 1) + 1 - 2 * (k + 1)))) := by
            rw [hq, map_mul, map_add, map_natCast, map_one]
            ring
  · intro i hi hni
    simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_range, not_or, not_and,
      not_le] at hi hni
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- Property. The series of the source has the defining property of `g`: at `s₁ = x + y` and
`s₂ = x y` its value is `xⁿ⁺¹ + yⁿ⁺¹`. -/
theorem powerSumSeries_add_mul {A : Type*} [CommRing A] [Algebra ℚ A] (n : ℕ) (x y : A) :
    (x + y) ^ (n + 1) + (n + 1 : A) * ∑ i ∈ Finset.Icc 1 ((n + 1) / 2),
        algebraMap ℚ A ((-1) ^ i / i * (n - i).choose (i - 1))
          * ((x * y) ^ i * (x + y) ^ (n + 1 - 2 * i))
      = x ^ (n + 1) + y ^ (n + 1) := by
  rw [← dickson_eval_eq_series, dickson_eval_add_mul]

/-! ### The edges at a wide edge -/

variable {a b c : ℕ}

/-- Two different edges leave a wide edge and two different edges enter it. -/
theorem exists_outgoingEdges_incomingEdges_eq (Γ : MarkedGraph a b c) (t : Fin a) :
    ∃ i₁ i₂ i₃ i₄, i₁ ≠ i₂ ∧ i₃ ≠ i₄ ∧
      Γ.outgoingEdges t = {i₁, i₂} ∧ Γ.incomingEdges t = {i₃, i₄} := by
  classical
  have ho : (Γ.outgoingEdges t).card = 2 := by
    rw [← Γ.ncard_out t, ← Set.ncard_coe_finset]
    simp [MarkedGraph.outgoingEdges]
  have hi : (Γ.incomingEdges t).card = 2 := by
    rw [← Γ.ncard_in t, ← Set.ncard_coe_finset]
    simp [MarkedGraph.incomingEdges]
  obtain ⟨i₁, i₂, h₁, h₂⟩ := Finset.card_eq_two.1 ho
  obtain ⟨i₃, i₄, h₃, h₄⟩ := Finset.card_eq_two.1 hi
  exact ⟨i₁, i₂, i₃, i₄, h₁, h₃, h₂, h₄⟩

section Labelled

variable {Γ : MarkedGraph a b c} {t : Fin a} {i₁ i₂ i₃ i₄ : Fin b} (h₁₂ : i₁ ≠ i₂) (h₃₄ : i₃ ≠ i₄)
  (ho : Γ.outgoingEdges t = {i₁, i₂}) (hi : Γ.incomingEdges t = {i₃, i₄})

include h₁₂ h₃₄ ho hi

/-- Value. With `1`, `2` leaving and `3`, `4` entering, the potential is
`x₁ⁿ⁺¹ + x₂ⁿ⁺¹ - x₃ⁿ⁺¹ - x₄ⁿ⁺¹`, the potential of a crossing with these four marks. -/
theorem wideEdgePotential_eq_crossingPotential (n : ℕ) :
    wideEdgePotential Γ n t = crossingPotential n i₁ i₂ i₃ i₄ := by
  unfold wideEdgePotential crossingPotential
  rw [ho, hi, Finset.sum_pair h₁₂, Finset.sum_pair h₃₄]
  ring

/-- Property. The quotients are the polynomials `u₁`, `u₂` that enter the matrices of the
resolution of a crossing with a wide edge and of the maps `χ₀`, `χ₁`, at the variables of the
four edges. -/
theorem wideEdgeQuotients_eq_wideEdgeU (n : ℕ) :
    wideEdgeQuotients Γ n t
      = (wideEdgeU₁ n (X i₁) (X i₂) (X i₃) (X i₄), wideEdgeU₂ n (X i₁) (X i₂) (X i₃) (X i₄)) := by
  unfold wideEdgeQuotients wideEdgeU₁ wideEdgeU₂
  rw [ho, hi, Finset.sum_pair h₁₂, Finset.sum_pair h₃₄, Finset.prod_pair h₁₂,
    Finset.prod_pair h₃₄]

/-- Value. For `n = 1`: `u₁ = x₁ + x₂ + x₃ + x₄` and `u₂ = -2`. -/
theorem wideEdgeQuotients_one :
    wideEdgeQuotients Γ 1 t = (X i₁ + X i₂ + X i₃ + X i₄, -2) := by
  rw [wideEdgeQuotients_eq_wideEdgeU h₁₂ h₃₄ ho hi, (wideEdgeU_one _ _ _ _).1,
    (wideEdgeU_one _ _ _ _).2]

/-- Value. For `n = 2`: `u₁ = (x₁ + x₂)² + (x₁ + x₂)(x₃ + x₄) + (x₃ + x₄)² - 3 x₁ x₂` and
`u₂ = -3 (x₃ + x₄)`. -/
theorem wideEdgeQuotients_two :
    wideEdgeQuotients Γ 2 t
      = ((X i₁ + X i₂) ^ 2 + (X i₁ + X i₂) * (X i₃ + X i₄) + (X i₃ + X i₄) ^ 2
          - 3 * (X i₁ * X i₂), -3 * (X i₃ + X i₄)) := by
  rw [wideEdgeQuotients_eq_wideEdgeU h₁₂ h₃₄ ho hi, (wideEdgeU_two _ _ _ _).1,
    (wideEdgeU_two _ _ _ _).2]

/-- Property. The quotients write the potential through the two generators:
`w_t = (x₁ + x₂ - x₃ - x₄) u₁ + (x₁ x₂ - x₃ x₄) u₂`. -/
theorem wideEdgePotential_eq (n : ℕ) :
    wideEdgePotential Γ n t
      = (X i₁ + X i₂ - X i₃ - X i₄) * (wideEdgeQuotients Γ n t).1
        + (X i₁ * X i₂ - X i₃ * X i₄) * (wideEdgeQuotients Γ n t).2 := by
  have h := wideEdge_potential n (X i₁ : MvPolynomial (Fin b) ℚ) (X i₂) (X i₃) (X i₄)
  rw [wideEdgeQuotients_eq_wideEdgeU h₁₂ h₃₄ ho hi,
    wideEdgePotential_eq_crossingPotential h₁₂ h₃₄ ho hi]
  unfold crossingPotential
  rw [← h]
  ring

/-- Property. The potential lies in the ideal generated by `x₁ + x₂ - x₃ - x₄` and
`x₁ x₂ - x₃ x₄`. -/
theorem wideEdgePotential_mem_span (n : ℕ) :
    wideEdgePotential Γ n t
      ∈ Ideal.span {(X i₁ + X i₂ - X i₃ - X i₄ : MvPolynomial (Fin b) ℚ),
          X i₁ * X i₂ - X i₃ * X i₄} := by
  rw [wideEdgePotential_eq h₁₂ h₃₄ ho hi, Ideal.mem_span_pair]
  exact ⟨(wideEdgeQuotients Γ n t).1, (wideEdgeQuotients Γ n t).2, by ring⟩

/-- Property. The defining equation of `u₁` with the series of the source for `g`: the product
of `u₁` with `x₁ + x₂ - x₃ - x₄` is `x₁ⁿ⁺¹ + x₂ⁿ⁺¹ - g(x₃ + x₄, x₁ x₂)`, where `g(s₁, s₂)` is
`s₁ⁿ⁺¹ + (n + 1) ∑_{1 ≤ i ≤ (n + 1) / 2} ((-1)ⁱ / i) C(n - i, i - 1) s₂ⁱ s₁^(n + 1 - 2 i)`. -/
theorem wideEdgeQuotients_fst_mul_series (n : ℕ) :
    (wideEdgeQuotients Γ n t).1 * (X i₁ + X i₂ - X i₃ - X i₄)
      = X i₁ ^ (n + 1) + X i₂ ^ (n + 1)
        - ((X i₃ + X i₄) ^ (n + 1)
          + (n + 1 : MvPolynomial (Fin b) ℚ) * ∑ i ∈ Finset.Icc 1 ((n + 1) / 2),
            C ((-1 : ℚ) ^ i / i * (n - i).choose (i - 1))
              * ((X i₁ * X i₂) ^ i * (X i₃ + X i₄) ^ (n + 1 - 2 * i))) := by
  have h := wideEdgeU₁_mul n (X i₁ : MvPolynomial (Fin b) ℚ) (X i₂) (X i₃) (X i₄)
  rw [powerSumPoly_add_mul] at h
  unfold powerSumPoly at h
  rw [dickson_eval_eq_series, MvPolynomial.algebraMap_eq] at h
  rw [wideEdgeQuotients_eq_wideEdgeU h₁₂ h₃₄ ho hi, ← h]
  ring

/-- Property. The defining equation of `u₂` with the series of the source for `g`: the product
of `u₂` with `x₁ x₂ - x₃ x₄` is `g(x₃ + x₄, x₁ x₂) - x₃ⁿ⁺¹ - x₄ⁿ⁺¹`. -/
theorem wideEdgeQuotients_snd_mul_series (n : ℕ) :
    (wideEdgeQuotients Γ n t).2 * (X i₁ * X i₂ - X i₃ * X i₄)
      = ((X i₃ + X i₄) ^ (n + 1)
          + (n + 1 : MvPolynomial (Fin b) ℚ) * ∑ i ∈ Finset.Icc 1 ((n + 1) / 2),
            C ((-1 : ℚ) ^ i / i * (n - i).choose (i - 1))
              * ((X i₁ * X i₂) ^ i * (X i₃ + X i₄) ^ (n + 1 - 2 * i)))
        - X i₃ ^ (n + 1) - X i₄ ^ (n + 1) := by
  have h := wideEdgeU₂_mul n (X i₁ : MvPolynomial (Fin b) ℚ) (X i₂) (X i₃) (X i₄)
  rw [powerSumPoly_add_mul] at h
  unfold powerSumPoly at h
  rw [dickson_eval_eq_series, MvPolynomial.algebraMap_eq] at h
  rw [wideEdgeQuotients_eq_wideEdgeU h₁₂ h₃₄ ho hi, h]
  ring

/-- Property. Where neither divisor is zero, as for four different edges, the pair is the only
one with the two defining equations. -/
theorem eq_wideEdgeQuotients (n : ℕ)
    (hne₁ : (X i₁ + X i₂ - X i₃ - X i₄ : MvPolynomial (Fin b) ℚ) ≠ 0)
    (hne₂ : (X i₁ * X i₂ - X i₃ * X i₄ : MvPolynomial (Fin b) ℚ) ≠ 0)
    (q : MvPolynomial (Fin b) ℚ × MvPolynomial (Fin b) ℚ)
    (h₁ : q.1 * (X i₁ + X i₂ - X i₃ - X i₄) = X i₁ ^ (n + 1) + X i₂ ^ (n + 1)
      - powerSumPoly n (X i₃ + X i₄) (X i₁ * X i₂))
    (h₂ : q.2 * (X i₁ * X i₂ - X i₃ * X i₄)
      = powerSumPoly n (X i₃ + X i₄) (X i₁ * X i₂) - X i₃ ^ (n + 1) - X i₄ ^ (n + 1)) :
    q = wideEdgeQuotients Γ n t := by
  have e1 := wideEdgeU₁_mul n (X i₁ : MvPolynomial (Fin b) ℚ) (X i₂) (X i₃) (X i₄)
  have e2 := wideEdgeU₂_mul n (X i₁ : MvPolynomial (Fin b) ℚ) (X i₂) (X i₃) (X i₄)
  rw [powerSumPoly_add_mul, ← sub_sub] at e1
  rw [powerSumPoly_add_mul, ← sub_sub] at e2
  rw [wideEdgeQuotients_eq_wideEdgeU h₁₂ h₃₄ ho hi]
  exact Prod.ext (mul_right_cancel₀ hne₁ (h₁.trans e1.symm))
    (mul_right_cancel₀ hne₂ (h₂.trans e2.symm))

/-- Property. With every variable of degree `2`, the first quotient is homogeneous of degree
`2 n` and the second of degree `2 n - 2`. -/
theorem hasDegree_wideEdgeQuotients (n : ℕ) :
    HasDegree (wideEdgeQuotients Γ n t).1 (2 * n)
      ∧ HasDegree (wideEdgeQuotients Γ n t).2 (2 * n - 2) := by
  rw [wideEdgeQuotients_eq_wideEdgeU h₁₂ h₃₄ ho hi]
  exact ⟨hasDegree_wideEdgeU₁ n i₁ i₂ i₃ i₄, hasDegree_wideEdgeU₂ n i₁ i₂ i₃ i₄⟩

end Labelled

/-- Property. With every variable of degree `2`, the potential is homogeneous of degree
`2 n + 2`. -/
theorem wideEdgePotential_isWeightedHomogeneous (Γ : MarkedGraph a b c) (n : ℕ) (t : Fin a) :
    IsWeightedHomogeneous (fun _ : Fin b => 2) (wideEdgePotential Γ n t) (2 * n + 2) := by
  have h : ∀ i : Fin b,
      IsWeightedHomogeneous (fun _ : Fin b => 2) (X i ^ (n + 1) : MvPolynomial (Fin b) ℚ)
        (2 * n + 2) := by
    intro i
    have h1 := (isWeightedHomogeneous_X ℚ (fun _ : Fin b => 2) i).pow (n + 1)
    convert h1 using 1
    simp
    ring
  exact (IsWeightedHomogeneous.sum _ _ _ fun i _ => h i).sub
    (IsWeightedHomogeneous.sum _ _ _ fun i _ => h i)

/-! ### One wide edge with four edges to the boundary -/

/-- Example. There is a marked graph of one wide edge with four edges to the boundary, two
leaving it and two entering it. -/
theorem exists_fourEdges_graph :
    ∃ Γ : MarkedGraph 1 4 0, Γ.wide = (fun _ => axis) ∧ Γ.edge = fourEdges :=
  exists_markedGraph_fourEdges

/-- The edges `0`, `1` of that graph leave its wide edge and the edges `2`, `3` enter it. -/
theorem outgoingEdges_incomingEdges_fourEdges {Γ : MarkedGraph 1 4 0}
    (hw : Γ.wide = fun _ => axis) (he : Γ.edge = fourEdges) :
    Γ.outgoingEdges 0 = {0, 1} ∧ Γ.incomingEdges 0 = {2, 3} := by
  constructor
  · ext i
    have h := Set.ext_iff.1 setOf_fourEdges_zero_eq i
    simp [MarkedGraph.outgoingEdges, hw, he] at h ⊢
    exact h
  · ext i
    have h := Set.ext_iff.1 setOf_fourEdges_one_eq i
    simp [MarkedGraph.incomingEdges, hw, he] at h ⊢
    exact h

/-- Value. On that graph and for `n = 1` the potential is `x₀² + x₁² - x₂² - x₃²`. -/
theorem wideEdgePotential_fourEdges {Γ : MarkedGraph 1 4 0}
    (hw : Γ.wide = fun _ => axis) (he : Γ.edge = fourEdges) :
    wideEdgePotential Γ 1 0 = X 0 ^ 2 + X 1 ^ 2 - X 2 ^ 2 - X 3 ^ 2 :=
  wideEdgePotential_eq_crossingPotential (by decide) (by decide)
    (outgoingEdges_incomingEdges_fourEdges hw he).1
    (outgoingEdges_incomingEdges_fourEdges hw he).2 1

/-- Value. On that graph, for `n = 2`, the pair is
`((x₀ + x₁)² + (x₀ + x₁)(x₂ + x₃) + (x₂ + x₃)² - 3 x₀ x₁, -3 (x₂ + x₃))`. -/
theorem wideEdgeQuotients_fourEdges {Γ : MarkedGraph 1 4 0}
    (hw : Γ.wide = fun _ => axis) (he : Γ.edge = fourEdges) :
    wideEdgeQuotients Γ 2 0
      = ((X 0 + X 1) ^ 2 + (X 0 + X 1) * (X 2 + X 3) + (X 2 + X 3) ^ 2 - 3 * (X 0 * X 1),
        -3 * (X 2 + X 3)) :=
  wideEdgeQuotients_two (by decide) (by decide)
    (outgoingEdges_incomingEdges_fourEdges hw he).1
    (outgoingEdges_incomingEdges_fourEdges hw he).2

/-- Non-example. On that graph the potential is not zero for any `n`, and the equation
`w_t = (x₁ + x₂ - x₃ - x₄) u₁ + (x₁ x₂ - x₃ x₄) u₂` does not determine the pair: a different pair
satisfies it too. -/
theorem wideEdgePotential_fourEdges_ne_zero_and_exists_ne {Γ : MarkedGraph 1 4 0}
    (hw : Γ.wide = fun _ => axis) (he : Γ.edge = fourEdges) (n : ℕ) :
    wideEdgePotential Γ n 0 ≠ 0 ∧
      ∃ v : MvPolynomial (Fin 4) ℚ × MvPolynomial (Fin 4) ℚ,
        wideEdgePotential Γ n 0 = (X 0 + X 1 - X 2 - X 3) * v.1 + (X 0 * X 1 - X 2 * X 3) * v.2
          ∧ v ≠ wideEdgeQuotients Γ n 0 := by
  obtain ⟨ho, hi⟩ := outgoingEdges_incomingEdges_fourEdges hw he
  refine ⟨fun h => ?_, ((wideEdgeQuotients Γ n 0).1 + (X 0 * X 1 - X 2 * X 3),
    (wideEdgeQuotients Γ n 0).2 - (X 0 + X 1 - X 2 - X 3)), ?_, fun h => ?_⟩
  · rw [wideEdgePotential_eq_crossingPotential (by decide) (by decide) ho hi] at h
    have h1 := congrArg (eval ![(1 : ℚ), 0, 0, 0]) h
    simp [crossingPotential] at h1
  · rw [wideEdgePotential_eq (by decide) (by decide) ho hi]
    ring
  · have h1 := congrArg Prod.fst h
    simp only [add_eq_left] at h1
    exact X_mul_X_sub_X_mul_X_ne_zero h1

/-- Example, with no hypothesis. A marked graph of one wide edge exists on which the potential is
`x₀² + x₁² - x₂² - x₃²` for `n = 1`, `x₀³ + x₁³ - x₂³ - x₃³` for `n = 2`, and not zero for
any `n`. -/
theorem exists_wideEdgePotential_fourEdges :
    ∃ Γ : MarkedGraph 1 4 0,
      wideEdgePotential Γ 1 0 = X 0 ^ 2 + X 1 ^ 2 - X 2 ^ 2 - X 3 ^ 2 ∧
        wideEdgePotential Γ 2 0 = X 0 ^ 3 + X 1 ^ 3 - X 2 ^ 3 - X 3 ^ 3 ∧
          ∀ n, wideEdgePotential Γ n 0 ≠ 0 := by
  obtain ⟨Γ, hw, he⟩ := exists_fourEdges_graph
  exact ⟨Γ, wideEdgePotential_fourEdges hw he,
    wideEdgePotential_eq_crossingPotential (by decide) (by decide)
      (outgoingEdges_incomingEdges_fourEdges hw he).1
      (outgoingEdges_incomingEdges_fourEdges hw he).2 2,
    fun n => (wideEdgePotential_fourEdges_ne_zero_and_exists_ne hw he n).1⟩

end KhovanovRozansky
