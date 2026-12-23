/-
Tests for the Elias–Hogancamp family.
-/
import Canon.TorusLinkHomology.EliasHogancamp
import Canon.Lemmas.TorusLinkHomology.EliasHogancamp
import Canon.Lemmas.Soergel.TorusInduction.FamilyExpansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Tests for `EliasHogancamp.family`

The three rules and the uniqueness of the family; assignments that break one rule each; the
products for sequences of ones (1.6b); the rule for zero sequences (1.6a); the rational functions
`f_0`, `f_00` and `f_000` printed by Elias and Hogancamp; `f_0` is not a polynomial, while
`(1 - q) ^ k * f_v`, with `k` the number of zeroes of `v`, is a polynomial in `q`, `t`, `a` with
integer coefficients, by the recursion (1.7); the value of `f_00` at the Hopf link compared with
the family of Hogancamp and Mellit; and the expansion of `f_v` in powers of `q`, which is the
power series with coefficients in `ℤ[a, t]` that the same rules determine.
-/

namespace EliasHogancamp

open HogancampMellit (q t a)

/-! ### The rules and uniqueness -/

/-- Rule (i). -/
theorem family_rule_empty : family [] = 1 :=
  family_nil

/-- Rule (ii): `f_{v·1} = (t ^ |v| + a) f_v`. -/
theorem family_rule_append_one (v : List Bool) :
    family (v ++ [true]) = (t ^ v.count true + a) * family v :=
  family_append_true v

/-- Rule (iii): `f_{v·0} = q f_{0·v} + f_{1·v}`, also when `v` is a zero sequence. -/
theorem family_rule_append_zero (v : List Bool) :
    family (v ++ [false]) = q * family (false :: v) + family (true :: v) :=
  family_append_false v

/-- The rules determine the family. -/
theorem family_unique_of_rules (g : List Bool → FractionRing (MvPolynomial (Fin 3) ℚ))
    (h₁ : g [] = 1) (h₂ : ∀ v, g (v ++ [true]) = (t ^ v.count true + a) * g v)
    (h₃ : ∀ v, g (v ++ [false]) = q * g (false :: v) + g (true :: v)) :
    g = family :=
  IsFamily.eq_family ⟨h₁, h₂, h₃⟩

/-- An assignment satisfies the three rules exactly when it is the family. -/
theorem isFamily_iff_eq_family (g : List Bool → FractionRing (MvPolynomial (Fin 3) ℚ)) :
    IsFamily g ↔ g = family :=
  ⟨IsFamily.eq_family, fun h => h ▸ isFamily_family⟩

/-! ### Assignments that are not the family -/

/-- The zero assignment breaks rule (i). -/
theorem not_isFamily_zero : ¬IsFamily fun _ => 0 :=
  fun h => zero_ne_one h.1

/-- The constant assignment `1` breaks rule (ii): it would force `a = 0`. -/
theorem not_isFamily_one : ¬IsFamily fun _ => 1 := by
  rintro ⟨-, h, -⟩
  have h' := h []
  simp only [List.count_nil, pow_zero, mul_one] at h'
  exact HogancampMellit.a_ne_zero (by linear_combination -h')

/-- The family is not constant. -/
theorem family_ne_one : family ≠ fun _ => 1 :=
  fun h => not_isFamily_one (h ▸ isFamily_family)

/-- The products `∏_{i < |v|} (t ^ i + a)` satisfy rules (i) and (ii) but break rule (iii): on
the empty sequence it would force `q + a = 0`. So the third rule is needed. -/
theorem not_isFamily_prod :
    ¬IsFamily fun v => ∏ i ∈ Finset.range (v.count true), (t ^ i + a) := by
  rintro ⟨-, -, h⟩
  have h' := h []
  simp only [List.nil_append, List.count_cons_of_ne (by decide : (false : Bool) ≠ true),
    List.count_nil, Finset.range_zero, Finset.prod_empty, List.count_cons_self, zero_add,
    Finset.range_one, Finset.prod_singleton, pow_zero, mul_one] at h'
  have h0 : q + a = 0 := by linear_combination -h'
  have h1 : (MvPolynomial.X 0 + MvPolynomial.X 2 : MvPolynomial (Fin 3) ℚ) = 0 := by
    apply IsFractionRing.injective (MvPolynomial (Fin 3) ℚ)
      (FractionRing (MvPolynomial (Fin 3) ℚ))
    rw [map_add, map_zero]
    exact h0
  have h2 := congrArg (MvPolynomial.eval (fun _ => (1 : ℚ))) h1
  simp at h2

/-! ### Sequences of ones -/

/-- `f_1 = 1 + a`. -/
theorem family_true : family [true] = 1 + a := by
  have h := family_append_true []
  simpa [family_nil] using h

/-- `f_11 = (1 + a) (t + a)`. -/
theorem family_true_true : family [true, true] = (1 + a) * (t + a) := by
  have h := family_append_true [true]
  simp only [List.cons_append, List.nil_append, family_true] at h
  rw [h]
  simp [mul_comm]

/-- Rule (1.6b): the rational function of `n` ones is the product of `t ^ i + a` over `i < n`. -/
theorem family_replicate_true (n : ℕ) :
    family (List.replicate n true) = ∏ i ∈ Finset.range n, (t ^ i + a) := by
  induction n with
  | zero => simp [family_nil]
  | succ n ih =>
    rw [List.replicate_succ', family_append_true, ih, Finset.prod_range_succ, mul_comm]
    simp

/-! ### Zero sequences -/

/-- Rule (1.6a): `f_{0ⁿ⁺¹} = f_{1·0ⁿ} / (1 - q)`. -/
theorem family_replicate_false_succ (n : ℕ) :
    family (List.replicate (n + 1) false) =
      family (true :: List.replicate n false) / (1 - q) := by
  rw [List.replicate_succ', family_append_false_of_not_mem (by simp), div_eq_mul_inv, mul_comm]

/-- `f_0 = (1 + a) / (1 - q)`. -/
theorem family_false : family [false] = (1 + a) / (1 - q) := by
  have h := family_replicate_false_succ 0
  simpa [family_true] using h

/-- `f_01 = (1 + a) f_0`: the sequence `0` has no one, so the factor of rule (ii) is `t ^ 0 + a`
although the sequence has length one. -/
theorem family_false_true : family [false, true] = (1 + a) ^ 2 / (1 - q) := by
  have h := family_append_true [false]
  simp only [List.cons_append, List.nil_append, family_false] at h
  rw [h]
  simp
  ring

/-- `f_10 = (1 + a) (q (1 + a) / (1 - q) + t + a)`. -/
theorem family_true_false :
    family [true, false] = (1 + a) * (q * (1 + a) / (1 - q) + t + a) := by
  have h : family [true, false] = q * family [false, true] + family [true, true] :=
    family_append_false [true]
  rw [h, family_false_true, family_true_true]
  ring

/-- `f_00 = (1 + a) (q + t - q t + a) / (1 - q) ^ 2`, as printed by Elias and Hogancamp. -/
theorem family_false_false :
    family [false, false] = (1 + a) / (1 - q) ^ 2 * (q + t - q * t + a) := by
  have h := family_replicate_false_succ 1
  simp only [List.replicate_succ, List.replicate_zero] at h
  rw [h, family_true_false]
  have hq := HogancampMellit.one_sub_q_ne_zero
  field_simp
  ring

/-- The rational function `f_000` printed by Elias and Hogancamp: `(1 + a) / (1 - q) ^ 3` times
`(t³q² + q³t² - 2t²q² - 2tq³ - 2qt³ + t³ + q³ + tq² + qt² + tq)
  + (t²q² - 2tq² - 2qt² + t² + q² + tq + t + q) a + a²`. -/
theorem family_false_false_false :
    family [false, false, false] =
      (1 + a) / (1 - q) ^ 3 *
        ((t ^ 3 * q ^ 2 + q ^ 3 * t ^ 2 - 2 * t ^ 2 * q ^ 2 - 2 * t * q ^ 3 - 2 * q * t ^ 3
            + t ^ 3 + q ^ 3 + t * q ^ 2 + q * t ^ 2 + t * q)
          + (t ^ 2 * q ^ 2 - 2 * t * q ^ 2 - 2 * q * t ^ 2 + t ^ 2 + q ^ 2 + t * q + t + q) * a
          + a ^ 2) := by
  have h001 : family [false, false, true] = (1 + a) * family [false, false] := by
    have h := family_append_true [false, false]
    simpa using h
  have h101 : family [true, false, true] = (t + a) * family [true, false] := by
    have h := family_append_true [true, false]
    simpa using h
  have h011 : family [false, true, true] = (t + a) * family [false, true] := by
    have h := family_append_true [false, true]
    simpa using h
  have h111 : family [true, true, true] = (t ^ 2 + a) * family [true, true] := by
    have h := family_append_true [true, true]
    simpa using h
  have h110 : family [true, true, false] =
      q * family [false, true, true] + family [true, true, true] :=
    family_append_false [true, true]
  have h010 : family [false, true, false] =
      q * family [false, false, true] + family [true, false, true] :=
    family_append_false [false, true]
  have h100 : family [true, false, false] =
      q * family [false, true, false] + family [true, true, false] :=
    family_append_false [true, false]
  have h000 := family_replicate_false_succ 2
  simp only [List.replicate_succ, List.replicate_zero] at h000
  rw [h000, h100, h010, h110, h001, h101, h011, h111, family_false_false, family_true_false,
    family_false_true, family_true_true]
  have hq := HogancampMellit.one_sub_q_ne_zero
  field_simp
  ring

/-! ### Rational functions, and polynomials after clearing the powers of `1 - q` -/

/-- The rational function `f_0` is not a polynomial in `q`, `t`, `a`. -/
theorem family_false_notMem_range_algebraMap :
    family [false] ∉ Set.range
      (algebraMap (MvPolynomial (Fin 3) ℚ) (FractionRing (MvPolynomial (Fin 3) ℚ))) := by
  rintro ⟨p, hp⟩
  rw [family_false, eq_div_iff HogancampMellit.one_sub_q_ne_zero] at hp
  have h1 : p * (1 - MvPolynomial.X 0) = 1 + MvPolynomial.X 2 := by
    apply IsFractionRing.injective (MvPolynomial (Fin 3) ℚ)
      (FractionRing (MvPolynomial (Fin 3) ℚ))
    rw [map_mul, map_sub, map_add, map_one]
    exact hp
  have h2 := congrArg (MvPolynomial.eval ![1, 0, 0]) h1
  simp at h2

/-- Recursion (1.7a) for the normalised functions `(1 - q) ^ k * f_v`, with `k` the number of
zeroes of `v`. -/
theorem normalized_append_true (v : List Bool) :
    (1 - q) ^ (v ++ [true]).count false * family (v ++ [true]) =
      (t ^ v.count true + a) * ((1 - q) ^ v.count false * family v) := by
  have h : (v ++ [true]).count false = v.count false := by simp
  rw [family_append_true, h]
  ring

/-- Recursion (1.7b) for the normalised functions. -/
theorem normalized_append_false (v : List Bool) :
    (1 - q) ^ (v ++ [false]).count false * family (v ++ [false]) =
      q * ((1 - q) ^ (false :: v).count false * family (false :: v)) +
        (1 - q) * ((1 - q) ^ (true :: v).count false * family (true :: v)) := by
  have h₁ : (v ++ [false]).count false = v.count false + 1 := by simp
  have h₂ : (false :: v).count false = v.count false + 1 := by simp
  have h₃ : (true :: v).count false = v.count false := by simp
  rw [family_append_false, h₁, h₂, h₃]
  ring

/-- Every function of the family is a rational function whose denominator is a power of `1 - q`:
the normalised function `(1 - q) ^ k * f_v`, with `k` the number of zeroes of `v`, is a polynomial
in `q`, `t`, `a` with integer coefficients. -/
theorem exists_polynomial_eq_normalized (v : List Bool) :
    ∃ p : MvPolynomial (Fin 3) ℤ,
      (1 - q) ^ v.count false * family v =
        algebraMap (MvPolynomial (Fin 3) ℚ) (FractionRing (MvPolynomial (Fin 3) ℚ))
          (MvPolynomial.map (Int.castRingHom ℚ) p) := by
  induction v using append_induction with
  | nil => exact ⟨1, by simp [family_nil]⟩
  | append_true u ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨(MvPolynomial.X 1 ^ u.count true + MvPolynomial.X 2) * p, ?_⟩
    rw [normalized_append_true, hp]
    simp [t, a]
  | append_false u _ ih₀ ih₁ =>
    obtain ⟨p₀, hp₀⟩ := ih₀
    obtain ⟨p₁, hp₁⟩ := ih₁
    refine ⟨MvPolynomial.X 0 * p₀ + (1 - MvPolynomial.X 0) * p₁, ?_⟩
    rw [normalized_append_false, hp₀, hp₁]
    simp [q]
  | zeros u hu ih =>
    obtain ⟨p, hp⟩ := ih
    have h₁ : (u ++ [false]).count false = (true :: u).count false + 1 := by simp
    refine ⟨p, ?_⟩
    rw [← hp, family_append_false_of_not_mem hu, h₁, pow_succ]
    have hq := HogancampMellit.one_sub_q_ne_zero
    field_simp

/-! ### The family of Hogancamp and Mellit -/

/-- For the unknot the rational function `f_0` is the value `p(0, 0)` of the family of Hogancamp
and Mellit. -/
theorem family_false_eq_poly : family [false] = HogancampMellit.poly [false] [false] := by
  rw [family_false, HogancampMellit.poly_singleton_false]

/-- For the Hopf link, the `(2, 2)` torus link, the rational function `f_00` is `t` times the value
`p(00, 00)` of the family of Hogancamp and Mellit: the two computations of the homology of this
link differ by a shift of the gradings. -/
theorem family_false_false_eq_t_mul_poly :
    family [false, false] = t * HogancampMellit.poly [false, false] [false, false] := by
  rw [family_false_false, HogancampMellit.poly_pair_false]
  have hq := HogancampMellit.one_sub_q_ne_zero
  have ht := HogancampMellit.t_ne_zero
  field_simp

/-! ### The expansion in powers of `q` -/

/-- The expansion of the rational function `f_v` in the gradings `Q`, `A`, `T` has the coefficients
of the power series in `q` over `ℤ[a, t]` that the three rules determine: the rational function
`f_v` and that power series are the same Poincaré series. -/
theorem expansionCoeff_family_eq_qatCoeff_series (v : List Bool) (i j k : ℤ) :
    HogancampMellit.expansionCoeff (family v) i j k = (qatCoeff (series v) i j k : ℚ) :=
  expansionCoeff_family v i j k

/-- The expansion of `f_0 = (1 + a) / (1 - q)`, the Poincaré series of the Hochschild cohomology
of the polynomial ring in one variable: the monomials `Q ^ (2 d)` and `Q ^ (2 d - 2) * A` for
`d ≥ 0`, each with coefficient one. -/
theorem expansionCoeff_family_false (i j k : ℤ) :
    HogancampMellit.expansionCoeff (family [false]) i j k =
      if k = 0 ∧ (j = 0 ∨ j = 1) ∧ 0 ≤ i + 2 * j ∧ Even i then 1 else 0 := by
  have h := HogancampMellit.expansionCoeff_unknot_pow 1 i j k
  rw [pow_one] at h
  rw [family_false, h]
  by_cases hc : k = 0 ∧ 0 ≤ j ∧ 0 ≤ i + 2 * j ∧ Even i
  · rw [if_pos hc]
    obtain ⟨hk, hj, hij, hi⟩ := hc
    by_cases hj' : j = 0 ∨ j = 1
    · rw [if_pos ⟨hk, hj', hij, hi⟩]
      rcases hj' with rfl | rfl <;> simp
    · rw [if_neg fun h' => hj' h'.2.1]
      have h2 : 2 ≤ j.toNat := by omega
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  · rw [if_neg hc, if_neg]
    rintro ⟨hk, hj, hij, hi⟩
    exact hc ⟨hk, by omega, hij, hi⟩

/-- No odd power of `T` occurs in the expansion of a rational function of the family. -/
theorem expansionCoeff_family_eq_zero_of_odd (v : List Bool) (i j : ℤ) {k : ℤ} (hk : Odd k) :
    HogancampMellit.expansionCoeff (family v) i j k = 0 := by
  rw [expansionCoeff_family]
  have h : qatCoeff (series v) i j k = 0 := by
    unfold qatCoeff qatIndex
    rw [if_neg]
    rintro ⟨-, -, -, h, -⟩
    rw [Int.odd_iff] at hk
    omega
  rw [h, Int.cast_zero]

end EliasHogancamp
