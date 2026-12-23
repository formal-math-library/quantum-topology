/-
Tests for the expansion of rational functions in `q`, `t`, `a` in the grading variables.
-/
import Canon.TorusLinkHomology.Expansion
import Canon.Lemmas.TorusLinkHomology.Expansion
import Canon.Lemmas.Soergel.Hochschild
import Canon.Lemmas.Soergel.Crossing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for `HogancampMellit.expansionCoeff`

The tests are stated for the three variables `qVar`, `tVar`, `aVar` of `ℚ(q, t, a)`, which are
the variables in which the family `p(v, w)` of Hogancamp and Mellit is written.

* The variables: `q = Q²`, `t = Q⁻² T²`, `a = Q⁻² A`, and `t⁻¹ = Q² T⁻²`.
* The geometric series `(1 - q)⁻¹ = 1 + Q² + Q⁴ + ⋯` and its square.
* Graded ranks: the unknot `(1 + a) / (1 - q)`; the unlink `((1 + a) / (1 - q)) ^ n`, whose
  coefficients are the ranks of the triply graded homology of the trivial braid on `n` strands;
  the crossing on two strands, whose triply graded homology has the ranks that `p(0, 0)` gives;
  the trefoil; the Hopf link; and the torus link `T(4, 6)` of Example 1.3 of the source.
* The expansion is additive, multiplication by a variable shifts the exponents, a rational
  function is determined by its coefficients, and any homomorphism to the Hahn series with the
  same values on `q`, `t`, `a` has the same coefficients.
* On the semiring `ℕ[q, t^{±1}, a, (1 - q)⁻¹]`, in particular on the family `p(v, w)`, the
  coefficients are natural numbers and only even powers of `T` occur.
* The coefficients of an admissible assignment are those of the family `p(v, w)`.
* Example 4.7 of the source: the denominators `1 - q t⁻ᵐ` of the graded ranks of the coloured
  unknot expand in the powers of `q t⁻ᵐ`, and coefficients of the graded rank
  `(1 + a)(t + a) / ((1 - q)(1 - q t⁻¹))` of the unknot coloured by the second symmetric power.
* Outside that semiring: `-1` has a negative coefficient, and `(1 - t)⁻¹` expands in negative
  powers of `t`.
-/

namespace HogancampMellit

open MvPolynomial

/-! ### The variables -/

/-- The variable `q` of `ℚ(q, t, a)`. -/
noncomputable def qVar : FractionRing (MvPolynomial (Fin 3) ℚ) :=
  algebraMap (MvPolynomial (Fin 3) ℚ) (FractionRing (MvPolynomial (Fin 3) ℚ)) (X 0)

/-- The variable `t` of `ℚ(q, t, a)`. -/
noncomputable def tVar : FractionRing (MvPolynomial (Fin 3) ℚ) :=
  algebraMap (MvPolynomial (Fin 3) ℚ) (FractionRing (MvPolynomial (Fin 3) ℚ)) (X 1)

/-- The variable `a` of `ℚ(q, t, a)`. -/
noncomputable def aVar : FractionRing (MvPolynomial (Fin 3) ℚ) :=
  algebraMap (MvPolynomial (Fin 3) ℚ) (FractionRing (MvPolynomial (Fin 3) ℚ)) (X 2)

/-- The three variables are those in which the family `p(v, w)` is written. -/
theorem variables_eq : qVar = q ∧ tVar = t ∧ aVar = a :=
  ⟨rfl, rfl, rfl⟩

/-- The expansion of `q` is `Q²`. -/
theorem expansionCoeff_qVar (i j k : ℤ) :
    expansionCoeff qVar i j k = if i = 2 ∧ j = 0 ∧ k = 0 then 1 else 0 := by
  rw [variables_eq.1, expansionCoeff, expansion_q, coeff_single_toLex]

/-- The expansion of `t` is `Q⁻² T²`. -/
theorem expansionCoeff_tVar (i j k : ℤ) :
    expansionCoeff tVar i j k = if i = -2 ∧ j = 0 ∧ k = 2 then 1 else 0 := by
  rw [variables_eq.2.1, expansionCoeff, expansion_t, coeff_single_toLex]

/-- The expansion of `a` is `Q⁻² A`. -/
theorem expansionCoeff_aVar (i j k : ℤ) :
    expansionCoeff aVar i j k = if i = -2 ∧ j = 1 ∧ k = 0 then 1 else 0 := by
  rw [variables_eq.2.2, expansionCoeff, expansion_a, coeff_single_toLex]

/-- The expansion of `t⁻¹` is `Q² T⁻²`. -/
theorem expansionCoeff_inv_tVar (i j k : ℤ) :
    expansionCoeff tVar⁻¹ i j k = if i = 2 ∧ j = 0 ∧ k = -2 then 1 else 0 := by
  rw [variables_eq.2.1, expansionCoeff, expansion_inv_t, coeff_single_toLex]

/-- The nonzero coefficients of `q`, `t`, `a`: those of `Q²`, `Q⁻² T²` and `Q⁻² A`. -/
theorem expansionCoeff_variables :
    expansionCoeff qVar 2 0 0 = 1 ∧ expansionCoeff tVar (-2) 0 2 = 1 ∧
      expansionCoeff aVar (-2) 1 0 = 1 := by
  rw [expansionCoeff_qVar, expansionCoeff_tVar, expansionCoeff_aVar]
  simp

/-- The variable `t` has no term `Q⁻² A`, and the variable `a` has no term `Q⁻² T²`: the second
argument is the exponent of `A` and the third that of `T`. -/
theorem expansionCoeff_variables_eq_zero :
    expansionCoeff tVar (-2) 2 0 = 0 ∧ expansionCoeff tVar (-2) 1 0 = 0 ∧
      expansionCoeff aVar (-2) 0 1 = 0 ∧ expansionCoeff aVar (-2) 0 2 = 0 := by
  rw [expansionCoeff_tVar, expansionCoeff_tVar, expansionCoeff_aVar, expansionCoeff_aVar]
  simp

/-- The expansion of the constant `1` is `1`. -/
theorem expansionCoeff_const_one (i j k : ℤ) :
    expansionCoeff 1 i j k = if i = 0 ∧ j = 0 ∧ k = 0 then 1 else 0 :=
  expansionCoeff_one i j k

/-- The expansion of the product `q * t * a` is `Q⁻² A T²`. -/
theorem expansionCoeff_q_mul_t_mul_a (i j k : ℤ) :
    expansionCoeff (qVar * tVar * aVar) i j k = if i = -2 ∧ j = 1 ∧ k = 2 then 1 else 0 := by
  rw [variables_eq.1, variables_eq.2.1, variables_eq.2.2, mul_assoc, expansionCoeff_q_mul,
    expansionCoeff_t_mul, ← variables_eq.2.2, expansionCoeff_aVar]
  refine if_congr ?_ rfl rfl
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by omega, by omega, by omega⟩

/-! ### The geometric series -/

/-- `(1 - q)⁻¹` expands as the sum of all powers of `q`, that is `1 + Q² + Q⁴ + ⋯`. -/
theorem expansionCoeff_geometric (i j k : ℤ) :
    expansionCoeff (1 - qVar)⁻¹ i j k = if (0 ≤ i ∧ Even i) ∧ j = 0 ∧ k = 0 then 1 else 0 :=
  expansionCoeff_inv_one_sub_q i j k

/-- The first coefficients of `(1 - q)⁻¹`. -/
theorem expansionCoeff_geometric_values :
    expansionCoeff (1 - qVar)⁻¹ 0 0 0 = 1 ∧ expansionCoeff (1 - qVar)⁻¹ 2 0 0 = 1 ∧
      expansionCoeff (1 - qVar)⁻¹ 4 0 0 = 1 ∧ expansionCoeff (1 - qVar)⁻¹ 1 0 0 = 0 ∧
      expansionCoeff (1 - qVar)⁻¹ (-2) 0 0 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [expansionCoeff_geometric]
  · exact if_pos ⟨⟨le_rfl, Even.zero⟩, rfl, rfl⟩
  · exact if_pos ⟨⟨by norm_num, ⟨1, rfl⟩⟩, rfl, rfl⟩
  · exact if_pos ⟨⟨by norm_num, ⟨2, rfl⟩⟩, rfl, rfl⟩
  · exact if_neg fun h => by
      have := Int.even_iff.mp h.1.2
      omega
  · exact if_neg fun h => by
      have := h.1.1
      omega

/-- `(1 - q)⁻²` expands as `1 + 2 Q² + 3 Q⁴ + ⋯`. -/
theorem expansionCoeff_geometric_sq (n : ℕ) :
    expansionCoeff ((1 - qVar)⁻¹ ^ 2) (2 * n) 0 0 = n + 1 := by
  rw [variables_eq.1, expansionCoeff_inv_one_sub_q_pow_two_mul 1 n, Nat.choose_one_right]
  push_cast
  ring

/-! ### Graded ranks -/

/-- The unknot: `(1 + a) / (1 - q)` expands as `(1 + Q⁻² A)(1 + Q² + Q⁴ + ⋯)`, the graded rank
of a polynomial ring in a variable of degree `Q²` tensored with an exterior algebra in a
variable of degree `Q⁻² A`. -/
theorem expansionCoeff_unknot (i j k : ℤ) :
    expansionCoeff ((1 + aVar) / (1 - qVar)) i j k =
      (if (0 ≤ i ∧ Even i) ∧ j = 0 ∧ k = 0 then 1 else 0) +
        (if (-2 ≤ i ∧ Even i) ∧ j = 1 ∧ k = 0 then 1 else 0) := by
  rw [variables_eq.1, variables_eq.2.2]
  have h : (1 + a) / (1 - q) =
      q ^ 0 * t ^ (0 : ℤ) * a ^ 0 * (1 - q)⁻¹ ^ (0 + 1) +
        q ^ 0 * t ^ (0 : ℤ) * a ^ 1 * (1 - q)⁻¹ ^ (0 + 1) := by
    simp only [pow_zero, zpow_zero, pow_one, zero_add, one_mul]
    rw [div_eq_mul_inv, add_mul, one_mul]
  rw [h, expansionCoeff_add, expansionCoeff_monomial_mul_inv_one_sub_q_pow,
    expansionCoeff_monomial_mul_inv_one_sub_q_pow]
  norm_num

/-- The unlink of `n` components: the coefficient of `Q ^ i * A ^ j` in the expansion of
`((1 + a) / (1 - q)) ^ n` is the number of `j`-element sets of `n` variables times the number
of monomials of degree `i / 2 + j` in `n` variables, and no power of `T` occurs. -/
theorem expansionCoeff_unlink (n : ℕ) (i j k : ℤ) :
    expansionCoeff (((1 + aVar) / (1 - qVar)) ^ n) i j k =
      if k = 0 ∧ 0 ≤ j ∧ 0 ≤ i + 2 * j ∧ Even i then
        (n.choose j.toNat * Nat.multichoose n ((i + 2 * j) / 2).toNat : ℚ) else 0 :=
  expansionCoeff_unknot_pow n i j k

/-- A trigraded module with this graded rank: the triply graded homology of the trivial braid
on `n` strands, that is of the polynomial ring in `n` variables over `ℤ` as a bimodule over
itself, has in every tridegree the rank that the expansion of `((1 + a) / (1 - q)) ^ n`
gives. -/
theorem finrank_HHH_regular_eq_expansionCoeff (n : ℕ) (i j k : ℤ) :
    (Module.finrank ℤ (Soergel.HHH (Soergel.regular ℤ n) i j k) : ℚ) =
      expansionCoeff (((1 + aVar) / (1 - qVar)) ^ n) i j k := by
  have h : Module.finrank ℤ (Soergel.HHH (Soergel.regular ℤ n) i j k) =
      if k = 0 ∧ 0 ≤ j ∧ 0 ≤ i + 2 * j ∧ Even i then
        n.choose j.toNat * Nat.multichoose n ((i + 2 * j) / 2).toNat else 0 := by
    convert Soergel.HHH.finrank_regular_eq ℤ n i j k
    · rfl
    · exact Subsingleton.elim _ _
  rw [expansionCoeff_unlink, h]
  split_ifs <;> simp

/-- A trigraded module with this graded rank that comes from a complex with a nonzero
differential: the triply graded homology of the Rouquier complex of the crossing `σ₁` on two
strands over `ℤ`, in the normalisation of Hogancamp and Mellit, has in every tridegree the rank
that the expansion of `p(0, 0) = (1 + a) / (1 - q)` gives. This braid is `X_{1,1}`, whose
closure is the unknot `T(1, 1)`. -/
theorem finrank_HHH_crossing_eq_expansionCoeff (i j k : ℤ) :
    (Module.finrank ℤ (Soergel.HHH (Soergel.rouquierHM ℤ 2 [(0, true)]) i j k) : ℚ) =
      expansionCoeff (poly [false] [false]) i j k := by
  have h := expansionCoeff_unknot i j k
  rw [variables_eq.1, variables_eq.2.2] at h
  rw [poly_singleton_false, h, Soergel.Crossing.finrank_HHH_rouquierHM_crossing_int]
  by_cases hk : k = 0
  · by_cases hj0 : j = 0
    · subst hj0
      by_cases hi : 0 ≤ i ∧ Even i
      · rw [if_pos ⟨hk, Or.inl rfl, by simpa using hi.1, hi.2⟩, if_pos ⟨hi, rfl, hk⟩,
          if_neg (fun h' => absurd h'.2.1 (by norm_num))]
        norm_num
      · rw [if_neg (fun h' => hi ⟨by simpa using h'.2.2.1, h'.2.2.2⟩),
          if_neg (fun h' => hi h'.1), if_neg (fun h' => absurd h'.2.1 (by norm_num))]
        norm_num
    · by_cases hj1 : j = 1
      · subst hj1
        by_cases hi : -2 ≤ i ∧ Even i
        · rw [if_pos ⟨hk, Or.inr rfl, by linarith [hi.1], hi.2⟩,
            if_neg (fun h' => absurd h'.2.1 (by norm_num)), if_pos ⟨hi, rfl, hk⟩]
          norm_num
        · rw [if_neg (fun h' => hi ⟨by linarith [h'.2.2.1], h'.2.2.2⟩),
            if_neg (fun h' => absurd h'.2.1 (by norm_num)), if_neg (fun h' => hi h'.1)]
          norm_num
      · rw [if_neg (fun h' => h'.2.1.elim hj0 hj1), if_neg (fun h' => hj0 h'.2.1),
          if_neg (fun h' => hj1 h'.2.1)]
        norm_num
  · rw [if_neg (fun h' => hk h'.1), if_neg (fun h' => hk h'.2.2), if_neg (fun h' => hk h'.2.2)]
    norm_num

/-- The trefoil `T(2, 3)`: the expansion of `t⁻¹ (1 + a)(q + t + a) / (1 - q)` is
`(1 + Q⁻² A)(Q⁴ T⁻² + 1 + A T⁻²)(1 + Q² + Q⁴ + ⋯)`. -/
theorem expansionCoeff_trefoil (i j k : ℤ) :
    expansionCoeff (tVar⁻¹ * ((1 + aVar) * (qVar + tVar + aVar)) / (1 - qVar)) i j k =
      (if (4 ≤ i ∧ Even i) ∧ j = 0 ∧ k = -2 then 1 else 0) +
        (if (0 ≤ i ∧ Even i) ∧ j = 0 ∧ k = 0 then 1 else 0) +
        (if (0 ≤ i ∧ Even i) ∧ j = 1 ∧ k = -2 then 1 else 0) +
        (if (2 ≤ i ∧ Even i) ∧ j = 1 ∧ k = -2 then 1 else 0) +
        (if (-2 ≤ i ∧ Even i) ∧ j = 1 ∧ k = 0 then 1 else 0) +
        (if (-2 ≤ i ∧ Even i) ∧ j = 2 ∧ k = -2 then 1 else 0) := by
  rw [variables_eq.1, variables_eq.2.1, variables_eq.2.2]
  have h : t⁻¹ * ((1 + a) * (q + t + a)) / (1 - q) =
      q ^ 1 * t ^ (-1 : ℤ) * a ^ 0 * (1 - q)⁻¹ ^ (0 + 1) +
        q ^ 0 * t ^ (0 : ℤ) * a ^ 0 * (1 - q)⁻¹ ^ (0 + 1) +
        q ^ 0 * t ^ (-1 : ℤ) * a ^ 1 * (1 - q)⁻¹ ^ (0 + 1) +
        q ^ 1 * t ^ (-1 : ℤ) * a ^ 1 * (1 - q)⁻¹ ^ (0 + 1) +
        q ^ 0 * t ^ (0 : ℤ) * a ^ 1 * (1 - q)⁻¹ ^ (0 + 1) +
        q ^ 0 * t ^ (-1 : ℤ) * a ^ 2 * (1 - q)⁻¹ ^ (0 + 1) := by
    have hq := one_sub_q_ne_zero
    have ht := t_ne_zero
    simp only [pow_zero, zpow_zero, pow_one, zero_add, one_mul, zpow_neg_one]
    field_simp
    ring
  rw [h]
  simp only [expansionCoeff_add, expansionCoeff_monomial_mul_inv_one_sub_q_pow]
  norm_num

/-- The Hopf link `T(2, 2)`: the expansion of `t⁻¹ (1 + a)(q + t - q t + a) / (1 - q)²`, which
is `(1 + a) / (1 - q) + t⁻¹ (1 + a)(a + q) / (1 - q)²`. -/
theorem expansionCoeff_hopf (i j k : ℤ) :
    expansionCoeff (tVar⁻¹ * ((1 + aVar) * (qVar + tVar - qVar * tVar + aVar)) /
        (1 - qVar) ^ 2) i j k =
      (if (0 ≤ i ∧ Even i) ∧ j = 0 ∧ k = 0 then 1 else 0) +
        (if (-2 ≤ i ∧ Even i) ∧ j = 1 ∧ k = 0 then 1 else 0) +
        (if (0 ≤ i ∧ Even i) ∧ j = 1 ∧ k = -2 then ((i / 2).toNat : ℚ) + 1 else 0) +
        (if (4 ≤ i ∧ Even i) ∧ j = 0 ∧ k = -2 then (((i - 4) / 2).toNat : ℚ) + 1 else 0) +
        (if (-2 ≤ i ∧ Even i) ∧ j = 2 ∧ k = -2 then (((i + 2) / 2).toNat : ℚ) + 1 else 0) +
        (if (2 ≤ i ∧ Even i) ∧ j = 1 ∧ k = -2 then (((i - 2) / 2).toNat : ℚ) + 1 else 0) := by
  rw [variables_eq.1, variables_eq.2.1, variables_eq.2.2]
  have h : t⁻¹ * ((1 + a) * (q + t - q * t + a)) / (1 - q) ^ 2 =
      q ^ 0 * t ^ (0 : ℤ) * a ^ 0 * (1 - q)⁻¹ ^ (0 + 1) +
        q ^ 0 * t ^ (0 : ℤ) * a ^ 1 * (1 - q)⁻¹ ^ (0 + 1) +
        q ^ 0 * t ^ (-1 : ℤ) * a ^ 1 * (1 - q)⁻¹ ^ (1 + 1) +
        q ^ 1 * t ^ (-1 : ℤ) * a ^ 0 * (1 - q)⁻¹ ^ (1 + 1) +
        q ^ 0 * t ^ (-1 : ℤ) * a ^ 2 * (1 - q)⁻¹ ^ (1 + 1) +
        q ^ 1 * t ^ (-1 : ℤ) * a ^ 1 * (1 - q)⁻¹ ^ (1 + 1) := by
    have hq := one_sub_q_ne_zero
    have ht := t_ne_zero
    simp only [pow_zero, zpow_zero, pow_one, zero_add, one_mul, zpow_neg_one, inv_pow]
    field_simp
    ring
  rw [h]
  simp only [expansionCoeff_add, expansionCoeff_monomial_mul_inv_one_sub_q_pow]
  norm_num

/-! ### Properties -/

/-- The coefficients of a sum are the sums of the coefficients. -/
theorem expansionCoeff_sum (x y : FractionRing (MvPolynomial (Fin 3) ℚ)) (i j k : ℤ) :
    expansionCoeff (x + y) i j k = expansionCoeff x i j k + expansionCoeff y i j k :=
  expansionCoeff_add x y i j k

/-- Multiplication by `q`, `t`, `a` shifts the exponents by those of `Q²`, `Q⁻² T²`, `Q⁻² A`. -/
theorem expansionCoeff_shift (x : FractionRing (MvPolynomial (Fin 3) ℚ)) (i j k : ℤ) :
    expansionCoeff (qVar * x) (i + 2) j k = expansionCoeff x i j k ∧
      expansionCoeff (tVar * x) (i - 2) j (k + 2) = expansionCoeff x i j k ∧
      expansionCoeff (aVar * x) (i - 2) (j + 1) k = expansionCoeff x i j k := by
  rw [variables_eq.1, variables_eq.2.1, variables_eq.2.2, expansionCoeff_q_mul,
    expansionCoeff_t_mul, expansionCoeff_a_mul]
  simp

/-- Relation (3.8) in series form: dividing by `1 - q` sums the coefficients along the powers
of `Q²`. -/
theorem expansionCoeff_div_one_sub_q (x : FractionRing (MvPolynomial (Fin 3) ℚ)) (i j k : ℤ) :
    expansionCoeff (x / (1 - qVar)) i j k =
      expansionCoeff x i j k + expansionCoeff (x / (1 - qVar)) (i - 2) j k := by
  rw [div_eq_mul_inv]
  exact expansionCoeff_mul_inv_one_sub_q x i j k

/-- A rational function is determined by the coefficients of its expansion. -/
theorem eq_of_expansionCoeff_eq {x y : FractionRing (MvPolynomial (Fin 3) ℚ)}
    (h : ∀ i j k, expansionCoeff x i j k = expansionCoeff y i j k) : x = y :=
  expansionCoeff_ext h

/-- The substitution determines the expansion: a homomorphism from `ℚ(q, t, a)` to the Hahn
series that sends `q`, `t`, `a` to `Q²`, `Q⁻² T²`, `Q⁻² A` has the coefficients
`expansionCoeff`. -/
theorem coeff_eq_expansionCoeff_of_apply
    (φ : FractionRing (MvPolynomial (Fin 3) ℚ) →+* HahnSeries (ℤ ×ₗ ℤ ×ₗ ℤ) ℚ)
    (hq : φ qVar = HahnSeries.single (toLex (2, toLex (0, 0))) 1)
    (ht : φ tVar = HahnSeries.single (toLex (-2, toLex (0, 2))) 1)
    (ha : φ aVar = HahnSeries.single (toLex (-2, toLex (1, 0))) 1)
    (x : FractionRing (MvPolynomial (Fin 3) ℚ)) (i j k : ℤ) :
    (φ x).coeff (toLex (i, toLex (j, k))) = expansionCoeff x i j k := by
  rw [eq_expansion_of_apply φ hq ht ha]
  rfl

/-! ### The semiring `ℕ[q, t^{±1}, a, (1 - q)⁻¹]` -/

/-- On the semiring `ℕ[q, t^{±1}, a, (1 - q)⁻¹]` every coefficient is a natural number. -/
theorem expansionCoeff_natural {x : FractionRing (MvPolynomial (Fin 3) ℚ)}
    (hx : x ∈ Subsemiring.closure {qVar, tVar, tVar⁻¹, aVar, (1 - qVar)⁻¹}) (i j k : ℤ) :
    ∃ n : ℕ, expansionCoeff x i j k = n :=
  exists_expansionCoeff_eq_natCast hx i j k

/-- On the semiring `ℕ[q, t^{±1}, a, (1 - q)⁻¹]` only even powers of `T` occur, because `t`
involves `T²`. -/
theorem expansionCoeff_odd {x : FractionRing (MvPolynomial (Fin 3) ℚ)}
    (hx : x ∈ Subsemiring.closure {qVar, tVar, tVar⁻¹, aVar, (1 - qVar)⁻¹}) (i j : ℤ) {k : ℤ}
    (hk : ¬ Even k) : expansionCoeff x i j k = 0 :=
  expansionCoeff_eq_zero_of_not_even hx i j hk

/-- The coefficients of the expansion of `p(v, w)` are natural numbers. -/
theorem expansionCoeff_poly_natural (v w : List Bool) (h : v.count true = w.count true)
    (i j k : ℤ) : ∃ n : ℕ, expansionCoeff (poly v w) i j k = n :=
  exists_expansionCoeff_eq_natCast (poly_mem_coeffSemiring v w h) i j k

/-- The expansion of `p(v, w)` has only even powers of `T`. -/
theorem expansionCoeff_poly_odd (v w : List Bool) (h : v.count true = w.count true)
    (i j : ℤ) {k : ℤ} (hk : ¬ Even k) : expansionCoeff (poly v w) i j k = 0 :=
  expansionCoeff_eq_zero_of_not_even (poly_mem_coeffSemiring v w h) i j hk

/-- The expansion of `p(0ᵐ, 0ⁿ)` is symmetric in `m` and `n`. -/
theorem expansionCoeff_poly_zeros_symm (m n : ℕ) (i j k : ℤ) :
    expansionCoeff (poly (List.replicate m false) (List.replicate n false)) i j k =
      expansionCoeff (poly (List.replicate n false) (List.replicate m false)) i j k := by
  rw [poly_comm _ _ (by rw [count_true_replicate_false, count_true_replicate_false])]

/-- The coefficients do not depend on which solution of the relations of Hogancamp and Mellit
is expanded: every admissible assignment has the coefficients of the family `p(v, w)`. -/
theorem expansionCoeff_admissible
    (p : (v w : List Bool) → v.count true = w.count true → FractionRing (MvPolynomial (Fin 3) ℚ))
    (hp : IsAdmissible p) (v w : List Bool) (h : v.count true = w.count true) (i j k : ℤ) :
    expansionCoeff (p v w h) i j k = expansionCoeff (poly v w) i j k := by
  rw [hp.eq_poly]

/-! ### Example 4.7: the coloured unknot and the denominators `1 - q t⁻ᵐ` -/

/-- The denominators `1 - q t^{1 - l}` of Example 4.7 of the source.  For every natural number
`m` the monomial `q t⁻ᵐ = Q^(2 m + 2) T^(-2 m)` has a positive exponent of `Q`, so
`(1 - q t⁻ᵐ)⁻¹` expands as the sum of all the powers of `q t⁻ᵐ`: the coefficient of the `n`-th
power is `1`, and all other coefficients vanish. -/
theorem expansionCoeff_inv_one_sub_q_mul_inv_t_pow (m : ℕ) :
    (∀ n : ℕ, expansionCoeff (1 - qVar * tVar⁻¹ ^ m)⁻¹ ((2 * m + 2) * n) 0 (-(2 * m * n)) = 1) ∧
      ∀ i j k : ℤ, (∀ n : ℕ, ¬ (i = (2 * m + 2) * n ∧ j = 0 ∧ k = -(2 * m * n))) →
        expansionCoeff (1 - qVar * tVar⁻¹ ^ m)⁻¹ i j k = 0 := by
  classical
  rw [variables_eq.1, variables_eq.2.1]
  have hg : (toLex (2, toLex (0, 0)) + m • toLex (2, toLex (0, -2)) : ℤ ×ₗ ℤ ×ₗ ℤ) =
      toLex (2 * (m : ℤ) + 2, toLex (0, -(2 * (m : ℤ)))) := by
    change toLex ((2 : ℤ) + m • (2 : ℤ), toLex ((0 : ℤ) + m • (0 : ℤ), (0 : ℤ) + m • (-2 : ℤ))) = _
    simp only [nsmul_eq_mul, mul_zero, add_zero, zero_add, mul_neg]
    rw [mul_comm (m : ℤ) 2, add_comm]
  have hpos : (0 : ℤ ×ₗ ℤ ×ₗ ℤ) < toLex (2 * (m : ℤ) + 2, toLex (0, -(2 * (m : ℤ)))) :=
    Prod.Lex.toLex_lt_toLex.2 (Or.inl (by positivity))
  have hexp : expansion (1 - q * t⁻¹ ^ m)⁻¹ =
      (1 - HahnSeries.single (toLex (2 * (m : ℤ) + 2, toLex (0, -(2 * (m : ℤ))))) (1 : ℚ))⁻¹ := by
    rw [map_inv₀, map_sub, map_one, map_mul, map_pow, expansion_q, expansion_inv_t,
      HahnSeries.single_pow, one_pow, HahnSeries.single_mul_single, mul_one, hg]
  have key : ∀ n : ℕ, (n • toLex (2 * (m : ℤ) + 2, toLex (0, -(2 * (m : ℤ)))) : ℤ ×ₗ ℤ ×ₗ ℤ) =
      toLex ((2 * (m : ℤ) + 2) * n, toLex (0, -(2 * (m : ℤ) * n))) := by
    intro n
    change toLex (n • (2 * (m : ℤ) + 2), toLex (n • (0 : ℤ), n • (-(2 * (m : ℤ))))) = _
    simp only [nsmul_eq_mul, mul_zero, mul_neg]
    rw [mul_comm (n : ℤ) (2 * (m : ℤ) + 2), mul_comm (n : ℤ) (2 * (m : ℤ))]
  refine ⟨fun n => ?_, fun i j k h => ?_⟩
  · rw [expansionCoeff, hexp, HahnSeries.coeff_inv_one_sub_single hpos]
    exact if_pos ⟨n, (key n).symm⟩
  · rw [expansionCoeff, hexp, HahnSeries.coeff_inv_one_sub_single hpos]
    refine if_neg ?_
    rintro ⟨n, hn⟩
    rw [key] at hn
    have h1 := congrArg (fun x => (ofLex x).1) hn
    have h2 := congrArg (fun x => (ofLex (ofLex x).2).1) hn
    have h3 := congrArg (fun x => (ofLex (ofLex x).2).2) hn
    simp only [ofLex_toLex] at h1 h2 h3
    exact h n ⟨h1, h2, h3⟩

/-- The second denominator of Example 4.7: `(1 - q t⁻¹)⁻¹ = 1 + Q⁴ T⁻² + Q⁸ T⁻⁴ + ⋯`, with no
term `Q²`, `Q⁴ T²` or `Q⁻⁴ T²`. -/
theorem expansionCoeff_inv_one_sub_q_mul_inv_t :
    expansionCoeff (1 - qVar * tVar⁻¹)⁻¹ 0 0 0 = 1 ∧
      expansionCoeff (1 - qVar * tVar⁻¹)⁻¹ 4 0 (-2) = 1 ∧
      expansionCoeff (1 - qVar * tVar⁻¹)⁻¹ 8 0 (-4) = 1 ∧
      expansionCoeff (1 - qVar * tVar⁻¹)⁻¹ 2 0 0 = 0 ∧
      expansionCoeff (1 - qVar * tVar⁻¹)⁻¹ 4 0 2 = 0 ∧
      expansionCoeff (1 - qVar * tVar⁻¹)⁻¹ (-4) 0 2 = 0 := by
  obtain ⟨h1, h0⟩ := expansionCoeff_inv_one_sub_q_mul_inv_t_pow 1
  rw [pow_one] at h1 h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using h1 0
  · simpa using h1 1
  · have := h1 2
    norm_num at this
    exact this
  · exact h0 2 0 0 fun n ⟨h, _, h'⟩ => by push_cast at h h'; omega
  · exact h0 4 0 2 fun n ⟨h, _, h'⟩ => by push_cast at h h'; omega
  · exact h0 (-4) 0 2 fun n ⟨h, _, h'⟩ => by push_cast at h h'; omega

/-- Dividing by `1 - q t⁻¹`, the second denominator of Example 4.7, sums the coefficients along
the powers of `q t⁻¹ = Q⁴ T⁻²`. -/
theorem expansionCoeff_div_one_sub_q_mul_inv_t (x : FractionRing (MvPolynomial (Fin 3) ℚ))
    (i j k : ℤ) :
    expansionCoeff (x / (1 - qVar * tVar⁻¹)) i j k =
      expansionCoeff x i j k + expansionCoeff (x / (1 - qVar * tVar⁻¹)) (i - 4) j (k + 2) := by
  rw [variables_eq.1, variables_eq.2.1]
  have hpos : (0 : ℤ ×ₗ ℤ ×ₗ ℤ) < toLex (4, toLex (0, -2)) := by decide
  have hexp : expansion (x / (1 - q * t⁻¹)) =
      expansion x * (1 - HahnSeries.single (toLex (4, toLex (0, -2))) (1 : ℚ))⁻¹ := by
    rw [map_div₀, map_sub, map_one, map_mul, expansion_q, expansion_inv_t,
      HahnSeries.single_mul_single, mul_one, div_eq_mul_inv]
    rfl
  rw [expansionCoeff, expansionCoeff, expansionCoeff, hexp,
    HahnSeries.coeff_mul_inv_one_sub_single _ hpos]
  congr 2
  change toLex (i - 4, toLex (j - 0, k - -2)) = _
  rw [sub_zero, sub_neg_eq_add]

/-- The rational function that Example 4.7 of Hogancamp and Mellit gives, for `l = 2`, for the
graded rank of the homology of the unknot coloured by the second symmetric power. -/
noncomputable def symTwoUnknot : FractionRing (MvPolynomial (Fin 3) ℚ) :=
  (1 + aVar) * (tVar + aVar) / (1 - qVar) / (1 - qVar * tVar⁻¹)

/-- Example 4.7 of the source for `l = 2`: the expansion of
`(1 + a)(t + a) / ((1 - q)(1 - q t⁻¹))` has no power of `Q` below `Q⁻⁴`. -/
theorem expansionCoeff_symTwoUnknot_eq_zero (i j k : ℤ) (hi : i < -4) :
    expansionCoeff symTwoUnknot i j k = 0 := by
  classical
  let L : AddSubmonoid (ℤ ×ₗ ℤ ×ₗ ℤ) :=
    { carrier := {g | 0 ≤ (ofLex g).1}
      zero_mem' := le_refl (0 : ℤ)
      add_mem' := fun {x y} hx hy => by
        show (0 : ℤ) ≤ (ofLex x).1 + (ofLex y).1
        exact add_nonneg hx hy }
  have h4 : (0 : ℤ ×ₗ ℤ ×ₗ ℤ) < toLex (4, toLex (0, -2)) := by decide
  have hq : expansion q ∈ HahnSeries.coeffSubsemiring (⊤ : Subsemiring ℚ) L := by
    rw [expansion_q]
    exact HahnSeries.single_mem_coeffSubsemiring trivial (by show (0 : ℤ) ≤ 2; norm_num)
  have hqt : expansion (q * t) ∈ HahnSeries.coeffSubsemiring (⊤ : Subsemiring ℚ) L := by
    rw [map_mul, expansion_q, expansion_t, HahnSeries.single_mul_single]
    exact HahnSeries.single_mem_coeffSubsemiring trivial (by show (0 : ℤ) ≤ 2 + -2; norm_num)
  have hqa : expansion (q * a) ∈ HahnSeries.coeffSubsemiring (⊤ : Subsemiring ℚ) L := by
    rw [map_mul, expansion_q, expansion_a, HahnSeries.single_mul_single]
    exact HahnSeries.single_mem_coeffSubsemiring trivial (by show (0 : ℤ) ≤ 2 + -2; norm_num)
  have hinv : expansion (1 - q)⁻¹ ∈ HahnSeries.coeffSubsemiring (⊤ : Subsemiring ℚ) L := by
    rw [expansion_inv_one_sub_q]
    exact HahnSeries.inv_one_sub_single_mem_coeffSubsemiring exponent_q_pos
      (by show (0 : ℤ) ≤ 2; norm_num)
  have hinv' : expansion (1 - q * t⁻¹)⁻¹ ∈
      HahnSeries.coeffSubsemiring (⊤ : Subsemiring ℚ) L := by
    rw [map_inv₀, map_sub, map_one, map_mul, expansion_q, expansion_inv_t,
      HahnSeries.single_mul_single, mul_one]
    exact HahnSeries.inv_one_sub_single_mem_coeffSubsemiring h4 (by show (0 : ℤ) ≤ 2 + 2; norm_num)
  have hy : q * (q * symTwoUnknot) =
      (q + q * a) * (q * t + q * a) * (1 - q)⁻¹ * (1 - q * t⁻¹)⁻¹ := by
    unfold symTwoUnknot
    rw [variables_eq.1, variables_eq.2.1, variables_eq.2.2, div_eq_mul_inv, div_eq_mul_inv]
    ring
  have hmem : expansion (q * (q * symTwoUnknot)) ∈
      HahnSeries.coeffSubsemiring (⊤ : Subsemiring ℚ) L := by
    rw [hy, map_mul, map_mul, map_mul, map_add, map_add]
    exact mul_mem (mul_mem (mul_mem (add_mem hq hqa) (add_mem hqt hqa)) hinv) hinv'
  have hc : expansionCoeff symTwoUnknot i j k =
      expansionCoeff (q * (q * symTwoUnknot)) (i + 4) j k := by
    rw [expansionCoeff_q_mul, expansionCoeff_q_mul]
    congr 1
    ring
  rw [hc]
  by_contra hne
  have h0 : (0 : ℤ) ≤ i + 4 := (hmem (toLex (i + 4, toLex (j, k)))).2 hne
  omega

/-- The coefficients of `(1 + a)(t + a) / (1 - q)`, the graded rank of Example 4.7 for `l = 2`
without its second denominator. -/
theorem expansionCoeff_symTwoUnknot_numerator (i j k : ℤ) :
    expansionCoeff ((1 + aVar) * (tVar + aVar) / (1 - qVar)) i j k =
      (if (-2 ≤ i ∧ Even i) ∧ j = 0 ∧ k = 2 then 1 else 0) +
        (if (-2 ≤ i ∧ Even i) ∧ j = 1 ∧ k = 0 then 1 else 0) +
        (if (-4 ≤ i ∧ Even i) ∧ j = 1 ∧ k = 2 then 1 else 0) +
        (if (-4 ≤ i ∧ Even i) ∧ j = 2 ∧ k = 0 then 1 else 0) := by
  rw [variables_eq.1, variables_eq.2.1, variables_eq.2.2]
  have h : (1 + a) * (t + a) / (1 - q) =
      q ^ 0 * t ^ (1 : ℤ) * a ^ 0 * (1 - q)⁻¹ ^ (0 + 1) +
        q ^ 0 * t ^ (0 : ℤ) * a ^ 1 * (1 - q)⁻¹ ^ (0 + 1) +
        q ^ 0 * t ^ (1 : ℤ) * a ^ 1 * (1 - q)⁻¹ ^ (0 + 1) +
        q ^ 0 * t ^ (0 : ℤ) * a ^ 2 * (1 - q)⁻¹ ^ (0 + 1) := by
    simp only [pow_zero, zpow_zero, pow_one, zero_add, one_mul, zpow_one]
    rw [div_eq_mul_inv]
    ring
  rw [h]
  simp only [expansionCoeff_add, expansionCoeff_monomial_mul_inv_one_sub_q_pow]
  norm_num

/-- Example 4.7 of the source for `l = 2`: coefficients of the graded rank
`(1 + a)(t + a) / ((1 - q)(1 - q t⁻¹))` of the unknot coloured by the second symmetric power.
The terms with the lowest power of `Q` are `a t = Q⁻⁴ A T²` and `a² = Q⁻⁴ A²`; the term
`t = Q⁻² T²` has coefficient `1`; the coefficient of `A` is `2`, from `a q` and from
`(a t)(q t⁻¹)`; the coefficient of `Q²` is `1`, from `t (q t⁻¹)`; and there is no constant
term. -/
theorem expansionCoeff_symTwoUnknot :
    expansionCoeff symTwoUnknot (-4) 1 2 = 1 ∧ expansionCoeff symTwoUnknot (-4) 2 0 = 1 ∧
      expansionCoeff symTwoUnknot (-2) 0 2 = 1 ∧ expansionCoeff symTwoUnknot 0 1 0 = 2 ∧
      expansionCoeff symTwoUnknot 2 0 0 = 1 ∧ expansionCoeff symTwoUnknot 0 0 0 = 0 := by
  have hrec : ∀ i j k : ℤ, expansionCoeff symTwoUnknot i j k =
      expansionCoeff ((1 + aVar) * (tVar + aVar) / (1 - qVar)) i j k +
        expansionCoeff symTwoUnknot (i - 4) j (k + 2) := fun i j k =>
    expansionCoeff_div_one_sub_q_mul_inv_t _ i j k
  have hz := expansionCoeff_symTwoUnknot_eq_zero
  have h1 : expansionCoeff symTwoUnknot (-4) 1 2 = 1 := by
    rw [hrec, hz _ _ _ (by norm_num), expansionCoeff_symTwoUnknot_numerator]
    norm_num [Int.even_iff]
  have h2 : expansionCoeff symTwoUnknot (-4) 2 0 = 1 := by
    rw [hrec, hz _ _ _ (by norm_num), expansionCoeff_symTwoUnknot_numerator]
    norm_num [Int.even_iff]
  have h3 : expansionCoeff symTwoUnknot (-2) 0 2 = 1 := by
    rw [hrec, hz _ _ _ (by norm_num), expansionCoeff_symTwoUnknot_numerator]
    norm_num [Int.even_iff]
  have h4 : expansionCoeff symTwoUnknot (-4) 0 2 = 0 := by
    rw [hrec, hz _ _ _ (by norm_num), expansionCoeff_symTwoUnknot_numerator]
    norm_num [Int.even_iff]
  refine ⟨h1, h2, h3, ?_, ?_, ?_⟩
  · rw [hrec, expansionCoeff_symTwoUnknot_numerator]
    norm_num [Int.even_iff, h1]
  · rw [hrec, expansionCoeff_symTwoUnknot_numerator]
    norm_num [Int.even_iff, h3]
  · rw [hrec, expansionCoeff_symTwoUnknot_numerator]
    norm_num [Int.even_iff, h4]

/-! ### Outside the semiring -/

/-- The constant `-1` has a negative coefficient. -/
theorem expansionCoeff_neg_one : expansionCoeff (-1) 0 0 0 = -1 := by
  rw [expansionCoeff_neg, expansionCoeff_one]
  simp

/-- `(1 - t)⁻¹` does not expand as the sum of the powers of `t`: the monomial `t = Q⁻² T²` has
a negative exponent of `Q`, so in the Hahn series `(1 - t)⁻¹ = -t⁻¹ - t⁻² - ⋯`. -/
theorem expansionCoeff_inv_one_sub_t :
    expansionCoeff (1 - tVar)⁻¹ 0 0 0 = 0 ∧ expansionCoeff (1 - tVar)⁻¹ 2 0 (-2) = -1 := by
  classical
  rw [variables_eq.2.1]
  have ht := t_ne_zero
  have h : (1 - t)⁻¹ = -(t⁻¹ * (1 - t⁻¹)⁻¹) := by
    have h1 : 1 - t⁻¹ = -(t⁻¹ * (1 - t)) := by
      rw [mul_sub, mul_one, inv_mul_cancel₀ ht, neg_sub]
    rw [h1, inv_neg, mul_inv, inv_inv, mul_neg, neg_neg, ← mul_assoc, inv_mul_cancel₀ ht, one_mul]
  have hpos : (0 : ℤ ×ₗ ℤ ×ₗ ℤ) < toLex (2, toLex (0, -2)) := by decide
  have hexp : expansion (1 - t⁻¹)⁻¹ =
      (1 - HahnSeries.single (toLex (2, toLex (0, -2))) (1 : ℚ))⁻¹ := by
    rw [map_inv₀, map_sub, map_one, expansion_inv_t]
  rw [h, expansionCoeff_neg, expansionCoeff_neg, expansionCoeff_inv_t_mul,
    expansionCoeff_inv_t_mul, expansionCoeff, expansionCoeff, hexp,
    HahnSeries.coeff_inv_one_sub_single hpos, HahnSeries.coeff_inv_one_sub_single hpos]
  constructor
  · rw [if_neg, neg_zero]
    rintro ⟨n, hn⟩
    have h1 := congrArg (fun x => (ofLex x).1) hn
    have h3 := congrArg (fun x => (ofLex (ofLex x).2).2) hn
    change (0 : ℤ) - 2 = n • (2 : ℤ) at h1
    simp only [nsmul_eq_mul] at h1
    omega
  · rw [if_pos]
    exact ⟨0, by rw [zero_smul]; rfl⟩

end HogancampMellit
