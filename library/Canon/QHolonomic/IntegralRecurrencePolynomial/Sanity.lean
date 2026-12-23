import Canon.QHolonomic.IntegralRecurrencePolynomial
import Canon.Lemmas.ColoredJones.TrefoilSum
import Canon.Lemmas.QHolonomic.IntegralRecurrence

/-!
# Tests for recurrence polynomials with integer Laurent coefficients

* Units: the multiples of a recurrence polynomial by `±t^a` are recurrence polynomials; a
  multiple by a constant that is not a unit of `ℤ[t, t⁻¹]`, such as `2`, or by `M - 1` is not.
* Generation: every operator that annihilates the function is a left multiple of a recurrence
  polynomial in the localised torus.
* Against `QHolonomic.IsRecurrencePolynomial`: when `ℤ[t, t⁻¹]` is a subring of the ground ring
  the notion is the recurrence polynomial normalised over that subring; in the sources' setting
  its image is the recurrence polynomial normalised over `K[t, t⁻¹]`, up to the units there.
* The unknot: over every domain in which `t` has infinite order, the sequence of quantum
  integers, written out as a sum and by the closed formula
  `(t ^ (2 * n) - t ^ (-(2 * n))) / (t² - t⁻²)`, has the recurrence polynomial
  `t² (M² - 1) L - (t⁴ M² - 1)`; it annihilates the sequence.
* What fails: the constant `1`, the three-term recurrence with constant coefficients, twice a
  polynomial, a multiple by `M - 1`; for the zero function `L` and `M`.
* The sources' setting `ℤ[t, t⁻¹]` inside `K[t, t⁻¹]` for a field `K` of characteristic zero
  such as `ℂ`: the variable is sent to the variable and the map is injective; a recurrence
  polynomial is described by the values of the function alone; the recurrence polynomials of one
  function differ by a sign and a power of `t`; the constant coefficient does not vanish; a
  function with values in `ℤ[t, t⁻¹]` has a recurrence polynomial exactly when its recurrence
  ideal is not zero; the recurrence polynomials of the zero function are the units `±t^a`; a
  function with infinitely many nonzero values is annihilated by no nonzero polynomial in `M`
  alone, and its recurrence polynomials have positive degree in `L`.
* The unknot there: every recurrence polynomial has degree `1` in `L` and becomes
  `(M² - 1) (L - 1)` up to sign at `t = -1`.
* The right-handed trefoil: the operator
  `(t⁴ M¹⁰ - M⁶) L² - (t² M¹⁰ + t⁻¹⁸ - t⁻¹⁰ M⁶ - t⁻¹⁴ M⁴) L + (t⁻¹⁶ - t⁻⁴ M⁴)` of the source is a
  recurrence polynomial of its coloured Jones function, given by the formula of the source and
  by the braid word `σ₀³`; every recurrence polynomial of that function has degree `2` in `L`,
  annihilates the function, and at `t = -1` becomes `(M⁴ - 1) (L - 1) (L M⁶ + 1)` up to sign.
* The function supported at `0`, whose recurrence polynomial `1` does not annihilate it: in
  general a recurrence polynomial annihilates the function only after multiplication by a
  nonzero polynomial in `M`.
* Over `ℚ` at `t = 2`, outside the sources' setting: the polynomial of the unknot is a
  recurrence polynomial of `n ↦ (4 ^ n - 4 ^ (-n)) / (4 - 1 / 4)`, the constant `1` and twice the
  polynomial are not; the constant `1` is a recurrence polynomial of the function supported
  at `0`.
-/

namespace QHolonomic

open Polynomial

open LaurentPolynomial (T)

open scoped LaurentPolynomial

section General

variable {R : Type*} [CommRing R] [IsDomain R]

/-- The multiples of a recurrence polynomial by a power of `t` and by its negative are recurrence
polynomials. -/
theorem IsIntegralRecurrencePolynomial.T_mul {t : Rˣ} {f : ℤ → R} {α : ℤ[T;T⁻¹][X][X]}
    (h : IsIntegralRecurrencePolynomial t f α) (a : ℤ) :
    IsIntegralRecurrencePolynomial t f (C (C (T a)) * α) ∧
      IsIntegralRecurrencePolynomial t f (-(C (C (T a)) * α)) := by
  constructor
  · have h1 := h.unit_mul (LaurentPolynomial.isUnit_T (R := ℤ) a).unit
    rwa [IsUnit.unit_spec] at h1
  · have h1 := h.unit_mul (-(LaurentPolynomial.isUnit_T (R := ℤ) a).unit)
    have e : C (C ((-(LaurentPolynomial.isUnit_T (R := ℤ) a).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) * α =
        -(C (C (T a)) * α) := by
      rw [Units.val_neg, IsUnit.unit_spec, map_neg, map_neg]
      ring
    rwa [e] at h1

/-- A multiple `c α` by a constant `c` of `ℤ[t, t⁻¹]` is a recurrence polynomial only if `c` is a
unit: a constant that is not a unit is a common divisor of the coefficients. -/
theorem IsIntegralRecurrencePolynomial.isUnit_of_C_mul {t : Rˣ} {f : ℤ → R} {α : ℤ[T;T⁻¹][X][X]}
    {c : ℤ[T;T⁻¹]} (h : IsIntegralRecurrencePolynomial t f (C (C c) * α)) : IsUnit c :=
  Polynomial.isUnit_C.mp (h.2.1 (C c) (Dvd.intro _ rfl))

/-- Twice a polynomial is not a recurrence polynomial of any function: the constant `2` is not a
unit of `ℤ[t, t⁻¹]`. -/
theorem not_isIntegralRecurrencePolynomial_two_mul (t : Rˣ) (f : ℤ → R) (α : ℤ[T;T⁻¹][X][X]) :
    ¬ IsIntegralRecurrencePolynomial t f (C (C 2) * α) := by
  intro h
  have h2 : IsUnit (2 : ℤ) := by
    have h' := h.isUnit_of_C_mul.map (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ))
    rwa [map_ofNat] at h'
  rw [Int.isUnit_iff] at h2
  omega

/-- A multiple by `M - 1` has coefficients with the common factor `M - 1`: it is not a recurrence
polynomial of any function. -/
theorem not_isIntegralRecurrencePolynomial_C_X_sub_one_mul (t : Rˣ) (f : ℤ → R)
    (α : ℤ[T;T⁻¹][X][X]) : ¬ IsIntegralRecurrencePolynomial t f (C (X - 1) * α) := by
  intro h
  have h1 := h.2.1 (X - 1) (Dvd.intro _ rfl)
  rw [← C_1] at h1
  exact Polynomial.not_isUnit_X_sub_C 1 h1

/-- A recurrence polynomial generates the extension of the recurrence ideal to the localised
quantum torus: every operator that annihilates the function is a left multiple of the recurrence
polynomial there. -/
theorem IsIntegralRecurrencePolynomial.exists_eq_mul {t : Rˣ} {f : ℤ → R} {α : ℤ[T;T⁻¹][X][X]}
    (h : IsIntegralRecurrencePolynomial t f α) {P : Skein.QuantumTorus R t Skein.detForm}
    (hP : P ∈ recurrenceIdeal t f) :
    ∃ Y : LocalizedTorus R t, LocalizedTorus.ofTorus t P =
      Y * LocalizedTorus.ofTorus t (polynomialOperator t
        (α.map (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom R) t)))) := by
  have h1 : LocalizedTorus.ofTorus t P ∈
      Ideal.map (LocalizedTorus.ofTorus t) (recurrenceIdeal t f) := Ideal.mem_map_of_mem _ hP
  have h2 : Ideal.span {LocalizedTorus.ofTorus t (polynomialOperator t
      (α.map (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom R) t))))} =
      Ideal.map (LocalizedTorus.ofTorus t) (recurrenceIdeal t f) := h.1
  rw [← h2] at h1
  obtain ⟨Y, hY⟩ := Ideal.mem_span_singleton'.mp h1
  exact ⟨Y, hY.symm⟩

/-- Against the recurrence polynomials with coefficients normalised over a subring of the ground
ring: if `ℤ[t, t⁻¹]` is a subring of `R`, an algebra acting faithfully whose variable is the unit
`t` of `R`, the recurrence polynomials with integer coefficients are the recurrence polynomials
`QHolonomic.IsRecurrencePolynomial` normalised over that subring. -/
theorem isIntegralRecurrencePolynomial_iff_isRecurrencePolynomial [Algebra ℤ[T;T⁻¹] R]
    [FaithfulSMul ℤ[T;T⁻¹] R] {t : Rˣ} (ht : algebraMap ℤ[T;T⁻¹] R (T 1) = t) (f : ℤ → R)
    (α : ℤ[T;T⁻¹][X][X]) :
    IsIntegralRecurrencePolynomial t f α ↔ IsRecurrencePolynomial t f α := by
  have hs : ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]) = T 1 := IsUnit.unit_spec _
  have hmap : LaurentPolynomial.eval₂ (Int.castRingHom R) t = algebraMap ℤ[T;T⁻¹] R := by
    apply RingHom.ext
    intro p
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | C_mul_T k a =>
      have hu : Units.map (algebraMap ℤ[T;T⁻¹] R : ℤ[T;T⁻¹] →* R)
          (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit = t :=
        Units.ext (by rw [Units.coe_map, hs]; exact ht)
      have hT : algebraMap ℤ[T;T⁻¹] R (T k) = ((t ^ k : Rˣ) : R) := by
        rw [← laurent_val_zpow _ hs k, ← hu, ← map_zpow, Units.coe_map]
        rfl
      rw [LaurentPolynomial.eval₂_C_mul_T, map_mul, hT, eq_intCast]
      congr 1
      exact (map_intCast (algebraMap ℤ[T;T⁻¹] R) a).symm.trans
        (congrArg _ (map_intCast (LaurentPolynomial.C : ℤ →+* ℤ[T;T⁻¹]) a).symm)
  rw [IsIntegralRecurrencePolynomial, IsRecurrencePolynomial, hmap]

/-- The polynomial `t² (M² - 1) L - (t⁴ M² - 1)` over `ℤ[t, t⁻¹][M]` is the polynomial of the
unknot of the lemmas on generators, at the variable of `ℤ[t, t⁻¹]`. -/
theorem unknotPoly_int :
    (C (C (T 2) * (X ^ 2 - 1)) * X - C (C (T 4) * X ^ 2 - 1) : ℤ[T;T⁻¹][X][X]) =
      unknotPoly (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit := by
  rw [unknotPoly, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, IsUnit.unit_spec,
    LaurentPolynomial.T_pow, LaurentPolynomial.T_pow]
  norm_num

/-- The unknot. If `t` has infinite order in the domain `R`, the operator
`t² (M² - 1) L - (t⁴ M² - 1)` is a recurrence polynomial of the coloured Jones function
`n ↦ [n]` of the unknot, the sequence of quantum integers in `t²`:
`[n] = t ^ (2 * (n - 1)) + t ^ (2 * (n - 3)) + ⋯ + t ^ (-2 * (n - 1))` for `n ≥ 0` and
`[-n] = -[n]`. -/
theorem isIntegralRecurrencePolynomial_unknot (t : Rˣ) (ht : ∀ k : ℤ, t ^ k = 1 → k = 0) :
    IsIntegralRecurrencePolynomial t
      (fun n : ℤ => (n.sign : R) *
        ∑ k ∈ Finset.range n.natAbs, (((t ^ 2) ^ ((n.natAbs : ℤ) - 1 - 2 * (k : ℤ)) : Rˣ) : R))
      (C (C (T 2) * (X ^ 2 - 1)) * X - C (C (T 4) * X ^ 2 - 1)) := by
  have hs : ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]) = T 1 := IsUnit.unit_spec _
  rw [unknotPoly_int]
  apply isIntegralRecurrencePolynomial_of_map
  · exact unknotPoly_isPrimitive _ fun h => by
      have := laurent_zpow_eq_one _ hs (k := 4) (by exact_mod_cast h)
      omega
  · rw [unknotPoly_map_eval₂_intCast _ hs t]
    exact (isRecurrencePolynomial_iff_generatesRecurrence t _ _).mpr
      ⟨(generatesRecurrence_iff_span_ofPolynomial t _ _).mpr (span_unknotPoly t ht),
        unknotPoly_isPrimitive t (fun h => by have := ht 4 (by exact_mod_cast h); omega),
        fun β hβ => natDegree_le_of_span_eq t (unknotPoly_coeff_zero_ne_zero t)
          ((span_unknotPoly t ht).trans
            ((generatesRecurrence_iff_span_ofPolynomial t _ β).mp hβ).symm)⟩

/-- The zero function is annihilated by every operator: the constant `1` is a recurrence
polynomial of it. -/
theorem isIntegralRecurrencePolynomial_zero_one (t : Rˣ) :
    IsIntegralRecurrencePolynomial t (0 : ℤ → R) (1 : ℤ[T;T⁻¹][X][X]) := by
  apply isIntegralRecurrencePolynomial_of_map isPrimitive_one
  rw [Polynomial.map_one, isRecurrencePolynomial_iff_forall_eval]
  refine ⟨isPrimitive_one, ⟨1, one_ne_zero, fun n => ?_⟩, fun γ _ hdeg => ?_⟩
  · simp [Polynomial.sum]
  · rw [natDegree_one] at hdeg
    omega

/-- The shift `L` generates the same ideal as `1` and is primitive, but it is not a recurrence
polynomial of the zero function: its degree is not the least possible. -/
theorem not_isIntegralRecurrencePolynomial_zero_X (t : Rˣ) :
    ¬ IsIntegralRecurrencePolynomial t (0 : ℤ → R) (X : ℤ[T;T⁻¹][X][X]) := by
  intro h
  have h1 := h.2.2 1 (by simpa using (isIntegralRecurrencePolynomial_zero_one t).1)
  rw [Polynomial.map_X, natDegree_X, natDegree_one] at h1
  omega

/-- The variable `M` generates the same ideal as `1` and has degree `0` in `L`, but it is not a
recurrence polynomial of the zero function: it is not primitive. -/
theorem not_isIntegralRecurrencePolynomial_zero_C_X (t : Rˣ) :
    ¬ IsIntegralRecurrencePolynomial t (0 : ℤ → R) (C X : ℤ[T;T⁻¹][X][X]) := fun h =>
  Polynomial.not_isUnit_X (h.2.1 X dvd_rfl)

/-- The function with the single nonzero value `1` at `0` is annihilated by `M - 1`, which is
invertible in the localised torus: its recurrence polynomial is `1`, although `1` does not
annihilate it. A recurrence polynomial annihilates the function only up to a factor in `M`. -/
theorem isIntegralRecurrencePolynomial_single (t : Rˣ) :
    IsIntegralRecurrencePolynomial t (Pi.single 0 1 : ℤ → R) (1 : ℤ[T;T⁻¹][X][X]) ∧
      polynomialOperator t 1 ∉ recurrenceIdeal t (Pi.single 0 1 : ℤ → R) := by
  have hsum : ∀ n : ℤ, ((1 : R[X][X]).sum fun j a => a.eval ((t ^ (2 * n) : Rˣ) : R) *
      (Pi.single 0 1 : ℤ → R) (n + j)) = (Pi.single 0 1 : ℤ → R) n := by
    intro n
    rw [← C_1, Polynomial.sum_C_index (by rw [eval_zero, zero_mul]), eval_one, one_mul,
      Nat.cast_zero, add_zero]
  constructor
  · apply isIntegralRecurrencePolynomial_of_map isPrimitive_one
    rw [Polynomial.map_one, isRecurrencePolynomial_iff_forall_eval]
    have hne : (X - 1 : R[X]) ≠ 0 := by
      rw [← C_1]
      exact X_sub_C_ne_zero 1
    refine ⟨isPrimitive_one, ⟨X - 1, hne, fun n => ?_⟩, fun γ _ hdeg => ?_⟩
    · rw [hsum]
      by_cases hn : n = 0
      · subst hn
        simp
      · rw [Pi.single_eq_of_ne hn, mul_zero]
    · rw [natDegree_one] at hdeg
      omega
  · rw [show polynomialOperator t (1 : R[X][X]) = polyOp t 1 from rfl,
      polyOp_mem_recurrenceIdeal_iff]
    intro h
    have h0 := h 0
    rw [hsum, Pi.single_eq_same] at h0
    exact one_ne_zero h0

/-! In the remaining tests of this section the coloured Jones function of the unknot is given by
the closed formula of the sources: `t` has infinite order and `f` is a function with
`f n = (t ^ (2 * n) - t ^ (-(2 * n))) / (t² - t⁻²)` for every integer `n`, the division being
written as a multiplication. -/

variable {t : Rˣ} {f : ℤ → R} (ht : ∀ k : ℤ, t ^ k = 1 → k = 0)
  (hf : ∀ n : ℤ, (((t ^ 2 : Rˣ) : R) - ((t ^ (-2 : ℤ) : Rˣ) : R)) * f n =
    ((t ^ (2 * n) : Rˣ) : R) - ((t ^ (-(2 * n)) : Rˣ) : R))
include ht hf

/-- The unknot by the closed formula: `t² (M² - 1) L - (t⁴ M² - 1)` is a recurrence polynomial of
the function `n ↦ (t ^ (2 * n) - t ^ (-(2 * n))) / (t² - t⁻²)`. -/
theorem isIntegralRecurrencePolynomial_of_sub_mul_eq :
    IsIntegralRecurrencePolynomial t f
      (C (C (T 2) * (X ^ 2 - 1)) * X - C (C (T 4) * X ^ 2 - 1)) := by
  rw [eq_unknotSeq_of_sub_mul_eq t (fun h => by have := ht 4 (by exact_mod_cast h); omega) hf]
  exact isIntegralRecurrencePolynomial_unknot t ht

/-- Every recurrence polynomial of the unknot, read in `R[M][L]`, has degree `1` in `L`. -/
theorem IsIntegralRecurrencePolynomial.natDegree_map_unknot {α : ℤ[T;T⁻¹][X][X]}
    (h : IsIntegralRecurrencePolynomial t f α) :
    (α.map (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom R) t))).natDegree = 1 := by
  have hs : ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]) = T 1 := IsUnit.unit_spec _
  have hu := isIntegralRecurrencePolynomial_of_sub_mul_eq ht hf
  rw [unknotPoly_int] at hu
  have h1 := h.2.2 _ hu.1
  have h2 := hu.2.2 _ h.1
  rw [unknotPoly_map_eval₂_intCast _ hs t, natDegree_unknotPoly] at h1 h2
  omega

/-- The recurrence polynomial `t² (M² - 1) L - (t⁴ M² - 1)` of the unknot annihilates the
function: the operator `t² (M² - 1) L - (t⁴ M² - 1)` of the quantum torus over `R` lies in the
recurrence ideal. -/
theorem polynomialOperator_unknot_mem :
    polynomialOperator t
        (C (C ((t ^ 2 : Rˣ) : R) * (X ^ 2 - 1)) * X - C (C ((t ^ 4 : Rˣ) : R) * X ^ 2 - 1)) ∈
      recurrenceIdeal t f := by
  rw [eq_unknotSeq_of_sub_mul_eq t (fun h => by have := ht 4 (by exact_mod_cast h); omega) hf]
  exact polyOp_unknotPoly_mem t

/-- The constant polynomial `1` is not a recurrence polynomial of the unknot: no operator of
order `0` generates. -/
theorem not_isIntegralRecurrencePolynomial_unknot_one :
    ¬ IsIntegralRecurrencePolynomial t f (1 : ℤ[T;T⁻¹][X][X]) := by
  intro h
  have h1 := h.natDegree_map_unknot ht hf
  rw [Polynomial.map_one, natDegree_one] at h1
  exact absurd h1 (by norm_num)

/-- The three-term recurrence `[n + 2] - (t² + t⁻²) [n + 1] + [n] = 0` of the quantum integers
has constant coefficients and annihilates the function, but `L² - (t² + t⁻²) L + 1` is not a
recurrence polynomial: its order is not the least possible. -/
theorem not_isIntegralRecurrencePolynomial_unknotSecondOrder :
    polynomialOperator t
          (X ^ 2 - C (C (((t ^ 2 : Rˣ) : R) + (((t ^ 2)⁻¹ : Rˣ) : R))) * X + 1) ∈
        recurrenceIdeal t f ∧
      ¬ IsIntegralRecurrencePolynomial t f (X ^ 2 - C (C (T 2 + T (-2))) * X + 1) := by
  refine ⟨?_, fun h => ?_⟩
  · rw [eq_unknotSeq_of_sub_mul_eq t (fun h => by have := ht 4 (by exact_mod_cast h); omega) hf]
    exact polyOp_unknotSecondOrder_mem t
  · have h1 := h.natDegree_map_unknot ht hf
    have e : (X ^ 2 - C (C (T 2 + T (-2))) * X + 1 : ℤ[T;T⁻¹][X][X]).map
        (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom R) t)) = unknotSecondOrder t := by
      rw [unknotSecondOrder]
      simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_X, Polynomial.coe_mapRingHom, Polynomial.map_pow, Polynomial.map_one,
        map_add, LaurentPolynomial.eval₂_T]
      rw [zpow_ofNat, zpow_neg, zpow_ofNat]
    rw [e, natDegree_unknotSecondOrder] at h1
    exact absurd h1 (by norm_num)

end General

section Laurent

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- In the sources' setting the variable of `ℤ[t, t⁻¹]` is sent to the variable of `K[t, t⁻¹]`:
a power of `t` is read as the same power of `t`. -/
theorem eval₂_intCast_T (t : K[T;T⁻¹]ˣ) (ht : (t : K[T;T⁻¹]) = T 1) (a : ℤ) :
    LaurentPolynomial.eval₂ (Int.castRingHom K[T;T⁻¹]) t (T a) = T a := by
  rw [LaurentPolynomial.eval₂_T, laurent_val_zpow t ht]

omit [CharZero K] in
/-- In the sources' setting an integer Laurent polynomial is read in `K[t, t⁻¹]` coefficient by
coefficient: the map is the inclusion of `ℤ[t, t⁻¹]` into `K[t, t⁻¹]`. -/
theorem coeff_eval₂_intCast (t : K[T;T⁻¹]ˣ) (ht : (t : K[T;T⁻¹]) = T 1) (p : ℤ[T;T⁻¹]) (a : ℤ) :
    (LaurentPolynomial.eval₂ (Int.castRingHom K[T;T⁻¹]) t p).coeff a = ((p.coeff a : ℤ) : K) := by
  rw [eval₂_intCast_eq_mapRingHom t ht, AddMonoidAlgebra.coeff_mapRingHom, eq_intCast]

/-- In the sources' setting no nonzero integer Laurent polynomial is read as zero. -/
theorem eval₂_intCast_eq_zero_iff (t : K[T;T⁻¹]ˣ) (ht : (t : K[T;T⁻¹]) = T 1) (p : ℤ[T;T⁻¹]) :
    LaurentPolynomial.eval₂ (Int.castRingHom K[T;T⁻¹]) t p = 0 ↔ p = 0 :=
  map_eq_zero_iff _ (eval₂_intCast_injective t ht)

/-- A description of recurrence polynomials by the values of the function alone, without the
localised torus: `α = ∑ α_j(M) L^j` over `ℤ[t, t⁻¹][M]` is a recurrence polynomial of
`f : ℤ → K[t, t⁻¹]` if and only if its coefficients have no common divisor other than units, for
some nonzero polynomial `s` the sequence `n ↦ s(t ^ (2 * n)) * ∑ α_j(t ^ (2 * n)) f (n + j)`
vanishes, and no nonzero operator `∑ γ_j(M) L^j` of smaller degree in `L` annihilates `f`. -/
theorem isIntegralRecurrencePolynomial_iff_forall_eval {t : K[T;T⁻¹]ˣ} (ht : (t : K[T;T⁻¹]) = T 1)
    (f : ℤ → K[T;T⁻¹]) (α : ℤ[T;T⁻¹][X][X]) :
    IsIntegralRecurrencePolynomial t f α ↔
      α.IsPrimitive ∧
        (∃ s : K[T;T⁻¹][X], s ≠ 0 ∧ ∀ n : ℤ, s.eval ((t ^ (2 * n) : K[T;T⁻¹]ˣ) : K[T;T⁻¹]) *
          ((α.map (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom K[T;T⁻¹]) t))).sum
            fun j a => a.eval ((t ^ (2 * n) : K[T;T⁻¹]ˣ) : K[T;T⁻¹]) * f (n + j)) = 0) ∧
        ∀ γ : K[T;T⁻¹][X][X], γ ≠ 0 → γ.natDegree < α.natDegree →
          ∃ n : ℤ, (γ.sum fun j a =>
            a.eval ((t ^ (2 * n) : K[T;T⁻¹]ˣ) : K[T;T⁻¹]) * f (n + j)) ≠ 0 := by
  have hdeg : (α.map (mapRingHom
      (LaurentPolynomial.eval₂ (Int.castRingHom K[T;T⁻¹]) t))).natDegree = α.natDegree :=
    Polynomial.natDegree_map_eq_of_injective
      (Polynomial.map_injective _ (eval₂_intCast_injective t ht)) α
  constructor
  · intro h
    have h' := (isRecurrencePolynomial_iff_forall_eval t f _).mp (h.map_laurent ht)
    rw [hdeg] at h'
    exact ⟨h.2.1, h'.2.1, h'.2.2⟩
  · rintro ⟨hprim, hs, hmin⟩
    apply isIntegralRecurrencePolynomial_of_map hprim
    rw [isRecurrencePolynomial_iff_forall_eval, hdeg]
    refine ⟨?_, hs, hmin⟩
    rw [eval₂_intCast_eq_mapRingHom t ht]
    exact isPrimitive_map_int_laurent hprim

/-- The uniqueness of the sources: the recurrence polynomial of a function with values in
`K[t, t⁻¹]` is determined up to a sign and a power of `t`. If `α` is one, the others are the
polynomials `t^a α` and `-t^a α` for integers `a`. -/
theorem IsIntegralRecurrencePolynomial.iff_eq_T_mul {t : K[T;T⁻¹]ˣ} (ht : (t : K[T;T⁻¹]) = T 1)
    {f : ℤ → K[T;T⁻¹]} {α : ℤ[T;T⁻¹][X][X]} (hα : IsIntegralRecurrencePolynomial t f α)
    (β : ℤ[T;T⁻¹][X][X]) :
    IsIntegralRecurrencePolynomial t f β ↔
      ∃ a : ℤ, β = C (C (T a)) * α ∨ β = -(C (C (T a)) * α) := by
  constructor
  · intro hβ
    obtain ⟨u, rfl⟩ := hα.exists_unit_mul (eval₂_intCast_injective t ht) hβ
    obtain ⟨a, ha | ha⟩ := int_laurent_unit_eq u
    · exact ⟨a, Or.inl (by rw [ha])⟩
    · exact ⟨a, Or.inr (by rw [ha, map_neg, map_neg]; ring)⟩
  · rintro ⟨a, rfl | rfl⟩
    · exact (hα.T_mul a).1
    · exact (hα.T_mul a).2

/-- Against the normalisation over the ground ring: the image in `K[t, t⁻¹][M][L]` of a recurrence
polynomial `α` with integer coefficients is a recurrence polynomial
`QHolonomic.IsRecurrencePolynomial` with coefficients normalised over `K[t, t⁻¹]`, and the
recurrence polynomials normalised over `K[t, t⁻¹]` are the multiples of the image of `α` by the
units of `K[t, t⁻¹]`. -/
theorem IsIntegralRecurrencePolynomial.isRecurrencePolynomial_map {t : K[T;T⁻¹]ˣ}
    (ht : (t : K[T;T⁻¹]) = T 1) {f : ℤ → K[T;T⁻¹]} {α : ℤ[T;T⁻¹][X][X]}
    (h : IsIntegralRecurrencePolynomial t f α) :
    IsRecurrencePolynomial t f
        (α.map (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom K[T;T⁻¹]) t))) ∧
      ∀ β : K[T;T⁻¹][X][X], IsRecurrencePolynomial t f β ↔
        ∃ u : K[T;T⁻¹]ˣ, β = C (C (u : K[T;T⁻¹])) *
          α.map (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom K[T;T⁻¹]) t)) := by
  have h' := h.map_laurent ht
  refine ⟨h', fun β => ⟨fun hβ => h'.exists_unit_mul_laurent hβ, ?_⟩⟩
  rintro ⟨u, rfl⟩
  rw [isRecurrencePolynomial_iff_generatesRecurrence] at h' ⊢
  have hu : (C (u : K[T;T⁻¹]) : K[T;T⁻¹][X]) ≠ 0 := C_ne_zero.mpr u.ne_zero
  refine ⟨?_, ?_, ?_⟩
  · exact (generatesRecurrence_iff_span_ofPolynomial t f _).mpr
      ((span_ofPolynomial_C_mul t hu _).trans
        ((generatesRecurrence_iff_span_ofPolynomial t f _).mp h'.1))
  · have hunit : IsUnit (C (C (u : K[T;T⁻¹])) : K[T;T⁻¹][X][X]) :=
      Polynomial.isUnit_C.mpr (Polynomial.isUnit_C.mpr u.isUnit)
    exact fun r hr => h'.2.1 r (hunit.dvd_mul_left.mp hr)
  · intro γ hγ
    rw [Polynomial.natDegree_C_mul hu]
    exact h'.2.2 γ hγ

/-- The constant coefficient of a recurrence polynomial is not zero: a recurrence polynomial is
not divisible by `L`. -/
theorem IsIntegralRecurrencePolynomial.coeff_zero_ne_zero {t : K[T;T⁻¹]ˣ}
    (ht : (t : K[T;T⁻¹]) = T 1) {f : ℤ → K[T;T⁻¹]} {α : ℤ[T;T⁻¹][X][X]}
    (h : IsIntegralRecurrencePolynomial t f α) :
    α.coeff 0 ≠ 0 :=
  h.constantCoeff_ne_zero (eval₂_intCast_injective t ht)

/-- A recurrence polynomial annihilates the function after multiplication by a nonzero
polynomial in `M`. -/
theorem IsIntegralRecurrencePolynomial.exists_mul_mem {t : K[T;T⁻¹]ˣ} (ht : (t : K[T;T⁻¹]) = T 1)
    {f : ℤ → K[T;T⁻¹]} {α : ℤ[T;T⁻¹][X][X]} (h : IsIntegralRecurrencePolynomial t f α) :
    ∃ s : K[T;T⁻¹][X], s ≠ 0 ∧ polynomialOperator t (C s *
      α.map (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom K[T;T⁻¹]) t))) ∈
        recurrenceIdeal t f :=
  (h.map_laurent ht).exists_polyOp_C_mul_mem

/-- Remark 0.1 of the source, in the form in which it holds: a function with infinitely many
nonzero values is annihilated by no polynomial in `M` alone, except zero; and every recurrence
polynomial of such a function has positive degree in `L`. -/
theorem IsIntegralRecurrencePolynomial.natDegree_pos {t : K[T;T⁻¹]ˣ} (ht : (t : K[T;T⁻¹]) = T 1)
    {f : ℤ → K[T;T⁻¹]} {α : ℤ[T;T⁻¹][X][X]} (h : IsIntegralRecurrencePolynomial t f α)
    (hf : {n : ℤ | f n ≠ 0}.Infinite) :
    (∀ s : K[T;T⁻¹][X], polynomialOperator t (C s) ∈ recurrenceIdeal t f → s = 0) ∧
      0 < α.natDegree := by
  have hinj : Set.InjOn (fun n : ℤ => ((t ^ (2 * n) : K[T;T⁻¹]ˣ) : K[T;T⁻¹]))
      {n : ℤ | f n ≠ 0} := by
    intro a _ b _ hab
    have h1 : t ^ (2 * a - 2 * b) = 1 := by
      rw [zpow_sub, Units.ext hab, mul_inv_cancel]
    have := laurent_zpow_eq_one t ht h1
    omega
  have key : ∀ s : K[T;T⁻¹][X], polynomialOperator t (C s) ∈ recurrenceIdeal t f → s = 0 := by
    intro s hs
    rw [show polynomialOperator t (C s) = polyOp t (C s) from rfl,
      polyOp_mem_recurrenceIdeal_iff] at hs
    refine Polynomial.eq_zero_of_infinite_isRoot _ ((hf.image hinj).mono ?_)
    rintro _ ⟨n, hn, rfl⟩
    have h2 := hs n
    rw [Polynomial.sum_C_index (by rw [eval_zero, zero_mul]), Nat.cast_zero, add_zero] at h2
    exact (mul_eq_zero.mp h2).resolve_right hn
  refine ⟨key, ?_⟩
  by_contra hdeg
  obtain ⟨s, hs, hmem⟩ := h.exists_mul_mem ht
  have hα : α = C (α.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
  rw [hα, Polynomial.map_C, ← C_mul] at hmem
  have h0 := key _ hmem
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact hs h1
  · rw [Polynomial.coe_mapRingHom] at h1
    exact h.coeff_zero_ne_zero ht
      ((Polynomial.map_eq_zero_iff (eval₂_intCast_injective t ht)).mp h1)

/-- The recurrence polynomial can be chosen with integer coefficients, as the sources say: a
function with values in `ℤ[t, t⁻¹]`, read in `K[t, t⁻¹]`, has a recurrence polynomial as soon as
its recurrence ideal is not zero, and only then. -/
theorem exists_isIntegralRecurrencePolynomial_iff (t : K[T;T⁻¹]ˣ) (ht : (t : K[T;T⁻¹]) = T 1)
    (g : ℤ → ℤ[T;T⁻¹]) :
    (∃ α : ℤ[T;T⁻¹][X][X], IsIntegralRecurrencePolynomial t
        (fun n => LaurentPolynomial.eval₂ (Int.castRingHom K[T;T⁻¹]) t (g n)) α) ↔
      recurrenceIdeal t
        (fun n => LaurentPolynomial.eval₂ (Int.castRingHom K[T;T⁻¹]) t (g n)) ≠ ⊥ :=
  exists_isIntegralRecurrencePolynomial_iff_ne_bot t ht g

/-- The recurrence polynomials of the zero function are the units of `ℤ[t, t⁻¹]`: the powers of
`t` and their negatives. -/
theorem isIntegralRecurrencePolynomial_zero_iff (t : K[T;T⁻¹]ˣ) (ht : (t : K[T;T⁻¹]) = T 1)
    (α : ℤ[T;T⁻¹][X][X]) :
    IsIntegralRecurrencePolynomial t (0 : ℤ → K[T;T⁻¹]) α ↔
      ∃ a : ℤ, α = C (C (T a)) ∨ α = -C (C (T a : ℤ[T;T⁻¹])) := by
  rw [(isIntegralRecurrencePolynomial_zero_one t).iff_eq_T_mul ht]
  simp only [mul_one]

/-- Every recurrence polynomial of the unknot has degree `1` in `L`. -/
theorem IsIntegralRecurrencePolynomial.natDegree_unknot {t : K[T;T⁻¹]ˣ} (ht : (t : K[T;T⁻¹]) = T 1)
    {α : ℤ[T;T⁻¹][X][X]}
    (h : IsIntegralRecurrencePolynomial t
      (fun n : ℤ => (n.sign : K[T;T⁻¹]) * ∑ k ∈ Finset.range n.natAbs,
        (((t ^ 2) ^ ((n.natAbs : ℤ) - 1 - 2 * (k : ℤ)) : K[T;T⁻¹]ˣ) : K[T;T⁻¹])) α) :
    α.natDegree = 1 := by
  obtain ⟨a, rfl | rfl⟩ := ((isIntegralRecurrencePolynomial_unknot t
    fun _ hk => laurent_zpow_eq_one t ht hk).iff_eq_T_mul ht α).mp h
  all_goals
    rw [unknotPoly_int]
    first
    | rw [natDegree_neg, natDegree_C_mul (C_ne_zero.mpr (LaurentPolynomial.isUnit_T a).ne_zero),
        natDegree_unknotPoly]
    | rw [natDegree_C_mul (C_ne_zero.mpr (LaurentPolynomial.isUnit_T a).ne_zero),
        natDegree_unknotPoly]

end Laurent

section ClassicalLimit

variable {K : Type*} [Field K] [CharZero K]

/-- At `t = -1` the recurrence polynomial of a function is determined up to its sign. -/
theorem IsIntegralRecurrencePolynomial.map_neg_one_eq_or {t : K[T;T⁻¹]ˣ} (ht : (t : K[T;T⁻¹]) = T 1)
    {f : ℤ → K[T;T⁻¹]} {α β : ℤ[T;T⁻¹][X][X]} (hα : IsIntegralRecurrencePolynomial t f α)
    (hβ : IsIntegralRecurrencePolynomial t f β) :
    β.map (mapRingHom (LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ))) =
        α.map (mapRingHom (LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ))) ∨
      β.map (mapRingHom (LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ))) =
        -α.map (mapRingHom (LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ))) := by
  have hunit : ∀ (u : ℤˣ) (Q : ℤ[X][X]), C (C (u : ℤ)) * Q = Q ∨ C (C (u : ℤ)) * Q = -Q := by
    intro u Q
    rcases Int.units_eq_one_or u with rfl | rfl
    · left
      rw [Units.val_one, C_1, C_1, one_mul]
    · right
      rw [Units.val_neg, Units.val_one, C_neg, C_neg, C_1, C_1]
      ring
  have hε : ∀ a : ℤ, LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (T a) =
      (((-1 : ℤˣ) ^ a : ℤˣ) : ℤ) := fun a => LaurentPolynomial.eval₂_T ..
  obtain ⟨a, rfl | rfl⟩ := (hα.iff_eq_T_mul ht β).mp hβ
  · rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.coe_mapRingHom, Polynomial.map_C, hε]
    exact hunit _ _
  · rw [Polynomial.map_neg, Polynomial.map_mul, Polynomial.map_C, Polynomial.coe_mapRingHom,
      Polynomial.map_C, hε]
    rcases hunit ((-1 : ℤˣ) ^ a)
      (α.map (mapRingHom (LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)))) with h1 | h1
    · right
      rw [h1]
    · left
      rw [h1, neg_neg]

/-- The classical limit of the recurrence polynomial of the unknot: every recurrence polynomial
of the sequence of quantum integers becomes, on putting `t = -1`, the polynomial
`(M² - 1) (L - 1)` or its negative: the `A`-polynomial `L - 1` of the unknot times a factor in
`M`. -/
theorem IsIntegralRecurrencePolynomial.map_unknot {t : K[T;T⁻¹]ˣ} (ht : (t : K[T;T⁻¹]) = T 1)
    {α : ℤ[T;T⁻¹][X][X]}
    (h : IsIntegralRecurrencePolynomial t
      (fun n : ℤ => (n.sign : K[T;T⁻¹]) * ∑ k ∈ Finset.range n.natAbs,
        (((t ^ 2) ^ ((n.natAbs : ℤ) - 1 - 2 * (k : ℤ)) : K[T;T⁻¹]ˣ) : K[T;T⁻¹])) α) :
    α.map (mapRingHom (LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ))) =
        C (X ^ 2 - 1) * (X - 1) ∨
      α.map (mapRingHom (LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ))) =
        -(C (X ^ 2 - 1) * (X - 1)) := by
  have hs : ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]) = T 1 := IsUnit.unit_spec _
  have hmap : (C (C (T 2) * (X ^ 2 - 1)) * X - C (C (T 4) * X ^ 2 - 1) : ℤ[T;T⁻¹][X][X]).map
      (mapRingHom (LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ))) =
      C (X ^ 2 - 1) * (X - 1) := by
    rw [unknotPoly_int]
    exact unknotPoly_map_of_mul_self_eq_one _ _
      (by rw [hs, LaurentPolynomial.eval₂_T, zpow_one]; rfl)
  have h1 := (isIntegralRecurrencePolynomial_unknot t
    fun _ hk => laurent_zpow_eq_one t ht hk).map_neg_one_eq_or ht h
  rwa [hmap] at h1

end ClassicalLimit

section Trefoil

variable {K : Type*} [Field K] [CharZero K]

/-- Every recurrence polynomial of the right-handed trefoil has degree `2` in `L`: greater than
`1`, as the theorem of Lê and Tran asks. -/
theorem IsIntegralRecurrencePolynomial.natDegree_trefoil {t : K[T;T⁻¹]ˣ} (ht : (t : K[T;T⁻¹]) = T 1)
    {α : ℤ[T;T⁻¹][X][X]}
    (h : IsIntegralRecurrencePolynomial t
      (ColoredJones.wordFunction K 2 [(0, true), (0, true), (0, true)]) α) :
    α.natDegree = 2 := by
  rw [ColoredJones.wordFunction_rightTrefoil t ht] at h
  rw [h.natDegree_eq_natDegree (eval₂_intCast_injective t ht)
    (isRecurrencePolynomial_trefoilSeq t ht)]
  exact natDegree_trefoilPoly t

/-- For the right-handed trefoil the recurrence polynomial annihilates the function, as the source
says of the coloured Jones function of a knot: every recurrence polynomial, read as an operator
of the quantum torus over `K[t, t⁻¹]`, lies in the recurrence ideal. -/
theorem IsIntegralRecurrencePolynomial.trefoil_mem {t : K[T;T⁻¹]ˣ} (ht : (t : K[T;T⁻¹]) = T 1)
    {α : ℤ[T;T⁻¹][X][X]}
    (h : IsIntegralRecurrencePolynomial t
      (ColoredJones.wordFunction K 2 [(0, true), (0, true), (0, true)]) α) :
    polynomialOperator t
        (α.map (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom K[T;T⁻¹]) t))) ∈
      recurrenceIdeal t (ColoredJones.wordFunction K 2 [(0, true), (0, true), (0, true)]) := by
  rw [ColoredJones.wordFunction_rightTrefoil t ht] at h ⊢
  obtain ⟨u, hu⟩ := (isRecurrencePolynomial_trefoilSeq t ht).exists_unit_mul_laurent
    (h.map_laurent ht)
  rw [hu, ← polyOp_eq_polynomialOperator, polyOp_C_mul]
  exact Ideal.mul_mem_left _ _ (polyOp_trefoilPoly_mem t)

end Trefoil

section Instances

/-- The unknot over `ℚ` at `t = 2`, outside the sources' setting: the polynomial
`t² (M² - 1) L - (t⁴ M² - 1)`, read as `4 (M² - 1) L - (16 M² - 1)`, is a recurrence polynomial of
the sequence `n ↦ (4 ^ n - 4 ^ (-n)) / (4 - 1 / 4)`. -/
theorem isIntegralRecurrencePolynomial_unknot_two :
    IsIntegralRecurrencePolynomial (Units.mk0 (2 : ℚ) two_ne_zero)
      (fun n : ℤ => ((4 : ℚ) ^ n - 4 ^ (-n)) / (4 - 1 / 4))
      (C (C (T 2) * (X ^ 2 - 1)) * X - C (C (T 4) * X ^ 2 - 1)) := by
  rw [← unknotSeq_two]
  exact isIntegralRecurrencePolynomial_unknot _ fun _ h => rat_two_zpow_eq_one h

/-- Over `ℚ` at `t = 2` the constant `1` is not a recurrence polynomial of the sequence
`n ↦ (4 ^ n - 4 ^ (-n)) / (4 - 1 / 4)`. -/
theorem not_isIntegralRecurrencePolynomial_unknot_two_one :
    ¬ IsIntegralRecurrencePolynomial (Units.mk0 (2 : ℚ) two_ne_zero)
      (fun n : ℤ => ((4 : ℚ) ^ n - 4 ^ (-n)) / (4 - 1 / 4)) (1 : ℤ[T;T⁻¹][X][X]) := by
  rw [← unknotSeq_two]
  intro h
  have ht : ∀ k : ℤ, (Units.mk0 (2 : ℚ) two_ne_zero) ^ k = 1 → k = 0 :=
    fun _ hk => rat_two_zpow_eq_one hk
  have h1 := natDegree_le_of_span_eq _ (unknotPoly_coeff_zero_ne_zero _)
    ((span_unknotPoly _ ht).trans ((generatesRecurrence_iff_span_ofPolynomial _ _ _).mp h.1).symm)
  rw [natDegree_unknotPoly, Polynomial.map_one, natDegree_one] at h1
  omega

/-- Over `ℚ` at `t = 2` twice the polynomial of the unknot is not a recurrence polynomial: its
coefficients have the common divisor `2` in `ℤ[t, t⁻¹][M]`, although `2` is a unit of `ℚ`. -/
theorem not_isIntegralRecurrencePolynomial_two_mul_unknot_two :
    ¬ IsIntegralRecurrencePolynomial (Units.mk0 (2 : ℚ) two_ne_zero)
      (fun n : ℤ => ((4 : ℚ) ^ n - 4 ^ (-n)) / (4 - 1 / 4))
      (C (C 2) * (C (C (T 2) * (X ^ 2 - 1)) * X - C (C (T 4) * X ^ 2 - 1))) :=
  not_isIntegralRecurrencePolynomial_two_mul _ _ _

/-- Over `ℚ` at `t = 2`, the function with the single nonzero value `1` at `0` has the recurrence
polynomial `1`, which does not annihilate it. -/
theorem isIntegralRecurrencePolynomial_single_two :
    IsIntegralRecurrencePolynomial (Units.mk0 (2 : ℚ) two_ne_zero) (Pi.single 0 1 : ℤ → ℚ)
      (1 : ℤ[T;T⁻¹][X][X]) :=
  (isIntegralRecurrencePolynomial_single _).1

/-- Over `ℚ`, the shift `L` is not a recurrence polynomial of the zero function. -/
theorem not_isIntegralRecurrencePolynomial_rat_zero_X :
    ¬ IsIntegralRecurrencePolynomial (1 : ℚˣ) (0 : ℤ → ℚ) (X : ℤ[T;T⁻¹][X][X]) :=
  not_isIntegralRecurrencePolynomial_zero_X 1

/-- Over `ℚ`, the variable `M` is not a recurrence polynomial of the zero function. -/
theorem not_isIntegralRecurrencePolynomial_rat_zero_C_X :
    ¬ IsIntegralRecurrencePolynomial (1 : ℚˣ) (0 : ℤ → ℚ) (C X : ℤ[T;T⁻¹][X][X]) :=
  not_isIntegralRecurrencePolynomial_zero_C_X 1

end Instances

end QHolonomic
