import Canon.QHolonomic.RecurrencePolynomial
import Canon.Lemmas.QHolonomic.RecurrenceGenerators
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Tests for recurrence polynomials

* The coefficient ring: for `A = R` the notion `QHolonomic.IsRecurrencePolynomial` asks for a
  generator of least degree with coprime coefficients over the ground ring, and then it is
  described by the values of the function alone; a recurrence polynomial over a subring `A` is
  one over `R` when its image stays primitive, and conversely; the degree in `L` does not depend
  on the ring, the polynomial is unique up to a unit of `A` when `A` has greatest common
  divisors, unit multiples are again recurrence polynomials and multiples by other constants
  are not; the ring `A` enters only through its image, a subring of `R`.
* The unknot: the sequence of quantum integers, written out as a sum and by the closed formula
  `(t ^ (2 * n) - t ^ (-(2 * n))) / (t² - t⁻²)`, has the recurrence polynomial
  `t² (M² - 1) L - (t⁴ M² - 1)`, of degree `1` in `L`, over every domain in which `t` has infinite
  order, in particular over `A[t, t⁻¹]` and over `ℚ` at `t = 2`; it annihilates the sequence, and
  the classical limit of every recurrence polynomial of the unknot is a multiple of
  `(M² - 1) (L - 1)` by a nonzero constant.
* What fails: the constant `1`, the three-term recurrence with constant coefficients, a multiple
  by `M - 1`, and the same operator at `t = 1`.
* The right-handed trefoil: over `K[t, t⁻¹]` the operator
  `(t⁴ M¹⁰ - M⁶) L² - (t² M¹⁰ + t⁻¹⁸ - t⁻¹⁰ M⁶ - t⁻¹⁴ M⁴) L + (t⁻¹⁶ - t⁻⁴ M⁴)` of the source is a
  recurrence polynomial of its coloured Jones function, also with coefficients in
  `ℤ[t, t⁻¹][M]`; every recurrence polynomial of that function has degree `2` in `L`, annihilates
  the function, and at `t = -1` becomes `(M⁴ - 1) (L - 1) (L M⁶ + 1)` up to sign.
* The zero function, whose recurrence polynomials are the unit constants, and the function
  supported at `0`, whose recurrence polynomial `1` does not annihilate it: in general a
  recurrence polynomial annihilates the function only after multiplication by a nonzero
  polynomial in `M`, hence at all but finitely many integers when `t` has infinite order; then
  its degree in `L` is positive as soon as the function has infinitely many nonzero values
  (Remark 0.1 of the source).
* Properties: the constant coefficient does not vanish, and a recurrence polynomial exists
  exactly when the recurrence ideal is not zero, over a domain with greatest common divisors such
  as `K[t, t⁻¹]` for a field `K`; the coefficients of a recurrence polynomial are the polynomials
  in `M`, not all divisible by `M`, that have no common divisor among the Laurent polynomials
  in `M`.
* The normalisation of the sources, `ℤ[t, t⁻¹]` inside `K[t, t⁻¹]` for a field `K` of
  characteristic zero: the recurrence polynomials with coefficients in `ℤ[t, t⁻¹][M]` of one
  function differ by a sign and a power of `t`, they are recurrence polynomials over `K[t, t⁻¹]`,
  where every other one is a unit multiple of them, the polynomial of the unknot is one and twice
  it is not; a function with values in `ℤ[t, t⁻¹]` has one as soon as its recurrence ideal is not
  zero: the recurrence polynomial can be chosen with integer coefficients. With integer
  coefficients at `t = 2` in `ℚ`, the recurrence polynomials of the unknot sequence are
  `4 (M² - 1) L - (16 M² - 1)` and its negative.
-/

namespace QHolonomic

open Polynomial

section General

variable {R : Type*} [CommRing R] [IsDomain R]

omit [IsDomain R] in
/-- The operator of a polynomial `∑ α_j(M) L^j` acts on a function `f` by
`n ↦ ∑ α_j(t ^ (2 * n)) * f (n + j)`. -/
theorem torusAction_polynomialOperator (t : Rˣ) (α : R[X][X]) (f : ℤ → R) (n : ℤ) :
    torusAction t (polynomialOperator t α) f n =
      α.sum fun j a => a.eval ((t ^ (2 * n) : Rˣ) : R) * f (n + j) :=
  torusAction_polyOp t α f n

omit [IsDomain R] in
/-- The operator of a polynomial is the operator of the same name in the lemmas on generators. -/
theorem polynomialOperator_eq_polyOp (t : Rˣ) (α : R[X][X]) :
    polynomialOperator t α = polyOp t α :=
  rfl

omit [IsDomain R] in
/-- The operator of a monomial `a(M) L^j` is the product `a(M) * L^j`, the coefficient standing
on the left. -/
theorem polynomialOperator_C_mul_X_pow (t : Rˣ) (a : R[X]) (j : ℕ) :
    polynomialOperator t (C a * X ^ j) =
      Polynomial.aeval (Skein.QuantumTorus.e t Skein.detForm (0, 1)) a *
        Skein.QuantumTorus.e t Skein.detForm ((j : ℤ), 0) := by
  rw [polynomialOperator, C_mul_X_pow_eq_monomial,
    Polynomial.sum_monomial_index _ _ (by rw [map_zero, zero_mul])]

/-- In the localised torus the operator of `α = ∑ α_j(M) L^j` is the Laurent polynomial in `L`
with the coefficients `α_j`: generation can be read there. -/
theorem generatesRecurrence_iff (t : Rˣ) (f : ℤ → R) (α : R[X][X]) :
    GeneratesRecurrence t f α ↔
      Ideal.span {LocalizedTorus.ofPolynomial t α} =
        Ideal.map (LocalizedTorus.ofTorus t) (recurrenceIdeal t f) := by
  rw [← ofTorus_polyOp]
  rfl

/-- Coefficients normalised over the ground ring itself: for `A = R`, a polynomial `α` in `L` over
`R[M]` is a recurrence polynomial of `f` if and only if it generates the extended recurrence
ideal, its coefficients have no common divisor in `R[M]` other than units, and its degree in `L`
is the least possible for a generator. -/
theorem isRecurrencePolynomial_self_iff (t : Rˣ) (f : ℤ → R) (α : R[X][X]) :
    IsRecurrencePolynomial t f α ↔
      GeneratesRecurrence t f α ∧ α.IsPrimitive ∧
        ∀ β : R[X][X], GeneratesRecurrence t f β → α.natDegree ≤ β.natDegree := by
  rw [IsRecurrencePolynomial, Algebra.algebraMap_self, Polynomial.mapRingHom_id,
    Polynomial.map_id]

/-- A description of recurrence polynomials by the values of the function alone, without the
localised torus: `α = ∑ α_j(M) L^j` is a recurrence polynomial of `f` if and only if its
coefficients have no common divisor other than units, for some nonzero polynomial `s` the
sequence `n ↦ s(t ^ (2 * n)) * ∑ α_j(t ^ (2 * n)) f (n + j)` vanishes, and no nonzero operator
`∑ γ_j(M) L^j` of smaller degree in `L` annihilates `f`. -/
theorem isRecurrencePolynomial_iff (t : Rˣ) (f : ℤ → R) (α : R[X][X]) :
    IsRecurrencePolynomial t f α ↔
      α.IsPrimitive ∧
        (∃ s : R[X], s ≠ 0 ∧ ∀ n : ℤ, s.eval ((t ^ (2 * n) : Rˣ) : R) *
          (α.sum fun j a => a.eval ((t ^ (2 * n) : Rˣ) : R) * f (n + j)) = 0) ∧
        ∀ γ : R[X][X], γ ≠ 0 → γ.natDegree < α.natDegree →
          ∃ n : ℤ, (γ.sum fun j a => a.eval ((t ^ (2 * n) : Rˣ) : R) * f (n + j)) ≠ 0 := by
  have h1 : ∀ s : R[X], polyOp t (C s * α) ∈ recurrenceIdeal t f ↔
      ∀ n : ℤ, s.eval ((t ^ (2 * n) : Rˣ) : R) *
        (α.sum fun j a => a.eval ((t ^ (2 * n) : Rˣ) : R) * f (n + j)) = 0 := by
    intro s
    rw [mem_recurrenceIdeal]
    constructor
    · intro h n
      rw [← torusAction_polyOp, ← torusAction_polyOp_C_mul, h]
      rfl
    · intro h
      funext n
      rw [torusAction_polyOp_C_mul, torusAction_polyOp, h]
      rfl
  have h2 : ∀ γ : R[X][X], polyOp t γ ∉ recurrenceIdeal t f ↔
      ∃ n : ℤ, (γ.sum fun j a => a.eval ((t ^ (2 * n) : Rˣ) : R) * f (n + j)) ≠ 0 := by
    intro γ
    rw [polyOp_mem_recurrenceIdeal_iff, not_forall]
  have h3 := isLeastGenerator_iff t (recurrenceIdeal t f) α
  simp only [h1, h2] at h3
  simp only [isRecurrencePolynomial_self_iff, generatesRecurrence_iff]
  exact h3

section CoefficientRing

variable {A : Type*} [CommRing A] [Algebra A R] [FaithfulSMul A R]

/-- From a subring to the ground ring: if the image in `R[M][L]` of a recurrence polynomial `α`
normalised over `A` has coefficients without common divisor in `R[M]`, it is a recurrence
polynomial normalised over `R`. -/
theorem IsRecurrencePolynomial.map_algebraMap {t : Rˣ} {f : ℤ → R} {α : A[X][X]}
    (h : IsRecurrencePolynomial t f α)
    (hprim : (α.map (mapRingHom (algebraMap A R))).IsPrimitive) :
    IsRecurrencePolynomial t f (α.map (mapRingHom (algebraMap A R))) :=
  (isRecurrencePolynomial_self_iff t f _).mpr ⟨h.1, hprim, h.2.2⟩

/-- From the ground ring to a subring: a polynomial over `A[M]` whose coefficients have no common
divisor there and whose image is a recurrence polynomial normalised over `R` is a recurrence
polynomial normalised over `A`. -/
theorem IsRecurrencePolynomial.of_map_algebraMap {t : Rˣ} {f : ℤ → R} {α : A[X][X]}
    (hα : α.IsPrimitive)
    (h : IsRecurrencePolynomial t f (α.map (mapRingHom (algebraMap A R)))) :
    IsRecurrencePolynomial t f α := by
  rw [isRecurrencePolynomial_self_iff] at h
  exact ⟨h.1, hα, h.2.2⟩

/-- A recurrence polynomial has a nonzero constant coefficient: it is not divisible by `L`. -/
theorem IsRecurrencePolynomial.coeff_zero_ne_zero {t : Rˣ} {f : ℤ → R} {α : A[X][X]}
    (h : IsRecurrencePolynomial t f α) : α.coeff 0 ≠ 0 := by
  have hinj : Function.Injective (Polynomial.map (mapRingHom (algebraMap A R))) :=
    Polynomial.map_injective _ (Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective A R))
  have : Nontrivial A := (algebraMap A R).domain_nontrivial
  intro h0
  have hne : α.map (mapRingHom (algebraMap A R)) ≠ 0 := fun h' =>
    h.2.1.ne_zero (hinj (h'.trans (Polynomial.map_zero _).symm))
  have h0' : (α.map (mapRingHom (algebraMap A R))).coeff 0 = 0 := by
    rw [Polynomial.coeff_map, h0, map_zero]
  obtain ⟨β, hdeg, hβ⟩ := exists_natDegree_lt_span_eq t hne h0'
  have := h.2.2 β ((generatesRecurrence_iff t f β).mpr
    (hβ.trans ((generatesRecurrence_iff t f _).mp h.1)))
  omega

/-- Two recurrence polynomials of the same function have the same degree in `L`, whatever the
rings `A` and `B` over which their coefficients are normalised. -/
theorem IsRecurrencePolynomial.natDegree_eq {B : Type*} [CommRing B] [Algebra B R]
    [FaithfulSMul B R] {t : Rˣ} {f : ℤ → R} {α : A[X][X]} {β : B[X][X]}
    (hα : IsRecurrencePolynomial t f α) (hβ : IsRecurrencePolynomial t f β) :
    α.natDegree = β.natDegree := by
  have hA : (α.map (mapRingHom (algebraMap A R))).natDegree = α.natDegree :=
    Polynomial.natDegree_map_eq_of_injective
      (Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective A R)) α
  have hB : (β.map (mapRingHom (algebraMap B R))).natDegree = β.natDegree :=
    Polynomial.natDegree_map_eq_of_injective
      (Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective B R)) β
  rw [← hA, ← hB]
  exact le_antisymm (hα.2.2 _ hβ.1) (hβ.2.2 _ hα.1)

/-- The normalisation over a subring `A` with greatest common divisors determines the recurrence
polynomial up to a unit of `A`: up to a sign for `A = ℤ`, up to a sign and a power of `t` for
`A = ℤ[t, t⁻¹]`, up to a unit of the ground ring for `A = R`. -/
theorem IsRecurrencePolynomial.eq_unit_mul [IsDomain A] [IsGCDMonoid A] {t : Rˣ} {f : ℤ → R}
    {α β : A[X][X]} (hα : IsRecurrencePolynomial t f α) (hβ : IsRecurrencePolynomial t f β) :
    ∃ u : Aˣ, β = C (C (u : A)) * α := by
  have hinj1 : Function.Injective (mapRingHom (algebraMap A R)) :=
    Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective A R)
  have h0 : ∀ {γ : A[X][X]}, IsRecurrencePolynomial t f γ →
      (γ.map (mapRingHom (algebraMap A R))).coeff 0 ≠ 0 := by
    intro γ hγ h0
    rw [Polynomial.coeff_map] at h0
    exact hγ.coeff_zero_ne_zero (hinj1 (h0.trans (map_zero _).symm))
  have key : ∀ {α β : A[X][X]}, IsRecurrencePolynomial t f α → IsRecurrencePolynomial t f β →
      α ∣ β := by
    intro α β hα hβ
    have hspan : Ideal.span {LocalizedTorus.ofPolynomial t
          (α.map (mapRingHom (algebraMap A R)))} =
        Ideal.span {LocalizedTorus.ofPolynomial t (β.map (mapRingHom (algebraMap A R)))} :=
      ((generatesRecurrence_iff t f _).mp hα.1).trans ((generatesRecurrence_iff t f _).mp hβ.1).symm
    obtain ⟨c, -, hc⟩ := exists_coeff_eq_mul_of_span_eq t (h0 hα) (h0 hβ) hspan
    have hcross : ∀ j : ℕ, α.coeff 0 * β.coeff j = β.coeff 0 * α.coeff j := by
      intro j
      apply hinj1
      apply IsFractionRing.injective R[X] (ScaledField R t)
      have e0 := hc 0
      have ej := hc j
      simp only [Polynomial.coeff_map] at e0 ej
      rw [map_mul, map_mul, map_mul, map_mul, ej, e0]
      ring
    apply hα.2.1.dvd_of_fraction_map_dvd_fraction_map (K := FractionRing A[X])
    have hne : algebraMap A[X] (FractionRing A[X]) (α.coeff 0) ≠ 0 := fun h =>
      hα.coeff_zero_ne_zero
        (IsFractionRing.injective A[X] (FractionRing A[X]) (h.trans (map_zero _).symm))
    refine ⟨C (algebraMap A[X] (FractionRing A[X]) (β.coeff 0) /
      algebraMap A[X] (FractionRing A[X]) (α.coeff 0)), ?_⟩
    ext1 j
    rw [Polynomial.coeff_map, Polynomial.coeff_mul_C, Polynomial.coeff_map, ← mul_div_assoc,
      eq_div_iff hne, ← map_mul, ← map_mul, mul_comm (β.coeff j), hcross j, mul_comm]
  exact exists_unit_of_associated (associated_of_dvd_dvd (key hα hβ) (key hβ hα))

/-- A multiple of a recurrence polynomial by a unit of the ring `A` over which it is normalised
is a recurrence polynomial. -/
theorem IsRecurrencePolynomial.unit_mul {t : Rˣ} {f : ℤ → R} {α : A[X][X]}
    (h : IsRecurrencePolynomial t f α) (u : Aˣ) :
    IsRecurrencePolynomial t f (C (C (u : A)) * α) := by
  have hu : (C (algebraMap A R (u : A)) : R[X]) ≠ 0 :=
    C_ne_zero.mpr (u.isUnit.map (algebraMap A R)).ne_zero
  have himg : (C (C (u : A)) * α).map (mapRingHom (algebraMap A R)) =
      C (C (algebraMap A R (u : A))) * α.map (mapRingHom (algebraMap A R)) := by
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.coe_mapRingHom, Polynomial.map_C]
  refine ⟨?_, ?_, ?_⟩
  · rw [himg]
    exact (generatesRecurrence_iff t f _).mpr
      ((span_ofPolynomial_C_mul t hu _).trans ((generatesRecurrence_iff t f _).mp h.1))
  · have hunit : IsUnit (C (C (u : A)) : A[X][X]) :=
      Polynomial.isUnit_C.mpr (Polynomial.isUnit_C.mpr u.isUnit)
    exact fun r hr => h.2.1 r (hunit.dvd_mul_left.mp hr)
  · intro β hβ
    rw [himg, Polynomial.natDegree_C_mul hu]
    exact h.2.2 β hβ

/-- A multiple `c α` by a constant `c` of `A` is a recurrence polynomial normalised over `A` only
if `c` is a unit of `A`: a constant that is not a unit is a common divisor of the coefficients. -/
theorem IsRecurrencePolynomial.isUnit_of_C_mul {t : Rˣ} {f : ℤ → R} {α : A[X][X]} {c : A}
    (h : IsRecurrencePolynomial t f (C (C c) * α)) : IsUnit c :=
  Polynomial.isUnit_C.mp (h.2.1 (C c) (Dvd.intro _ rfl))

/-- The coefficient ring enters only through its image in `R`: an isomorphism `e` of coefficient
rings `A` and `B` that commutes with their maps to `R` carries the recurrence polynomials
normalised over `A` to those normalised over `B`. -/
theorem isRecurrencePolynomial_map_ringEquiv {B : Type*} [CommRing B] [Algebra B R]
    [FaithfulSMul B R] (e : A ≃+* B) (he : ∀ a, algebraMap B R (e a) = algebraMap A R a)
    (t : Rˣ) (f : ℤ → R) (α : A[X][X]) :
    IsRecurrencePolynomial t f (α.map (mapRingHom (e : A →+* B))) ↔
      IsRecurrencePolynomial t f α := by
  have himg : (α.map (mapRingHom (e : A →+* B))).map (mapRingHom (algebraMap B R)) =
      α.map (mapRingHom (algebraMap A R)) := by
    rw [Polynomial.map_map, Polynomial.mapRingHom_comp]
    exact congrArg (fun φ : A →+* R => α.map (mapRingHom φ)) (RingHom.ext he)
  have hφ : ∀ p : A[X][X], (mapEquiv (mapEquiv e)) p = p.map (mapRingHom (e : A →+* B)) :=
    fun _ => rfl
  have hprim : (α.map (mapRingHom (e : A →+* B))).IsPrimitive ↔ α.IsPrimitive := by
    constructor
    · intro h r hr
      have h1 := h ((mapEquiv e) r) (by
        rw [← hφ]
        have := map_dvd (mapEquiv (mapEquiv e)) hr
        rwa [hφ (C r), Polynomial.map_C] at this)
      exact (MulEquiv.isUnit_map (mapEquiv e)).mp h1
    · intro h r hr
      have h1 := h ((mapEquiv e).symm r) (by
        rw [← hφ] at hr
        refine (map_dvd_iff (mapEquiv (mapEquiv e))).mp ?_
        rwa [hφ (C _), Polynomial.map_C, coe_mapRingHom, ← mapEquiv_apply,
          RingEquiv.apply_symm_apply])
      have h2 := (MulEquiv.isUnit_map (mapEquiv e)).mpr h1
      rwa [RingEquiv.apply_symm_apply] at h2
  rw [IsRecurrencePolynomial, IsRecurrencePolynomial, himg, hprim]

/-- The coefficient ring as a subring of `R`: a polynomial over `A[M]` is a recurrence polynomial
normalised over `A` if and only if its image is one normalised over the image of `A`, a subring
of `R`. -/
theorem isRecurrencePolynomial_rangeRestrict_iff (t : Rˣ) (f : ℤ → R) (α : A[X][X]) :
    IsRecurrencePolynomial t f (α.map (mapRingHom (algebraMap A R).rangeRestrict)) ↔
      IsRecurrencePolynomial t f α :=
  isRecurrencePolynomial_map_ringEquiv
    (RingEquiv.ofBijective (algebraMap A R).rangeRestrict
      ⟨fun _ _ h => FaithfulSMul.algebraMap_injective A R (congrArg Subtype.val h),
        (algebraMap A R).rangeRestrict_surjective⟩)
    (fun _ => rfl) t f α

end CoefficientRing

/-- A recurrence polynomial annihilates the function after multiplication by a nonzero
polynomial in `M`. -/
theorem IsRecurrencePolynomial.exists_mul_mem {t : Rˣ} {f : ℤ → R} {α : R[X][X]}
    (h : IsRecurrencePolynomial t f α) :
    ∃ s : R[X], s ≠ 0 ∧ polynomialOperator t (C s * α) ∈ recurrenceIdeal t f := by
  obtain ⟨s, hs, hs'⟩ := ((isRecurrencePolynomial_iff t f α).mp h).2.1
  refine ⟨s, hs, ?_⟩
  rw [mem_recurrenceIdeal]
  funext n
  rw [polynomialOperator_eq_polyOp, torusAction_polyOp_C_mul, torusAction_polyOp, hs']
  rfl

/-- If `t` has infinite order, a recurrence polynomial `α` of `f` annihilates `f` at all but
finitely many integers: `∑ α_j(t ^ (2 * n)) f (n + j) = 0` for almost all `n`. -/
theorem IsRecurrencePolynomial.finite_setOf_ne_zero {t : Rˣ} {f : ℤ → R} {α : R[X][X]}
    (ht : ∀ k : ℤ, t ^ k = 1 → k = 0) (h : IsRecurrencePolynomial t f α) :
    {n : ℤ | torusAction t (polynomialOperator t α) f n ≠ 0}.Finite := by
  obtain ⟨s, hs, hs'⟩ := ((isRecurrencePolynomial_iff t f α).mp h).2.1
  have hinj : Function.Injective fun n : ℤ => ((t ^ (2 * n) : Rˣ) : R) := by
    intro n m hnm
    have h1 : t ^ (2 * n - 2 * m) = 1 := by
      rw [zpow_sub, Units.ext hnm, mul_inv_cancel]
    have h2 := ht _ h1
    omega
  refine ((Polynomial.finite_setOfPred_isRoot hs).preimage hinj.injOn).subset fun n hn => ?_
  rw [Set.mem_ofPred_eq, torusAction_polynomialOperator] at hn
  exact (mul_eq_zero.mp (hs' n)).resolve_right hn

/-- Remark 0.1 of the source, for recurrence polynomials: if `t` has infinite order and `f` has
infinitely many nonzero values, no nonzero polynomial in `M` alone annihilates `f`, not even up
to a factor in `M`; so every recurrence polynomial of `f` has positive degree in `L`. -/
theorem IsRecurrencePolynomial.natDegree_pos {t : Rˣ} {f : ℤ → R} {α : R[X][X]}
    (ht : ∀ k : ℤ, t ^ k = 1 → k = 0) (hf : {n : ℤ | f n ≠ 0}.Infinite)
    (h : IsRecurrencePolynomial t f α) : 0 < α.natDegree := by
  by_contra hdeg
  obtain ⟨s, hs, hs'⟩ := ((isRecurrencePolynomial_iff t f α).mp h).2.1
  have hα : α = C (α.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
  have h0 : α.coeff 0 ≠ 0 := h.coeff_zero_ne_zero
  have hinj : Set.InjOn (fun n : ℤ => ((t ^ (2 * n) : Rˣ) : R)) {n : ℤ | f n ≠ 0} := by
    intro a _ b _ hab
    have h1 : t ^ (2 * a - 2 * b) = 1 := by
      rw [zpow_sub, Units.ext hab, mul_inv_cancel]
    have := ht _ h1
    omega
  refine mul_ne_zero hs h0 (Polynomial.eq_zero_of_infinite_isRoot _ ((hf.image hinj).mono ?_))
  rintro _ ⟨n, hn, rfl⟩
  have h2 := hs' n
  rw [hα, Polynomial.sum_C_index (by rw [eval_zero, zero_mul]), Nat.cast_zero, add_zero,
    ← mul_assoc, ← eval_mul] at h2
  exact (mul_eq_zero.mp h2).resolve_right hn

/-- Over a domain with greatest common divisors, a function has a recurrence polynomial exactly
when its recurrence ideal is not zero. -/
theorem exists_isRecurrencePolynomial_iff [IsGCDMonoid R] (t : Rˣ) (f : ℤ → R) :
    (∃ α : R[X][X], IsRecurrencePolynomial t f α) ↔ recurrenceIdeal t f ≠ ⊥ := by
  constructor
  · rintro ⟨α, hα⟩ hbot
    rw [isRecurrencePolynomial_self_iff] at hα
    have h1 := (generatesRecurrence_iff t f α).mp hα.1
    rw [hbot, Ideal.map_bot, Ideal.span_singleton_eq_bot, ofPolynomial_eq_zero_iff] at h1
    exact hα.2.1.ne_zero h1
  · intro h
    obtain ⟨α, hprim, h0, hgen⟩ := exists_primitive_generator t (recurrenceIdeal t f) h
    exact ⟨α, (isRecurrencePolynomial_self_iff t f α).mpr
      ⟨(generatesRecurrence_iff t f α).mpr hgen, hprim, fun β hβ =>
        natDegree_le_of_span_eq t h0 (hgen.trans ((generatesRecurrence_iff t f β).mp hβ).symm)⟩⟩

open LaurentPolynomial in
/-- Coefficients among the Laurent polynomials in `M`: `α` is a recurrence polynomial if and only
if it generates the extended recurrence ideal with the least possible degree in `L`, its
coefficients are not all divisible by `M`, and they have no common divisor other than units in
the ring `R[M, M⁻¹]` of Laurent polynomials. -/
theorem isRecurrencePolynomial_iff_toLaurent (t : Rˣ) (f : ℤ → R) (α : R[X][X]) :
    IsRecurrencePolynomial t f α ↔
      GeneratesRecurrence t f α ∧
        ((∃ j, ¬ X ∣ α.coeff j) ∧
          ∀ d : R[T;T⁻¹], (∀ j, d ∣ toLaurent (α.coeff j)) → IsUnit d) ∧
        ∀ β : R[X][X], GeneratesRecurrence t f β → α.natDegree ≤ β.natDegree := by
  rw [isRecurrencePolynomial_self_iff, isPrimitive_iff_isCoprimeSet, isCoprimeSet_iff_toLaurent]
  simp only [IsCoprimeSet, Set.exists_range_iff, Set.forall_mem_image, Set.forall_mem_range]

end General

section Unknot

variable {R : Type*} [CommRing R] [IsDomain R]

/-- The unknot. If `t` has infinite order, the operator `t² (M² - 1) L - (t⁴ M² - 1)` is a
recurrence polynomial of the coloured Jones function `n ↦ [n]` of the unknot, the sequence of
quantum integers in `t²`: `[n] = t ^ (2 * (n - 1)) + t ^ (2 * (n - 3)) + ⋯ + t ^ (-2 * (n - 1))`
for `n ≥ 0` and `[-n] = -[n]`. -/
theorem isRecurrencePolynomial_unknot (t : Rˣ) (ht : ∀ k : ℤ, t ^ k = 1 → k = 0) :
    IsRecurrencePolynomial t
      (fun n : ℤ => (n.sign : R) *
        ∑ k ∈ Finset.range n.natAbs, (((t ^ 2) ^ ((n.natAbs : ℤ) - 1 - 2 * (k : ℤ)) : Rˣ) : R))
      (C (C ((t ^ 2 : Rˣ) : R) * (X ^ 2 - 1)) * X - C (C ((t ^ 4 : Rˣ) : R) * X ^ 2 - 1)) :=
  (isRecurrencePolynomial_self_iff t _ _).mpr
    ⟨(generatesRecurrence_iff t _ _).mpr (span_unknotPoly t ht),
      unknotPoly_isPrimitive t (fun h => by have := ht 4 (by exact_mod_cast h); omega),
      fun β hβ => natDegree_le_of_span_eq t (unknotPoly_coeff_zero_ne_zero t)
        ((span_unknotPoly t ht).trans ((generatesRecurrence_iff t _ β).mp hβ).symm)⟩

/-- The multiple of `t² (M² - 1) L - (t⁴ M² - 1)` by `M - 1` has coefficients with the common
factor `M - 1`: it is not a recurrence polynomial of any function. -/
theorem not_isRecurrencePolynomial_C_mul_unknotPoly (t : Rˣ) (f : ℤ → R) :
    ¬ IsRecurrencePolynomial t f (C (X - 1) *
      (C (C ((t ^ 2 : Rˣ) : R) * (X ^ 2 - 1)) * X - C (C ((t ^ 4 : Rˣ) : R) * X ^ 2 - 1))) := by
  intro h
  have h1 := h.2.1 (X - 1) (Dvd.intro _ rfl)
  rw [← C_1] at h1
  exact Polynomial.not_isUnit_X_sub_C 1 h1

omit [IsDomain R] in
/-- The recurrence polynomial of the unknot at the classical limit: if `φ t` is a square root
of `1`, for instance `-1`, the coefficients of `unknotPoly t` specialise to those of
`(M² - 1) (L - 1)`, the factor `L - 1` being the `A`-polynomial of the unknot. -/
theorem unknotPoly_map {S : Type*} [CommRing S] (t : Rˣ) (φ : R →+* S) (h : φ t * φ t = 1) :
    (unknotPoly t).map (Polynomial.mapRingHom φ) = C (X ^ 2 - 1) * (X - 1) := by
  have h2 : φ ((t ^ 2 : Rˣ) : R) = 1 := by
    rw [Units.val_pow_eq_pow_val, map_pow, pow_two, h]
  have h4 : φ ((t ^ 4 : Rˣ) : R) = 1 := by
    have e : (4 : ℕ) = 2 * 2 := rfl
    rw [e, pow_mul, Units.val_pow_eq_pow_val, map_pow, h2, one_pow]
  simp only [unknotPoly, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, Polynomial.coe_mapRingHom, Polynomial.map_pow, Polynomial.map_one, h2, h4,
    C_1, one_mul]
  ring

/-! In the remaining tests of this section the coloured Jones function of the unknot is given by
the closed formula of the sources: `t` has infinite order and `f` is a function with
`f n = (t ^ (2 * n) - t ^ (-(2 * n))) / (t² - t⁻²)` for every integer `n`, the division being
written as a multiplication. -/

variable {t : Rˣ} {f : ℤ → R} (ht : ∀ k : ℤ, t ^ k = 1 → k = 0)
  (hf : ∀ n : ℤ, (((t ^ 2 : Rˣ) : R) - ((t ^ (-2 : ℤ) : Rˣ) : R)) * f n =
    ((t ^ (2 * n) : Rˣ) : R) - ((t ^ (-(2 * n)) : Rˣ) : R))
include ht hf

/-- The closed formula determines the function: it is the sequence of quantum integers. -/
theorem eq_unknotSeq : f = unknotSeq t :=
  eq_unknotSeq_of_sub_mul_eq t (fun h => by have := ht 4 (by exact_mod_cast h); omega) hf

/-- The unknot by the closed formula: `t² (M² - 1) L - (t⁴ M² - 1)` is a recurrence polynomial of
the function `n ↦ (t ^ (2 * n) - t ^ (-(2 * n))) / (t² - t⁻²)`. -/
theorem isRecurrencePolynomial_of_sub_mul_eq :
    IsRecurrencePolynomial t f
      (C (C ((t ^ 2 : Rˣ) : R) * (X ^ 2 - 1)) * X - C (C ((t ^ 4 : Rˣ) : R) * X ^ 2 - 1)) := by
  rw [eq_unknotSeq ht hf]
  exact isRecurrencePolynomial_unknot t ht

/-- Every recurrence polynomial of the unknot has degree `1` in `L`. -/
theorem IsRecurrencePolynomial.natDegree_unknot {α : R[X][X]}
    (h : IsRecurrencePolynomial t f α) : α.natDegree = 1 := by
  rw [h.natDegree_eq (isRecurrencePolynomial_of_sub_mul_eq ht hf)]
  exact natDegree_unknotPoly t

/-- The recurrence polynomial `t² (M² - 1) L - (t⁴ M² - 1)` of the unknot annihilates the
function. -/
theorem isRecurrencePolynomial_unknot_mem :
    IsRecurrencePolynomial t f
        (C (C ((t ^ 2 : Rˣ) : R) * (X ^ 2 - 1)) * X - C (C ((t ^ 4 : Rˣ) : R) * X ^ 2 - 1)) ∧
      polynomialOperator t
          (C (C ((t ^ 2 : Rˣ) : R) * (X ^ 2 - 1)) * X - C (C ((t ^ 4 : Rˣ) : R) * X ^ 2 - 1)) ∈
        recurrenceIdeal t f := by
  refine ⟨isRecurrencePolynomial_of_sub_mul_eq ht hf, ?_⟩
  rw [eq_unknotSeq ht hf]
  exact polyOp_unknotPoly_mem t

/-- The classical limit of the recurrence polynomial of the unknot. Over a domain with greatest
common divisors, every recurrence polynomial of the unknot specialises, under a homomorphism `φ`
with `φ t ^ 2 = 1`, to a unit multiple of `(M² - 1) (L - 1)`: the `A`-polynomial `L - 1` of the
unknot times a factor in `M`. -/
theorem IsRecurrencePolynomial.map_unknot [IsGCDMonoid R] {S : Type*} [CommRing S]
    (φ : R →+* S) (hφ : φ t * φ t = 1) {α : R[X][X]} (h : IsRecurrencePolynomial t f α) :
    ∃ u : Rˣ, α.map (Polynomial.mapRingHom φ) = C (C (φ u)) * (C (X ^ 2 - 1) * (X - 1)) := by
  obtain ⟨u, rfl⟩ := (isRecurrencePolynomial_of_sub_mul_eq ht hf).eq_unit_mul h
  refine ⟨u, ?_⟩
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.coe_mapRingHom, Polynomial.map_C]
  exact congrArg _ (unknotPoly_map t φ hφ)

/-- The constant polynomial `1` is not a recurrence polynomial of the unknot: no operator of
order `0` generates. -/
theorem not_isRecurrencePolynomial_unknot_one :
    ¬ IsRecurrencePolynomial t f (1 : R[X][X]) := by
  intro h
  have h1 := h.natDegree_unknot ht hf
  rw [natDegree_one] at h1
  exact absurd h1 (by norm_num)

/-- The three-term recurrence `[n + 2] - (t² + t⁻²) [n + 1] + [n] = 0` of the quantum integers
has constant coefficients and annihilates the function, but `L² - (t² + t⁻²) L + 1` is not a
recurrence polynomial: its order is not the least possible. -/
theorem not_isRecurrencePolynomial_unknotSecondOrder :
    polynomialOperator t
          (X ^ 2 - C (C (((t ^ 2 : Rˣ) : R) + (((t ^ 2)⁻¹ : Rˣ) : R))) * X + 1) ∈
        recurrenceIdeal t f ∧
      ¬ IsRecurrencePolynomial t f
        (X ^ 2 - C (C (((t ^ 2 : Rˣ) : R) + (((t ^ 2)⁻¹ : Rˣ) : R))) * X + 1) := by
  refine ⟨?_, fun h => ?_⟩
  · rw [eq_unknotSeq ht hf]
    exact polyOp_unknotSecondOrder_mem t
  · have h1 := h.natDegree_unknot ht hf
    rw [show (X ^ 2 - C (C (((t ^ 2 : Rˣ) : R) + (((t ^ 2)⁻¹ : Rˣ) : R))) * X + 1 : R[X][X]) =
      unknotSecondOrder t from rfl, natDegree_unknotSecondOrder] at h1
    exact absurd h1 (by norm_num)

end Unknot

section Zero

variable {R : Type*} [CommRing R] [IsDomain R]

/-- The zero function is annihilated by every operator; its recurrence polynomials are exactly
the unit constants. -/
theorem isRecurrencePolynomial_zero_iff (t : Rˣ) (α : R[X][X]) :
    IsRecurrencePolynomial t (0 : ℤ → R) α ↔ ∃ u : Rˣ, α = C (C (u : R)) := by
  rw [isRecurrencePolynomial_iff]
  constructor
  · rintro ⟨hprim, -, hmin⟩
    have hdeg : α.natDegree = 0 := by
      by_contra hdeg
      obtain ⟨n, hn⟩ := hmin 1 one_ne_zero (by rw [natDegree_one]; omega)
      apply hn
      simp [Polynomial.sum]
    have hα : α = C (α.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    have hunit : IsUnit (α.coeff 0) := hprim _ (by rw [← hα])
    obtain ⟨r, hr, hr'⟩ := Polynomial.isUnit_iff.mp hunit
    exact ⟨hr.unit, by rw [hα, ← hr', IsUnit.unit_spec]⟩
  · rintro ⟨u, rfl⟩
    refine ⟨?_, ⟨1, one_ne_zero, fun n => ?_⟩, fun γ _ hdeg => ?_⟩
    · intro r hr
      have h1 : r ∣ C (u : R) := by
        have := (Polynomial.C_dvd_iff_dvd_coeff r _).mp hr 0
        rwa [coeff_C_zero] at this
      exact isUnit_of_dvd_unit h1 (Polynomial.isUnit_C.mpr u.isUnit)
    · simp [Polynomial.sum]
    · rw [natDegree_C] at hdeg
      omega

/-- The constant `1` is a recurrence polynomial of the zero function. -/
theorem isRecurrencePolynomial_zero_one (t : Rˣ) :
    IsRecurrencePolynomial t (0 : ℤ → R) (1 : R[X][X]) :=
  (isRecurrencePolynomial_zero_iff t 1).mpr ⟨1, by rw [Units.val_one, C_1, C_1]⟩

/-- The shift `L` generates the same ideal as `1` and is primitive, but it is not a recurrence
polynomial of the zero function: its degree is not the least possible. -/
theorem not_isRecurrencePolynomial_zero_X (t : Rˣ) :
    ¬ IsRecurrencePolynomial t (0 : ℤ → R) (X : R[X][X]) := by
  rw [isRecurrencePolynomial_zero_iff]
  rintro ⟨u, hu⟩
  have h1 := congrArg Polynomial.natDegree hu
  rw [natDegree_X, natDegree_C] at h1
  exact absurd h1 (by norm_num)

/-- The variable `M` generates the same ideal as `1` and has degree `0` in `L`, but it is not a
recurrence polynomial of the zero function: it is not primitive. -/
theorem not_isRecurrencePolynomial_zero_C_X (t : Rˣ) :
    ¬ IsRecurrencePolynomial t (0 : ℤ → R) (C X : R[X][X]) := by
  rw [isRecurrencePolynomial_zero_iff]
  rintro ⟨u, hu⟩
  have h1 := congrArg Polynomial.natDegree (C_injective hu)
  rw [natDegree_X, natDegree_C] at h1
  exact absurd h1 (by norm_num)

/-- The function with the single nonzero value `1` at `0` is annihilated by `M - 1`, which is
invertible in the localised torus: its recurrence polynomial is `1`, although `1` does not
annihilate it. A recurrence polynomial annihilates the function only up to a factor in `M`. -/
theorem isRecurrencePolynomial_single (t : Rˣ) :
    IsRecurrencePolynomial t (Pi.single 0 1 : ℤ → R) (1 : R[X][X]) ∧
      polynomialOperator t 1 ∉ recurrenceIdeal t (Pi.single 0 1 : ℤ → R) := by
  have hsum : ∀ n : ℤ, ((1 : R[X][X]).sum fun j a => a.eval ((t ^ (2 * n) : Rˣ) : R) *
      (Pi.single 0 1 : ℤ → R) (n + j)) = (Pi.single 0 1 : ℤ → R) n := by
    intro n
    rw [← C_1, Polynomial.sum_C_index (by rw [eval_zero, zero_mul]), eval_one, one_mul,
      Nat.cast_zero, add_zero]
  constructor
  · rw [isRecurrencePolynomial_iff]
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

end Zero

section Instances

open LaurentPolynomial in
/-- The unknot over `A[t, t⁻¹]` for every domain `A`, the ring of the coloured Jones function; in
particular over `ℤ[t, t⁻¹]`, where the coefficients `t² (M² - 1)` and `-(t⁴ M² - 1)` have no
common divisor in `ℤ[t, t⁻¹][M]`, over `ℚ[t, t⁻¹]` and over `ℂ[t, t⁻¹]`: the variable `t` has
infinite order, so `t² (M² - 1) L - (t⁴ M² - 1)` is a recurrence polynomial of the quantum
integers. -/
theorem isRecurrencePolynomial_unknot_laurent {A : Type*} [CommRing A] [IsDomain A]
    (t : A[T;T⁻¹]ˣ) (ht : (t : A[T;T⁻¹]) = T 1) :
    IsRecurrencePolynomial t
      (fun n : ℤ => (n.sign : A[T;T⁻¹]) * ∑ k ∈ Finset.range n.natAbs,
        (((t ^ 2) ^ ((n.natAbs : ℤ) - 1 - 2 * (k : ℤ)) : A[T;T⁻¹]ˣ) : A[T;T⁻¹]))
      (Polynomial.C (Polynomial.C ((t ^ 2 : A[T;T⁻¹]ˣ) : A[T;T⁻¹]) * (X ^ 2 - 1)) * X -
        Polynomial.C (Polynomial.C ((t ^ 4 : A[T;T⁻¹]ˣ) : A[T;T⁻¹]) * X ^ 2 - 1)) :=
  isRecurrencePolynomial_unknot t fun _ h => laurent_zpow_eq_one t ht h

open LaurentPolynomial in
/-- The classical limit over `K[t, t⁻¹]`: for a field `K` and a square root `x` of `1` in `K`,
such as `1` or `-1`, every recurrence polynomial of the unknot sequence becomes, on substituting
`x` for `t`, a nonzero constant multiple of `(M² - 1) (L - 1)`. -/
theorem IsRecurrencePolynomial.map_unknot_laurent {K : Type*} [Field K] {t : K[T;T⁻¹]ˣ}
    (ht : (t : K[T;T⁻¹]) = T 1) (x : Kˣ) (hx : (x : K) * x = 1) {α : K[T;T⁻¹][X][X]}
    (h : IsRecurrencePolynomial t
      (fun n : ℤ => (n.sign : K[T;T⁻¹]) * ∑ k ∈ Finset.range n.natAbs,
        (((t ^ 2) ^ ((n.natAbs : ℤ) - 1 - 2 * (k : ℤ)) : K[T;T⁻¹]ˣ) : K[T;T⁻¹])) α) :
    ∃ c : K, c ≠ 0 ∧
      α.map (Polynomial.mapRingHom (LaurentPolynomial.eval₂ (RingHom.id K) x)) =
        Polynomial.C (Polynomial.C c) * (Polynomial.C (X ^ 2 - 1) * (X - 1)) := by
  have : UniqueFactorizationMonoid K[T;T⁻¹] :=
    UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers (X : K[X])) _
  have hφ : LaurentPolynomial.eval₂ (RingHom.id K) x (t : K[T;T⁻¹]) *
      LaurentPolynomial.eval₂ (RingHom.id K) x (t : K[T;T⁻¹]) = 1 := by
    rw [ht, LaurentPolynomial.eval₂_T, zpow_one, hx]
  have ht' : ∀ k : ℤ, t ^ k = 1 → k = 0 := fun _ hk => laurent_zpow_eq_one t ht hk
  obtain ⟨u, rfl⟩ := (isRecurrencePolynomial_unknot t ht').eq_unit_mul h
  refine ⟨_, (u.isUnit.map (LaurentPolynomial.eval₂ (RingHom.id K) x)).ne_zero, ?_⟩
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.coe_mapRingHom, Polynomial.map_C]
  exact congrArg _ (unknotPoly_map t _ hφ)

open LaurentPolynomial in
/-- Over the Laurent polynomials `K[t, t⁻¹]` over a field, the ground rings of the coloured Jones
function, two recurrence polynomials of the same function differ by a unit of `K[t, t⁻¹]`. -/
theorem IsRecurrencePolynomial.eq_unit_mul_laurent {K : Type*} [Field K] {t : K[T;T⁻¹]ˣ}
    {f : ℤ → K[T;T⁻¹]} {α β : K[T;T⁻¹][X][X]} (hα : IsRecurrencePolynomial t f α)
    (hβ : IsRecurrencePolynomial t f β) :
    ∃ u : K[T;T⁻¹]ˣ, β = Polynomial.C (Polynomial.C (u : K[T;T⁻¹])) * α := by
  have : UniqueFactorizationMonoid K[T;T⁻¹] :=
    UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers (X : K[X])) _
  exact hα.eq_unit_mul hβ

open LaurentPolynomial in
/-- Over `K[t, t⁻¹]` for a field `K`, a function has a recurrence polynomial exactly when its
recurrence ideal is not zero. -/
theorem exists_isRecurrencePolynomial_laurent_iff {K : Type*} [Field K] (t : K[T;T⁻¹]ˣ)
    (f : ℤ → K[T;T⁻¹]) :
    (∃ α : K[T;T⁻¹][X][X], IsRecurrencePolynomial t f α) ↔ recurrenceIdeal t f ≠ ⊥ := by
  have : UniqueFactorizationMonoid K[T;T⁻¹] :=
    UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers (X : K[X])) _
  exact exists_isRecurrencePolynomial_iff t f

section LaurentCoefficients

open LaurentPolynomial

/-- The ring `K[t, t⁻¹]` as an algebra over `ℤ[t, t⁻¹]`: the integers act on the coefficients. -/
noncomputable local instance laurentIntAlgebra {K : Type*} [Field K] :
    Algebra ℤ[T;T⁻¹] K[T;T⁻¹] :=
  (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom K)).toAlgebra

/-- In characteristic zero `ℤ[t, t⁻¹]` is a subring of `K[t, t⁻¹]`. -/
local instance laurentIntFaithfulSMul {K : Type*} [Field K] [CharZero K] :
    FaithfulSMul ℤ[T;T⁻¹] K[T;T⁻¹] :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr <| by
    rw [injective_iff_map_eq_zero]
    intro s hs
    ext n
    have h1 := congrArg (fun q : K[T;T⁻¹] => q.coeff n) hs
    exact (RingHom.injective_int (Int.castRingHom K))
      ((AddMonoidAlgebra.coeff_mapRingHom ..).symm.trans (h1.trans (map_zero _).symm))

/-- The sources' normalisation against the one over the ground ring: `A = ℤ[t, t⁻¹]` inside
`R = K[t, t⁻¹]` for a field `K` of characteristic zero such as `ℂ`. A recurrence polynomial `α`
with coefficients in `ℤ[t, t⁻¹][M]` is a recurrence polynomial normalised over `K[t, t⁻¹]`, and
the recurrence polynomials normalised over `K[t, t⁻¹]` are the multiples of `α` by the units of
`K[t, t⁻¹]`. -/
theorem IsRecurrencePolynomial.map_int_laurent {K : Type*} [Field K] [CharZero K]
    {t : K[T;T⁻¹]ˣ} {f : ℤ → K[T;T⁻¹]} {α : ℤ[T;T⁻¹][X][X]}
    (h : IsRecurrencePolynomial t f α) :
    IsRecurrencePolynomial t f (α.map (mapRingHom (algebraMap ℤ[T;T⁻¹] K[T;T⁻¹]))) ∧
      ∀ β : K[T;T⁻¹][X][X], IsRecurrencePolynomial t f β ↔
        ∃ u : K[T;T⁻¹]ˣ, β = Polynomial.C (Polynomial.C (u : K[T;T⁻¹])) *
          α.map (mapRingHom (algebraMap ℤ[T;T⁻¹] K[T;T⁻¹])) := by
  have h' : IsRecurrencePolynomial t f (α.map (mapRingHom (algebraMap ℤ[T;T⁻¹] K[T;T⁻¹]))) :=
    h.map_algebraMap (isPrimitive_map_int_laurent h.2.1)
  refine ⟨h', fun β => ⟨fun hβ => h'.eq_unit_mul_laurent hβ, ?_⟩⟩
  rintro ⟨u, rfl⟩
  exact h'.unit_mul u

/-- The uniqueness of the sources: with coefficients in `ℤ[t, t⁻¹][M]`, the recurrence polynomial
of a function with values in `K[t, t⁻¹]` is determined up to a sign and a power of `t`. If `α` is
one, the others are the polynomials `t^a α` and `-t^a α` for integers `a`. -/
theorem IsRecurrencePolynomial.int_laurent_iff {K : Type*} [Field K] [CharZero K]
    {t : K[T;T⁻¹]ˣ} {f : ℤ → K[T;T⁻¹]} {α : ℤ[T;T⁻¹][X][X]}
    (hα : IsRecurrencePolynomial t f α) (β : ℤ[T;T⁻¹][X][X]) :
    IsRecurrencePolynomial t f β ↔
      ∃ a : ℤ, β = Polynomial.C (Polynomial.C (T a)) * α ∨
        β = -(Polynomial.C (Polynomial.C (T a)) * α) := by
  have : UniqueFactorizationMonoid ℤ[T;T⁻¹] :=
    UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers (X : ℤ[X])) _
  constructor
  · intro hβ
    obtain ⟨u, rfl⟩ := hα.eq_unit_mul hβ
    obtain ⟨a, ha | ha⟩ := int_laurent_unit_eq u
    · exact ⟨a, Or.inl (by rw [ha])⟩
    · exact ⟨a, Or.inr (by rw [ha, map_neg, map_neg]; ring)⟩
  · rintro ⟨a, rfl | rfl⟩
    · have h := hα.unit_mul (isUnit_T (R := ℤ) a).unit
      rwa [IsUnit.unit_spec] at h
    · have h := hα.unit_mul (-(isUnit_T (R := ℤ) a).unit)
      have e : Polynomial.C (Polynomial.C ((-(isUnit_T (R := ℤ) a).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) *
          α = -(Polynomial.C (Polynomial.C (T a)) * α) := by
        rw [Units.val_neg, IsUnit.unit_spec, map_neg, map_neg]
        ring
      rwa [e] at h

/-- The recurrence polynomial can be chosen with integer coefficients, as in the sources: a
function with values in `ℤ[t, t⁻¹]`, read in `K[t, t⁻¹]` for a field `K` of characteristic zero
such as `ℂ`, has a recurrence polynomial with coefficients in `ℤ[t, t⁻¹][M]` as soon as its
recurrence ideal is not zero, and only then. -/
theorem exists_isRecurrencePolynomial_laurent_int_iff {K : Type*} [Field K] [CharZero K]
    (t : K[T;T⁻¹]ˣ) (ht : (t : K[T;T⁻¹]) = T 1) (g : ℤ → ℤ[T;T⁻¹]) :
    (∃ α : ℤ[T;T⁻¹][X][X],
        IsRecurrencePolynomial t (fun n => algebraMap ℤ[T;T⁻¹] K[T;T⁻¹] (g n)) α) ↔
      recurrenceIdeal t (fun n => algebraMap ℤ[T;T⁻¹] K[T;T⁻¹] (g n)) ≠ ⊥ := by
  have hinj : Function.Injective (algebraMap ℤ[T;T⁻¹] K[T;T⁻¹]) :=
    FaithfulSMul.algebraMap_injective _ _
  constructor
  · rintro ⟨α, hα⟩
    exact (exists_isRecurrencePolynomial_laurent_iff t _).mp
      ⟨_, hα.map_algebraMap (isPrimitive_map_int_laurent hα.2.1)⟩
  · intro h
    obtain ⟨β, hβ⟩ := (exists_isRecurrencePolynomial_laurent_iff t _).mpr h
    rw [isRecurrencePolynomial_self_iff] at hβ
    simp only [generatesRecurrence_iff] at hβ
    obtain ⟨hprim, ⟨s, hs, hmem⟩, hmin⟩ := (isLeastGenerator_iff t _ β).mp hβ
    obtain ⟨γ, hγ0, hdeg, hγmem⟩ := exists_int_laurent_operator t ht g
      (mul_ne_zero (C_ne_zero.mpr hs) hprim.ne_zero) hmem
    rw [natDegree_C_mul hs] at hdeg
    have : UniqueFactorizationMonoid ℤ[T;T⁻¹] :=
      UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers (X : ℤ[X])) _
    let _ := Classical.arbitrary (NormalizedGCDMonoid ℤ[T;T⁻¹][X])
    have hc : (γ.content.map (algebraMap ℤ[T;T⁻¹] K[T;T⁻¹])) ≠ 0 :=
      (Polynomial.map_ne_zero_iff hinj).mpr fun h => hγ0 (Polynomial.content_eq_zero_iff.mp h)
    have himg : γ.map (mapRingHom (algebraMap ℤ[T;T⁻¹] K[T;T⁻¹])) =
        Polynomial.C (γ.content.map (algebraMap ℤ[T;T⁻¹] K[T;T⁻¹])) *
          γ.primPart.map (mapRingHom (algebraMap ℤ[T;T⁻¹] K[T;T⁻¹])) := by
      conv_lhs => rw [γ.eq_C_content_mul_primPart]
      rw [Polynomial.map_mul, Polynomial.map_C, coe_mapRingHom]
    have hα0 : γ.primPart.map (mapRingHom (algebraMap ℤ[T;T⁻¹] K[T;T⁻¹])) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (Polynomial.map_injective _ hinj)).mpr
        γ.isPrimitive_primPart.ne_zero
    have hdeg' : (γ.primPart.map (mapRingHom (algebraMap ℤ[T;T⁻¹] K[T;T⁻¹]))).natDegree ≤
        β.natDegree := by
      have h1 : (γ.map (mapRingHom (algebraMap ℤ[T;T⁻¹] K[T;T⁻¹]))).natDegree ≤ β.natDegree :=
        hdeg
      rwa [himg, natDegree_C_mul hc] at h1
    have hmem' : polyOp t (Polynomial.C (γ.content.map (algebraMap ℤ[T;T⁻¹] K[T;T⁻¹])) *
        γ.primPart.map (mapRingHom (algebraMap ℤ[T;T⁻¹] K[T;T⁻¹]))) ∈
        recurrenceIdeal t fun n => algebraMap ℤ[T;T⁻¹] K[T;T⁻¹] (g n) := by
      rw [← himg]
      exact hγmem
    have key := span_eq_map_of_polyOp_C_mul_mem t _ hα0 hc hmem'
      fun δ hδ hlt => hmin δ hδ (hlt.trans_le hdeg')
    exact ⟨γ.primPart, (generatesRecurrence_iff t _ _).mpr key.1, γ.isPrimitive_primPart,
      fun β' hβ' => key.2 β' ((generatesRecurrence_iff t _ β').mp hβ')⟩

/-- The unknot in the sources' normalisation: the operator `t² (M² - 1) L - (t⁴ M² - 1)` with
coefficients in `ℤ[t, t⁻¹][M]` is a recurrence polynomial, normalised over `ℤ[t, t⁻¹]`, of the
sequence of quantum integers with values in `K[t, t⁻¹]`, for a field `K` of characteristic zero
such as `ℂ`. -/
theorem isRecurrencePolynomial_unknot_laurent_int {K : Type*} [Field K] [CharZero K]
    (s : ℤ[T;T⁻¹]ˣ) (hs : (s : ℤ[T;T⁻¹]) = T 1) (t : K[T;T⁻¹]ˣ) (ht : (t : K[T;T⁻¹]) = T 1) :
    IsRecurrencePolynomial t
      (fun n : ℤ => (n.sign : K[T;T⁻¹]) * ∑ k ∈ Finset.range n.natAbs,
        (((t ^ 2) ^ ((n.natAbs : ℤ) - 1 - 2 * (k : ℤ)) : K[T;T⁻¹]ˣ) : K[T;T⁻¹]))
      (Polynomial.C (Polynomial.C ((s ^ 2 : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * (X ^ 2 - 1)) * X -
        Polynomial.C (Polynomial.C ((s ^ 4 : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * X ^ 2 - 1)) := by
  apply IsRecurrencePolynomial.of_map_algebraMap
  · exact unknotPoly_isPrimitive s fun h => by
      have := laurent_zpow_eq_one s hs (k := 4) (by exact_mod_cast h)
      omega
  · have hst : algebraMap ℤ[T;T⁻¹] K[T;T⁻¹] (s : ℤ[T;T⁻¹]) = (t : K[T;T⁻¹]) := by
      rw [hs, ht]
      exact (AddMonoidAlgebra.mapRingHom_single ..).trans (by rw [map_one]; rfl)
    have himg : (Polynomial.C (Polynomial.C ((s ^ 2 : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * (X ^ 2 - 1)) * X -
          Polynomial.C (Polynomial.C ((s ^ 4 : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * X ^ 2 - 1)).map
          (mapRingHom (algebraMap ℤ[T;T⁻¹] K[T;T⁻¹])) =
        Polynomial.C (Polynomial.C ((t ^ 2 : K[T;T⁻¹]ˣ) : K[T;T⁻¹]) * (X ^ 2 - 1)) * X -
          Polynomial.C (Polynomial.C ((t ^ 4 : K[T;T⁻¹]ˣ) : K[T;T⁻¹]) * X ^ 2 - 1) := by
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
        Polynomial.coe_mapRingHom, Polynomial.map_pow, Polynomial.map_one,
        Units.val_pow_eq_pow_val, map_pow, hst]
    rw [himg]
    exact isRecurrencePolynomial_unknot_laurent t ht

/-- Twice the recurrence polynomial of the unknot is not a recurrence polynomial normalised over
`ℤ[t, t⁻¹]`, the constant `2` not being a unit there. -/
theorem not_isRecurrencePolynomial_two_mul_unknot_laurent_int {K : Type*} [Field K] [CharZero K]
    (s : ℤ[T;T⁻¹]ˣ) (t : K[T;T⁻¹]ˣ) (f : ℤ → K[T;T⁻¹]) :
    ¬ IsRecurrencePolynomial t f
      (Polynomial.C (Polynomial.C (2 : ℤ[T;T⁻¹])) *
        (Polynomial.C (Polynomial.C ((s ^ 2 : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * (X ^ 2 - 1)) * X -
          Polynomial.C (Polynomial.C ((s ^ 4 : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * X ^ 2 - 1))) := by
  intro h
  have h2 : IsUnit (2 : ℤ) := by
    have h' := h.isUnit_of_C_mul.map (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ))
    rwa [map_ofNat] at h'
  rw [Int.isUnit_iff] at h2
  omega

/-- The right-handed trefoil over `K[t, t⁻¹]`, for a domain `K`: the operator
`P = (t⁴ M¹⁰ - M⁶) L² - (t² M¹⁰ + t⁻¹⁸ - t⁻¹⁰ M⁶ - t⁻¹⁴ M⁴) L + (t⁻¹⁶ - t⁻⁴ M⁴)` is a recurrence
polynomial of the function
`J(n) = t ^ (2 - 2 n) [n]' ∑_{k < n} t ^ (-4 n k) ∏_{i = 1}^{k} (1 - t ^ (4 i - 4 n))` for `n ≥ 0`,
with `[n]' = ∑_{j < n} t ^ (-4 j)`, and `J(-n) = -J(n)`: the source's formula for the coloured
Jones function of the right-handed trefoil without the sign `(-1) ^ (n - 1)`. -/
theorem isRecurrencePolynomial_trefoil_laurent {K : Type*} [CommRing K] [IsDomain K]
    (t : K[T;T⁻¹]ˣ) (ht : (t : K[T;T⁻¹]) = T 1) :
    IsRecurrencePolynomial t
      (fun n : ℤ => (n.sign : K[T;T⁻¹]) *
        (((t ^ (2 - 2 * (n.natAbs : ℤ)) : K[T;T⁻¹]ˣ) : K[T;T⁻¹]) *
          (∑ j ∈ Finset.range n.natAbs, ((t ^ (-4 * (j : ℤ)) : K[T;T⁻¹]ˣ) : K[T;T⁻¹])) *
          ∑ k ∈ Finset.range n.natAbs,
            ((t ^ (-4 * (n.natAbs : ℤ) * (k : ℤ)) : K[T;T⁻¹]ˣ) : K[T;T⁻¹]) *
              ∏ i ∈ Finset.range k,
                (1 - ((t ^ (4 * ((i : ℤ) + 1) - 4 * (n.natAbs : ℤ)) : K[T;T⁻¹]ˣ) : K[T;T⁻¹]))))
      (Polynomial.C (Polynomial.C ((t ^ (4 : ℤ) : K[T;T⁻¹]ˣ) : K[T;T⁻¹]) * X ^ 10 - X ^ 6) * X ^ 2 -
        Polynomial.C (Polynomial.C ((t ^ (2 : ℤ) : K[T;T⁻¹]ˣ) : K[T;T⁻¹]) * X ^ 10 +
          Polynomial.C ((t ^ (-18 : ℤ) : K[T;T⁻¹]ˣ) : K[T;T⁻¹]) -
          Polynomial.C ((t ^ (-10 : ℤ) : K[T;T⁻¹]ˣ) : K[T;T⁻¹]) * X ^ 6 -
          Polynomial.C ((t ^ (-14 : ℤ) : K[T;T⁻¹]ˣ) : K[T;T⁻¹]) * X ^ 4) * X +
        Polynomial.C (Polynomial.C ((t ^ (-16 : ℤ) : K[T;T⁻¹]ˣ) : K[T;T⁻¹]) -
          Polynomial.C ((t ^ (-4 : ℤ) : K[T;T⁻¹]ˣ) : K[T;T⁻¹]) * X ^ 4) :
        K[T;T⁻¹][X][X]) := by
  have hf : (fun n : ℤ => (n.sign : K[T;T⁻¹]) *
      (((t ^ (2 - 2 * (n.natAbs : ℤ)) : K[T;T⁻¹]ˣ) : K[T;T⁻¹]) *
        (∑ j ∈ Finset.range n.natAbs, ((t ^ (-4 * (j : ℤ)) : K[T;T⁻¹]ˣ) : K[T;T⁻¹])) *
        ∑ k ∈ Finset.range n.natAbs,
          ((t ^ (-4 * (n.natAbs : ℤ) * (k : ℤ)) : K[T;T⁻¹]ˣ) : K[T;T⁻¹]) *
            ∏ i ∈ Finset.range k,
              (1 - ((t ^ (4 * ((i : ℤ) + 1) - 4 * (n.natAbs : ℤ)) : K[T;T⁻¹]ˣ) : K[T;T⁻¹])))) =
      trefoilSeq t := funext fun n => (trefoilSeq_eq t n).symm
  rw [hf]
  exact (isRecurrencePolynomial_self_iff t _ _).mpr
    ⟨(generatesRecurrence_iff t _ _).mpr (span_trefoilPoly t ht),
      trefoilPoly_isPrimitive t (fun h => by
        have := laurent_zpow_eq_one t ht (k := 8) (by exact_mod_cast h)
        omega),
      fun β hβ => natDegree_le_of_span_eq t (trefoilPoly_coeff_zero_ne_zero t)
        ((span_trefoilPoly t ht).trans ((generatesRecurrence_iff t _ β).mp hβ).symm)⟩

/-- Every recurrence polynomial of the right-handed trefoil, over whatever subring its
coefficients are normalised, has degree `2` in `L`: greater than `1`, as the theorem of Lê and
Tran asks. -/
theorem IsRecurrencePolynomial.natDegree_trefoil_laurent {K : Type*} [CommRing K] [IsDomain K]
    {A : Type*} [CommRing A] [Algebra A K[T;T⁻¹]] [FaithfulSMul A K[T;T⁻¹]]
    (t : K[T;T⁻¹]ˣ) (ht : (t : K[T;T⁻¹]) = T 1) {α : A[X][X]}
    (h : IsRecurrencePolynomial t
      (fun n : ℤ => (n.sign : K[T;T⁻¹]) *
        (((t ^ (2 - 2 * (n.natAbs : ℤ)) : K[T;T⁻¹]ˣ) : K[T;T⁻¹]) *
          (∑ j ∈ Finset.range n.natAbs, ((t ^ (-4 * (j : ℤ)) : K[T;T⁻¹]ˣ) : K[T;T⁻¹])) *
          ∑ k ∈ Finset.range n.natAbs,
            ((t ^ (-4 * (n.natAbs : ℤ) * (k : ℤ)) : K[T;T⁻¹]ˣ) : K[T;T⁻¹]) *
              ∏ i ∈ Finset.range k,
                (1 - ((t ^ (4 * ((i : ℤ) + 1) - 4 * (n.natAbs : ℤ)) : K[T;T⁻¹]ˣ) : K[T;T⁻¹]))))
      α) :
    α.natDegree = 2 := by
  rw [h.natDegree_eq (isRecurrencePolynomial_trefoil_laurent t ht)]
  exact natDegree_trefoilPoly t

/-- For the right-handed trefoil the recurrence polynomial annihilates the function, as the source
says of the coloured Jones function of a knot: every recurrence polynomial over `K[t, t⁻¹]`, for a
field `K`, of the function `J` of the trefoil, among them the operator `P`, lies in the recurrence
ideal of `J`. -/
theorem IsRecurrencePolynomial.trefoil_laurent_mem {K : Type*} [Field K] (t : K[T;T⁻¹]ˣ)
    (ht : (t : K[T;T⁻¹]) = T 1) {f : ℤ → K[T;T⁻¹]}
    (hf : ∀ n : ℤ, f n = (n.sign : K[T;T⁻¹]) *
      (((t ^ (2 - 2 * (n.natAbs : ℤ)) : K[T;T⁻¹]ˣ) : K[T;T⁻¹]) *
        (∑ j ∈ Finset.range n.natAbs, ((t ^ (-4 * (j : ℤ)) : K[T;T⁻¹]ˣ) : K[T;T⁻¹])) *
        ∑ k ∈ Finset.range n.natAbs,
          ((t ^ (-4 * (n.natAbs : ℤ) * (k : ℤ)) : K[T;T⁻¹]ˣ) : K[T;T⁻¹]) *
            ∏ i ∈ Finset.range k,
              (1 - ((t ^ (4 * ((i : ℤ) + 1) - 4 * (n.natAbs : ℤ)) : K[T;T⁻¹]ˣ) : K[T;T⁻¹]))))
    {α : K[T;T⁻¹][X][X]} (h : IsRecurrencePolynomial t f α) :
    polynomialOperator t α ∈ recurrenceIdeal t f := by
  obtain rfl : f = trefoilSeq t := funext fun n => (hf n).trans (trefoilSeq_eq t n).symm
  have hP : IsRecurrencePolynomial t (trefoilSeq t) (trefoilPoly t) := by
    rw [show trefoilSeq t = _ from funext (trefoilSeq_eq t)]
    exact isRecurrencePolynomial_trefoil_laurent t ht
  obtain ⟨u, rfl⟩ := hP.eq_unit_mul_laurent h
  rw [polynomialOperator_eq_polyOp, polyOp_C_mul]
  exact Ideal.mul_mem_left _ _ (polyOp_trefoilPoly_mem t)

/-- The right-handed trefoil in the sources' normalisation: the operator `P` with coefficients in
`ℤ[t, t⁻¹][M]` is a recurrence polynomial, normalised over `ℤ[t, t⁻¹]`, of the coloured Jones
function of the right-handed trefoil with values in `K[t, t⁻¹]`, for a field `K` of characteristic
zero such as `ℂ`. -/
theorem isRecurrencePolynomial_trefoil_laurent_int {K : Type*} [Field K] [CharZero K]
    (s : ℤ[T;T⁻¹]ˣ) (hs : (s : ℤ[T;T⁻¹]) = T 1) (t : K[T;T⁻¹]ˣ) (ht : (t : K[T;T⁻¹]) = T 1) :
    IsRecurrencePolynomial t
      (fun n : ℤ => (n.sign : K[T;T⁻¹]) *
        (((t ^ (2 - 2 * (n.natAbs : ℤ)) : K[T;T⁻¹]ˣ) : K[T;T⁻¹]) *
          (∑ j ∈ Finset.range n.natAbs, ((t ^ (-4 * (j : ℤ)) : K[T;T⁻¹]ˣ) : K[T;T⁻¹])) *
          ∑ k ∈ Finset.range n.natAbs,
            ((t ^ (-4 * (n.natAbs : ℤ) * (k : ℤ)) : K[T;T⁻¹]ˣ) : K[T;T⁻¹]) *
              ∏ i ∈ Finset.range k,
                (1 - ((t ^ (4 * ((i : ℤ) + 1) - 4 * (n.natAbs : ℤ)) : K[T;T⁻¹]ˣ) : K[T;T⁻¹]))))
      (Polynomial.C (Polynomial.C ((s ^ (4 : ℤ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * X ^ 10 - X ^ 6) * X ^ 2 -
        Polynomial.C (Polynomial.C ((s ^ (2 : ℤ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * X ^ 10 +
          Polynomial.C ((s ^ (-18 : ℤ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) -
          Polynomial.C ((s ^ (-10 : ℤ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * X ^ 6 -
          Polynomial.C ((s ^ (-14 : ℤ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * X ^ 4) * X +
        Polynomial.C (Polynomial.C ((s ^ (-16 : ℤ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) -
          Polynomial.C ((s ^ (-4 : ℤ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * X ^ 4) :
        ℤ[T;T⁻¹][X][X]) := by
  apply IsRecurrencePolynomial.of_map_algebraMap
  · exact trefoilPoly_isPrimitive s fun h => by
      have := laurent_zpow_eq_one s hs (k := 8) (by exact_mod_cast h)
      omega
  · have hk : ∀ k : ℤ, algebraMap ℤ[T;T⁻¹] K[T;T⁻¹] ((s ^ k : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
        ((t ^ k : K[T;T⁻¹]ˣ) : K[T;T⁻¹]) := by
      intro k
      rw [laurent_val_zpow s hs, laurent_val_zpow t ht]
      exact (AddMonoidAlgebra.mapRingHom_single ..).trans (by rw [map_one]; rfl)
    have himg : (trefoilPoly s).map (mapRingHom (algebraMap ℤ[T;T⁻¹] K[T;T⁻¹])) =
        trefoilPoly t := by
      simp only [trefoilPoly, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_X, Polynomial.coe_mapRingHom, Polynomial.map_pow, hk]
    rw [show (Polynomial.C (Polynomial.C ((s ^ (4 : ℤ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * X ^ 10 - X ^ 6) *
          X ^ 2 -
        Polynomial.C (Polynomial.C ((s ^ (2 : ℤ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * X ^ 10 +
          Polynomial.C ((s ^ (-18 : ℤ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) -
          Polynomial.C ((s ^ (-10 : ℤ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * X ^ 6 -
          Polynomial.C ((s ^ (-14 : ℤ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * X ^ 4) * X +
        Polynomial.C (Polynomial.C ((s ^ (-16 : ℤ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) -
          Polynomial.C ((s ^ (-4 : ℤ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * X ^ 4) :
        ℤ[T;T⁻¹][X][X]) = trefoilPoly s from rfl, himg]
    exact isRecurrencePolynomial_trefoil_laurent t ht

/-- The value at `t = -1` of the recurrence polynomial of the right-handed trefoil: every
recurrence polynomial with coefficients in `ℤ[t, t⁻¹][M]` of its coloured Jones function becomes,
on putting `t = -1`, the polynomial `(M⁴ - 1) (L - 1) (L M⁶ + 1)` or its negative. -/
theorem IsRecurrencePolynomial.map_trefoil_laurent_int {K : Type*} [Field K] [CharZero K]
    (t : K[T;T⁻¹]ˣ) (ht : (t : K[T;T⁻¹]) = T 1) {α : ℤ[T;T⁻¹][X][X]}
    (h : IsRecurrencePolynomial t
      (fun n : ℤ => (n.sign : K[T;T⁻¹]) *
        (((t ^ (2 - 2 * (n.natAbs : ℤ)) : K[T;T⁻¹]ˣ) : K[T;T⁻¹]) *
          (∑ j ∈ Finset.range n.natAbs, ((t ^ (-4 * (j : ℤ)) : K[T;T⁻¹]ˣ) : K[T;T⁻¹])) *
          ∑ k ∈ Finset.range n.natAbs,
            ((t ^ (-4 * (n.natAbs : ℤ) * (k : ℤ)) : K[T;T⁻¹]ˣ) : K[T;T⁻¹]) *
              ∏ i ∈ Finset.range k,
                (1 - ((t ^ (4 * ((i : ℤ) + 1) - 4 * (n.natAbs : ℤ)) : K[T;T⁻¹]ˣ) : K[T;T⁻¹]))))
      α) :
    α.map (Polynomial.mapRingHom (LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ))) =
        Polynomial.C (X ^ 4 - 1) * (X - 1) * (Polynomial.C (X ^ 6) * X + 1) ∨
      α.map (Polynomial.mapRingHom (LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ))) =
        -(Polynomial.C (X ^ 4 - 1) * (X - 1) * (Polynomial.C (X ^ 6) * X + 1)) := by
  have hs : ((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]) = T 1 := IsUnit.unit_spec _
  have hP : IsRecurrencePolynomial t _ (trefoilPoly (isUnit_T (R := ℤ) 1).unit) :=
    isRecurrencePolynomial_trefoil_laurent_int (K := K) _ hs t ht
  have hmap : (trefoilPoly (isUnit_T (R := ℤ) 1).unit).map
      (Polynomial.mapRingHom (LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ))) =
      Polynomial.C (X ^ 4 - 1) * (X - 1) * (Polynomial.C (X ^ 6) * X + 1) :=
    trefoilPoly_map _ _ (by rw [hs, LaurentPolynomial.eval₂_T, zpow_one]; rfl)
  have hunit : ∀ (u : ℤˣ) (Q : ℤ[X][X]), Polynomial.C (Polynomial.C (u : ℤ)) * Q = Q ∨
      Polynomial.C (Polynomial.C (u : ℤ)) * Q = -Q := by
    intro u Q
    rcases Int.units_eq_one_or u with rfl | rfl
    · left
      rw [Units.val_one, Polynomial.C_1, Polynomial.C_1, one_mul]
    · right
      rw [Units.val_neg, Units.val_one, Polynomial.C_neg, Polynomial.C_neg, Polynomial.C_1,
        Polynomial.C_1]
      ring
  have hε : ∀ a : ℤ, LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (T a) =
      (((-1 : ℤˣ) ^ a : ℤˣ) : ℤ) := fun a => LaurentPolynomial.eval₂_T ..
  obtain ⟨a, rfl | rfl⟩ := (hP.int_laurent_iff α).mp h
  · rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.coe_mapRingHom, Polynomial.map_C, hε,
      hmap]
    exact hunit _ _
  · rw [Polynomial.map_neg, Polynomial.map_mul, Polynomial.map_C, Polynomial.coe_mapRingHom,
      Polynomial.map_C, hε, hmap]
    rcases hunit ((-1 : ℤˣ) ^ a)
      (Polynomial.C (X ^ 4 - 1) * (X - 1) * (Polynomial.C (X ^ 6) * X + 1)) with h1 | h1
    · right
      rw [h1]
    · left
      rw [h1, neg_neg]

end LaurentCoefficients

/-- The unknot over `ℚ` at `t = 2`: the sequence `n ↦ (4 ^ n - 4 ^ (-n)) / (4 - 1 / 4)` has the
recurrence polynomial `4 (M² - 1) L - (16 M² - 1)`. -/
theorem isRecurrencePolynomial_unknot_two :
    IsRecurrencePolynomial (Units.mk0 (2 : ℚ) two_ne_zero)
      (fun n : ℤ => ((4 : ℚ) ^ n - 4 ^ (-n)) / (4 - 1 / 4))
      (C (C 4 * (X ^ 2 - 1)) * X - C (C 16 * X ^ 2 - 1) : ℚ[X][X]) := by
  rw [← unknotSeq_two, ← unknotPoly_two]
  exact isRecurrencePolynomial_unknot _ fun _ h => rat_two_zpow_eq_one h

/-- Over `ℚ` at `t = 2` the constant `1` is not a recurrence polynomial of the sequence
`n ↦ (4 ^ n - 4 ^ (-n)) / (4 - 1 / 4)`. -/
theorem not_isRecurrencePolynomial_unknot_two_one :
    ¬ IsRecurrencePolynomial (Units.mk0 (2 : ℚ) two_ne_zero)
      (fun n : ℤ => ((4 : ℚ) ^ n - 4 ^ (-n)) / (4 - 1 / 4)) (1 : ℚ[X][X]) := by
  intro h
  have h1 := h.natDegree_eq isRecurrencePolynomial_unknot_two
  rw [natDegree_one, ← unknotPoly_two, natDegree_unknotPoly] at h1
  exact absurd h1 (by norm_num)

/-- The unknot with integer coefficients: over `ℚ` at `t = 2`, the polynomial
`4 (M² - 1) L - (16 M² - 1)` with coefficients in `ℤ[M]` is a recurrence polynomial, normalised
over `ℤ`, of the sequence `n ↦ (4 ^ n - 4 ^ (-n)) / (4 - 1 / 4)`. -/
theorem isRecurrencePolynomial_unknot_two_int :
    IsRecurrencePolynomial (Units.mk0 (2 : ℚ) two_ne_zero)
      (fun n : ℤ => ((4 : ℚ) ^ n - 4 ^ (-n)) / (4 - 1 / 4))
      (C (C 4 * (X ^ 2 - 1)) * X - C (C 16 * X ^ 2 - 1) : ℤ[X][X]) := by
  apply IsRecurrencePolynomial.of_map_algebraMap
  · intro r hr
    have h1 := (Polynomial.C_dvd_iff_dvd_coeff r _).mp hr 1
    have h0 := (Polynomial.C_dvd_iff_dvd_coeff r _).mp hr 0
    have e1 : (C (C 4 * (X ^ 2 - 1)) * X - C (C 16 * X ^ 2 - 1) : ℤ[X][X]).coeff 1 =
        C 4 * (X ^ 2 - 1) := by
      rw [coeff_sub, coeff_C_mul_X, coeff_C, if_pos rfl, if_neg one_ne_zero, sub_zero]
    have e0 : (C (C 4 * (X ^ 2 - 1)) * X - C (C 16 * X ^ 2 - 1) : ℤ[X][X]).coeff 0 =
        -(C 16 * X ^ 2 - 1) := by
      rw [coeff_sub, coeff_C_mul_X, coeff_C, if_neg zero_ne_one, if_pos rfl, zero_sub]
    rw [e1] at h1
    rw [e0] at h0
    have h15 : r ∣ (C (-15) : ℤ[X]) := by
      have h := dvd_add (h1.mul_left (C 4)) h0
      have e : (C 4 * (C 4 * (X ^ 2 - 1)) + -(C 16 * X ^ 2 - 1) : ℤ[X]) = C (-15) := by
        simp only [map_neg, map_ofNat]
        ring
      rwa [e] at h
    obtain ⟨s, hs⟩ := h15
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hs
      exact absurd (C_eq_zero.mp hs) (by norm_num)
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hs
      exact absurd (C_eq_zero.mp hs) (by norm_num)
    have hdeg : r.natDegree = 0 := by
      have h := congrArg natDegree hs
      rw [natDegree_C, natDegree_mul hr0 hs0] at h
      omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg] at h1 ⊢
    have hc15 : r.coeff 0 ∣ -15 := by
      have h := (Polynomial.C_dvd_iff_dvd_coeff (r.coeff 0) (C (-15) : ℤ[X])).mp
        ⟨s, by rw [← Polynomial.eq_C_of_natDegree_eq_zero hdeg]; exact hs⟩ 0
      rwa [coeff_C_zero] at h
    have hc4 : r.coeff 0 ∣ 4 := by
      have h := (Polynomial.C_dvd_iff_dvd_coeff (r.coeff 0) _).mp h1 2
      have e : (C 4 * (X ^ 2 - 1) : ℤ[X]).coeff 2 = 4 := by
        rw [coeff_C_mul, coeff_sub, coeff_X_pow, coeff_one]
        norm_num
      rwa [e] at h
    have hc1 : r.coeff 0 ∣ 1 := by
      have h := dvd_add (hc4.mul_left 4) hc15
      norm_num at h
      exact h
    exact Polynomial.isUnit_C.mpr (isUnit_of_dvd_one hc1)
  · have himg : (C (C 4 * (X ^ 2 - 1)) * X - C (C 16 * X ^ 2 - 1) : ℤ[X][X]).map
        (mapRingHom (algebraMap ℤ ℚ)) = C (C 4 * (X ^ 2 - 1)) * X - C (C 16 * X ^ 2 - 1) := by
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
        Polynomial.coe_mapRingHom, Polynomial.map_pow, Polynomial.map_one, algebraMap_int_eq,
        Int.coe_castRingHom, Int.cast_ofNat]
    rw [himg]
    exact isRecurrencePolynomial_unknot_two

/-- Twice that polynomial is not a recurrence polynomial normalised over `ℤ`: its coefficients
have the common divisor `2` in `ℤ[M]`. -/
theorem not_isRecurrencePolynomial_two_mul_unknot_two_int :
    ¬ IsRecurrencePolynomial (Units.mk0 (2 : ℚ) two_ne_zero)
      (fun n : ℤ => ((4 : ℚ) ^ n - 4 ^ (-n)) / (4 - 1 / 4))
      (C (C 2) * (C (C 4 * (X ^ 2 - 1)) * X - C (C 16 * X ^ 2 - 1)) : ℤ[X][X]) := by
  intro h
  have h2 := Polynomial.isUnit_C.mp (h.2.1 (C 2) (Dvd.intro _ rfl))
  rw [Int.isUnit_iff] at h2
  omega

/-- Normalised over `ℚ`, twice the polynomial is a recurrence polynomial of the same sequence:
the normalisation over a field does not see constant factors. -/
theorem isRecurrencePolynomial_two_mul_unknot_two :
    IsRecurrencePolynomial (Units.mk0 (2 : ℚ) two_ne_zero)
      (fun n : ℤ => ((4 : ℚ) ^ n - 4 ^ (-n)) / (4 - 1 / 4))
      (C (C 2) * (C (C 4 * (X ^ 2 - 1)) * X - C (C 16 * X ^ 2 - 1)) : ℚ[X][X]) :=
  isRecurrencePolynomial_unknot_two.unit_mul (Units.mk0 2 two_ne_zero)

/-- With integer coefficients the recurrence polynomial is determined up to its sign: over `ℚ` at
`t = 2`, the recurrence polynomials normalised over `ℤ` of the unknot sequence are
`4 (M² - 1) L - (16 M² - 1)` and its negative. -/
theorem isRecurrencePolynomial_unknot_two_int_iff (α : ℤ[X][X]) :
    IsRecurrencePolynomial (Units.mk0 (2 : ℚ) two_ne_zero)
        (fun n : ℤ => ((4 : ℚ) ^ n - 4 ^ (-n)) / (4 - 1 / 4)) α ↔
      α = C (C 4 * (X ^ 2 - 1)) * X - C (C 16 * X ^ 2 - 1) ∨
        α = -(C (C 4 * (X ^ 2 - 1)) * X - C (C 16 * X ^ 2 - 1)) := by
  have hneg : ∀ P : ℤ[X][X], C (C (((-1 : ℤˣ) : ℤ))) * P = -P := by
    intro P
    rw [Units.val_neg, Units.val_one, C_neg, C_neg, C_1, C_1]
    ring
  constructor
  · intro h
    obtain ⟨u, rfl⟩ := isRecurrencePolynomial_unknot_two_int.eq_unit_mul h
    rcases Int.units_eq_one_or u with rfl | rfl
    · left
      rw [Units.val_one, C_1, C_1, one_mul]
    · right
      exact hneg _
  · rintro (rfl | rfl)
    · exact isRecurrencePolynomial_unknot_two_int
    · have h := isRecurrencePolynomial_unknot_two_int.unit_mul (-1)
      rwa [hneg] at h

/-- Over `ℚ` at `t = 2`: the polynomial `M L` stands for the operator `M * L`. -/
theorem polynomialOperator_C_X_mul_X_two :
    polynomialOperator (Units.mk0 (2 : ℚ) two_ne_zero) (C X * X : ℚ[X][X]) =
      Skein.QuantumTorus.e (Units.mk0 (2 : ℚ) two_ne_zero) Skein.detForm (0, 1) *
        Skein.QuantumTorus.e (Units.mk0 (2 : ℚ) two_ne_zero) Skein.detForm (1, 0) := by
  have h := polynomialOperator_C_mul_X_pow (Units.mk0 (2 : ℚ) two_ne_zero) (X : ℚ[X]) 1
  rw [pow_one, aeval_X] at h
  exact h

/-- Over `ℚ`, the shift `L` is not a recurrence polynomial of the zero function. -/
theorem not_isRecurrencePolynomial_rat_zero_X :
    ¬ IsRecurrencePolynomial (1 : ℚˣ) (0 : ℤ → ℚ) (X : ℚ[X][X]) :=
  not_isRecurrencePolynomial_zero_X 1

/-- Over `ℚ`, the variable `M` is not a recurrence polynomial of the zero function. -/
theorem not_isRecurrencePolynomial_rat_zero_C_X :
    ¬ IsRecurrencePolynomial (1 : ℚˣ) (0 : ℤ → ℚ) (C X : ℚ[X][X]) :=
  not_isRecurrencePolynomial_zero_C_X 1

/-- At `t = 1` the quantum integer `[n]` is `n` and the operator of the unknot becomes
`(M² - 1) L - (M² - 1)`, which is not primitive, hence not a recurrence polynomial: the assumption
that `t` has infinite order cannot be dropped. -/
theorem not_isRecurrencePolynomial_unknotPoly_one :
    ¬ IsRecurrencePolynomial (1 : ℚˣ) (fun n : ℤ => (n : ℚ))
      (C (X ^ 2 - 1) * X - C (X ^ 2 - 1) : ℚ[X][X]) := by
  intro h
  have h2 := h.2.1 (X ^ 2 - 1) ⟨X - 1, by ring⟩
  have h3 := Polynomial.natDegree_eq_zero_of_isUnit h2
  rw [← C_1, natDegree_X_pow_sub_C] at h3
  exact absurd h3 (by norm_num)

end Instances

end QHolonomic
