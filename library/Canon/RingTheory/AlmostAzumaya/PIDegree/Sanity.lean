/-
Tests for the PI-degree of an algebra over a field.
-/
import Canon.RingTheory.AlmostAzumaya.PIDegree
import Canon.RingTheory.AlmostAzumaya.Sanity
import Canon.RingTheory.PIDegree.Sanity

/-!
# Tests for `Algebra.piDegree`

The PI-degree of an algebra over a field is the PI-degree of the underlying ring
(`Ring.piDegreeB`), so it does not depend on the field of scalars, and isomorphic algebras have
the same PI-degree.

Values.  It is `n` for the algebra of `n × n` matrices over a field or over a commutative domain,
`1` for a commutative algebra such as the polynomial ring, `2` for the real quaternions, `2` for
the order of the polynomial `2 × 2` matrices whose lower left entry is divisible by `X`, and `N`
for the rank two quantum torus at a parameter whose square has order `N`.  It is not the
dimension over the field of scalars, nor its square root: the algebra of `2 × 2` complex matrices
has dimension `4` and the polynomial ring has infinite dimension.

On the affine almost Azumaya algebras the PI-degree is positive and it is the only natural number
whose square is the dimension of `K ⊗[Z] A` over `K`, for the field of fractions `K` of the centre
`Z` of the definition and for every other one.  Over an algebraically closed field it bounds the
dimensions of the irreducible representations, and it is the dimension of one of them.

Default values.  On the free algebra on two generators, which is not a finitely generated module
over its centre, the value is `0`; on the product of the algebras of `2 × 2` and of `3 × 3`
rational matrices, which is not prime, it is `2`.
-/

namespace AlgebraPIDegreeSanity

open scoped TensorProduct

section Link

/-- The PI-degree of an algebra over a field is the PI-degree of its underlying ring. -/
theorem piDegree_eq_piDegreeB (k A : Type*) [Field k] [Ring A] [Algebra k A] :
    Algebra.piDegree k A = Ring.piDegreeB A := by
  rw [Ring.piDegreeB, Ring.rankOverCenter_eq_rank_fractionRing_tensorProduct k A]
  rfl

/-- The PI-degree does not depend on the field of scalars. -/
theorem piDegree_eq_of_algebra (k k' A : Type*) [Field k] [Field k'] [Ring A] [Algebra k A]
    [Algebra k' A] : Algebra.piDegree k A = Algebra.piDegree k' A := by
  rw [piDegree_eq_piDegreeB, piDegree_eq_piDegreeB]

/-- The complex `2 × 2` matrices have the same PI-degree as a real and as a complex algebra. -/
theorem piDegree_matrix_two_complex_real :
    Algebra.piDegree ℝ (Matrix (Fin 2) (Fin 2) ℂ) = 2 ∧
      Algebra.piDegree ℂ (Matrix (Fin 2) (Fin 2) ℂ) = 2 := by
  rw [piDegree_eq_piDegreeB, piDegree_eq_piDegreeB]
  exact ⟨PIDegreeSanity.piDegree_matrix ℂ 1, PIDegreeSanity.piDegree_matrix ℂ 1⟩

universe u

/-- Isomorphic algebras have the same PI-degree. -/
theorem piDegree_congr {k : Type*} [Field k] {A B : Type u} [Ring A] [Ring B] [Algebra k A]
    [Algebra k B] (e : A ≃ₐ[k] B) : Algebra.piDegree k A = Algebra.piDegree k B := by
  rw [piDegree_eq_piDegreeB, piDegree_eq_piDegreeB, Ring.piDegreeB, Ring.piDegreeB,
    Ring.rankOverCenter_congr e.toRingEquiv]

end Link

section Values

variable (k : Type*) [Field k]

/-- The PI-degree of the algebra of `n × n` matrices over a field, `n > 0`, is `n`. -/
theorem piDegree_matrix (n : ℕ) :
    Algebra.piDegree k (Matrix (Fin (n + 1)) (Fin (n + 1)) k) = n + 1 := by
  rw [piDegree_eq_piDegreeB, PIDegreeSanity.piDegree_matrix]

/-- The PI-degree of the algebra of `n × n` matrices, `n > 0`, over a commutative domain that is
an algebra over the field, for instance over a polynomial ring, is `n`. -/
theorem piDegree_matrix_of_isDomain (S : Type*) [CommRing S] [IsDomain S] [Algebra k S] (n : ℕ) :
    Algebra.piDegree k (Matrix (Fin (n + 1)) (Fin (n + 1)) S) = n + 1 := by
  rw [piDegree_eq_piDegreeB, PIDegreeSanity.piDegree_matrix]

/-- The PI-degree of the algebra of `2 × 2` complex matrices is `2`. -/
theorem piDegree_matrix_two_complex : Algebra.piDegree ℂ (Matrix (Fin 2) (Fin 2) ℂ) = 2 :=
  piDegree_matrix ℂ 1

/-- The PI-degree of the algebra of `3 × 3` rational matrices is `3`. -/
theorem piDegree_matrix_three_rat : Algebra.piDegree ℚ (Matrix (Fin 3) (Fin 3) ℚ) = 3 :=
  piDegree_matrix ℚ 2

/-- The PI-degree of the algebra of `2 × 2` complex matrices is not its dimension over the
complex numbers, which is `4`. -/
theorem piDegree_matrix_two_complex_ne_finrank :
    Algebra.piDegree ℂ (Matrix (Fin 2) (Fin 2) ℂ) ≠
      Module.finrank ℂ (Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [piDegree_matrix_two_complex, Module.finrank_matrix]
  simp

/-- The PI-degree of a commutative algebra is `1`. -/
theorem piDegree_of_commRing (S : Type*) [CommRing S] [Algebra k S] : Algebra.piDegree k S = 1 := by
  rw [piDegree_eq_piDegreeB, PIDegreeSanity.piDegree_of_commRing]

/-- The PI-degree of the polynomial ring in one variable over the complex numbers is `1`, though
its dimension over the complex numbers is infinite. -/
theorem piDegree_polynomial_complex : Algebra.piDegree ℂ (Polynomial ℂ) = 1 :=
  piDegree_of_commRing ℂ (Polynomial ℂ)

/-- The PI-degree of the complex polynomial ring is not the integer square root of its dimension
over the complex numbers: that dimension is infinite. -/
theorem piDegree_polynomial_complex_ne_sqrt_finrank :
    Algebra.piDegree ℂ (Polynomial ℂ) ≠ Nat.sqrt (Module.finrank ℂ (Polynomial ℂ)) := by
  rw [piDegree_polynomial_complex,
    Module.finrank_of_not_finite (Polynomial.not_finite (R := ℂ))]
  decide

/-- The PI-degree of the real quaternions is `2`. -/
theorem piDegree_quaternion : Algebra.piDegree ℝ (Quaternion ℝ) = 2 := by
  rw [piDegree_eq_piDegreeB, PIDegreeSanity.piDegree_quaternion]

/-- The order of the `2 × 2` matrices over the polynomial ring whose lower left entry is divisible
by `X`, an affine almost Azumaya algebra, has PI-degree `2`. -/
theorem piDegree_triangularOrder :
    IsAffineAlmostAzumaya k (AzumayaLocusSanity.triangularOrder (Polynomial k) Polynomial.X) ∧
      Algebra.piDegree k (AzumayaLocusSanity.triangularOrder (Polynomial k) Polynomial.X) = 2 := by
  rw [piDegree_eq_piDegreeB]
  exact AlmostAzumayaSanity.isAffineAlmostAzumaya_triangularOrder k

/-- The rank two quantum torus over a field, at a parameter `q` whose square has finite order
`N`, is affine almost Azumaya of PI-degree `N`. -/
theorem piDegree_quantumTorus (q : kˣ) (hN : 0 < orderOf (q ^ 2)) :
    IsAffineAlmostAzumaya k (Skein.QuantumTorus k q Skein.detForm) ∧
      Algebra.piDegree k (Skein.QuantumTorus k q Skein.detForm) = orderOf (q ^ 2) := by
  rw [piDegree_eq_piDegreeB]
  exact ⟨AlmostAzumayaSanity.isAffineAlmostAzumaya_quantumTorus k q hN,
    PIDegreeSanity.piDegree_quantumTorus q hN⟩

/-- The PI-degree of the rank two quantum torus over the complex numbers at `q = i` is `2`. -/
theorem piDegree_quantumTorus_complex_I :
    Algebra.piDegree ℂ
      (Skein.QuantumTorus ℂ (Units.mk0 Complex.I Complex.I_ne_zero) Skein.detForm) = 2 := by
  rw [piDegree_eq_piDegreeB, PIDegreeSanity.piDegree_quantumTorus_complex_I]

/-- A default value: the free algebra on two generators is not affine almost Azumaya, its
dimension over the field of fractions of its centre is infinite, and the value is `0`. -/
theorem piDegree_freeAlgebra :
    ¬ IsAffineAlmostAzumaya k (FreeAlgebra k (Fin 2)) ∧
      Algebra.piDegree k (FreeAlgebra k (Fin 2)) = 0 := by
  rw [piDegree_eq_piDegreeB]
  exact ⟨AlmostAzumayaSanity.not_isAffineAlmostAzumaya_freeAlgebra k,
    PIDegreeSanity.piDegree_freeAlgebra k⟩

/-- A default value: the product of the algebras of `2 × 2` and of `3 × 3` rational matrices is
not prime, so not affine almost Azumaya, and the value on it is `2`. -/
theorem piDegree_prod_matrix_two_three :
    ¬ IsAffineAlmostAzumaya ℚ (Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 3) (Fin 3) ℚ) ∧
      Algebra.piDegree ℚ (Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 3) (Fin 3) ℚ) = 2 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨-, ⟨-, hp⟩, -⟩
    rcases hp (1, 0) (0, 1) (fun r => by simp [Prod.ext_iff]) with h | h
    · exact one_ne_zero (congrArg Prod.fst h)
    · exact one_ne_zero (congrArg Prod.snd h)
  · rw [piDegree_eq_piDegreeB, PIDegreeSanity.piDegree_prod_matrix_two_three]

end Values

section AlmostAzumaya

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A]

/-- The PI-degree of an affine almost Azumaya algebra is positive. -/
theorem piDegree_pos (h : IsAffineAlmostAzumaya k A) : 0 < Algebra.piDegree k A := by
  rw [piDegree_eq_piDegreeB]
  exact (PIDegreeSanity.piDegree_pos_and_sq_eq h).1

/-- For an affine almost Azumaya algebra `A` with centre `Z`, the square of the PI-degree is the
dimension of `Frac Z ⊗[Z] A` over the field of fractions `Frac Z`. -/
theorem piDegree_sq_eq_finrank (h : IsAffineAlmostAzumaya k A) :
    Algebra.piDegree k A ^ 2 = Module.finrank (FractionRing (Subalgebra.center k A))
      (FractionRing (Subalgebra.center k A) ⊗[Subalgebra.center k A] A) := by
  rw [piDegree_eq_piDegreeB]
  exact (AlmostAzumayaSanity.piDegree_sq_eq_finrank_fractionRing h).2

/-- The choice of the field of fractions does not matter: for an affine almost Azumaya algebra
`A` with centre `Z` and every field of fractions `K` of `Z`, the square of the PI-degree is the
dimension of `K ⊗[Z] A` over `K`. -/
theorem piDegree_sq_eq_finrank_of_isFractionRing (h : IsAffineAlmostAzumaya k A) (K : Type*)
    [Field K] [Algebra (Subalgebra.center k A) K] [IsFractionRing (Subalgebra.center k A) K] :
    Algebra.piDegree k A ^ 2 = Module.finrank K (K ⊗[Subalgebra.center k A] A) := by
  rw [piDegree_sq_eq_finrank h]
  have h1 := IsLocalizedModule.lift_rank_eq (nonZeroDivisors (Subalgebra.center k A))
    (TensorProduct.mk (Subalgebra.center k A) K A 1) le_rfl
  rw [← IsLocalization.rank_eq K (nonZeroDivisors (Subalgebra.center k A)) le_rfl] at h1
  have h2 := IsLocalizedModule.rank_eq (nonZeroDivisors (Subalgebra.center k A)) le_rfl
    (TensorProduct.mk (Subalgebra.center k A) (FractionRing (Subalgebra.center k A)) A 1)
  rw [← IsLocalization.rank_eq (FractionRing (Subalgebra.center k A))
    (nonZeroDivisors (Subalgebra.center k A)) le_rfl] at h2
  have h3 := congrArg Cardinal.toNat h1
  rw [Cardinal.toNat_lift, Cardinal.toNat_lift] at h3
  exact (congrArg Cardinal.toNat h2).trans h3.symm

/-- The PI-degree of an affine almost Azumaya algebra `A` with centre `Z` is the only natural
number whose square is the dimension of `Frac Z ⊗[Z] A` over `Frac Z`. -/
theorem eq_piDegree_of_sq_eq_finrank (h : IsAffineAlmostAzumaya k A) {D : ℕ}
    (hD : D ^ 2 = Module.finrank (FractionRing (Subalgebra.center k A))
      (FractionRing (Subalgebra.center k A) ⊗[Subalgebra.center k A] A)) :
    D = Algebra.piDegree k A := by
  rw [← piDegree_sq_eq_finrank h] at hD
  exact Nat.pow_left_injective (n := 2) (by norm_num) hD

variable [IsAlgClosed k]

/-- Over an algebraically closed field, an irreducible representation of dimension `n` of an
affine almost Azumaya algebra, that is a surjective homomorphism onto the algebra of `n × n`
matrices, has `n` at most the PI-degree. -/
theorem le_piDegree_of_surjective (h : IsAffineAlmostAzumaya k A) {n : ℕ}
    (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (hρ : Function.Surjective ρ) :
    n ≤ Algebra.piDegree k A := by
  rw [piDegree_eq_piDegreeB]
  exact PIDegreeSanity.le_piDegree_of_surjective h ρ hρ

/-- Over an algebraically closed field, an affine almost Azumaya algebra has an irreducible
representation whose dimension is the PI-degree `D`: a surjective homomorphism onto the algebra
of `D × D` matrices. -/
theorem exists_surjective_algHom_matrix_piDegree (h : IsAffineAlmostAzumaya k A) :
    ∃ ρ : A →ₐ[k] Matrix (Fin (Algebra.piDegree k A)) (Fin (Algebra.piDegree k A)) k,
      Function.Surjective ρ := by
  rw [piDegree_eq_piDegreeB]
  exact PIDegreeSanity.exists_surjective_algHom_matrix_piDegree h

end AlmostAzumaya

end AlgebraPIDegreeSanity
