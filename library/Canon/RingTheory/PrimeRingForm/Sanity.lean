/-
Tests for prime rings in the elementwise form.
-/
import Canon.RingTheory.PrimeRingForm
import Canon.RingTheory.PrimeRing.Sanity

/-!
# Tests for `Ring.IsPrimeRing`

* The notion agrees with `IsPrimeRingB`.
* Examples: the integers, nontrivial rings without zero divisors, matrix rings of positive size
  over a domain (which have zero divisors), simple rings.
* Non-examples: the zero ring, the product `ℤ × ℤ`, the ring `ℤ/4` and the matrices over it.
* Properties: a commutative ring is prime exactly when it is a domain; a quotient of a
  commutative ring is prime exactly when the ideal is prime; the centre of a prime ring is a
  domain; a ring is prime exactly when it is nontrivial and the product of two non-zero left
  ideals is not zero; a prime algebra of finite dimension over an algebraically closed field is a
  matrix algebra.
-/

namespace Ring.IsPrimeRing.Sanity

open Matrix

/-- The notion agrees with `IsPrimeRingB`, which asks for a nontrivial ring in place of
`1 ≠ 0`. -/
theorem iff_isPrimeRingB (R : Type*) [Ring R] : Ring.IsPrimeRing R ↔ IsPrimeRingB R :=
  ⟨fun h => ⟨⟨⟨1, 0, h.1⟩⟩, h.2⟩, fun h => ⟨by have := h.1; exact one_ne_zero, h.2⟩⟩

/-- A nontrivial ring without zero divisors is prime. -/
theorem of_noZeroDivisors (R : Type*) [Ring R] [Nontrivial R] [NoZeroDivisors R] :
    Ring.IsPrimeRing R :=
  (iff_isPrimeRingB R).2 (PrimeRingSanity.isPrimeRing_of_noZeroDivisors R)

/-- The ring of integers is prime. -/
theorem int : Ring.IsPrimeRing ℤ :=
  of_noZeroDivisors ℤ

/-- A commutative ring is prime if and only if it is an integral domain. -/
theorem iff_isDomain (R : Type*) [CommRing R] : Ring.IsPrimeRing R ↔ IsDomain R :=
  (iff_isPrimeRingB R).trans (PrimeRingSanity.isPrimeRing_iff_isDomain R)

/-- Matrix rings of positive size over a domain are prime. -/
theorem matrix (D : Type*) [Ring D] [IsDomain D] (n : ℕ) :
    Ring.IsPrimeRing (Matrix (Fin (n + 1)) (Fin (n + 1)) D) :=
  (iff_isPrimeRingB _).2 (PrimeRingSanity.isPrimeRing_matrix D n)

/-- The ring of `2 × 2` integer matrices is prime, although it has zero divisors. -/
theorem matrix_two_int : Ring.IsPrimeRing (Matrix (Fin 2) (Fin 2) ℤ) :=
  matrix ℤ 1

/-- A simple ring is prime. -/
theorem of_isSimpleRing (R : Type*) [Ring R] [IsSimpleRing R] : Ring.IsPrimeRing R :=
  (iff_isPrimeRingB R).2 (PrimeRingSanity.isPrimeRing_of_isSimpleRing R)

/-- The zero ring is not prime: there `1 = 0`. -/
theorem not_punit : ¬ Ring.IsPrimeRing PUnit :=
  fun h => h.1 rfl

/-- The product `ℤ × ℤ` is not prime: `(1, 0) r (0, 1) = 0` for every `r`. -/
theorem not_prod : ¬ Ring.IsPrimeRing (ℤ × ℤ) :=
  fun h => PrimeRingSanity.not_isPrimeRing_prod ((iff_isPrimeRingB _).1 h)

/-- The ring `ℤ/4`, which has a non-zero nilpotent element, is not prime. -/
theorem not_zmod_four : ¬ Ring.IsPrimeRing (ZMod 4) :=
  fun h => PrimeRingSanity.not_isPrimeRing_zmod_four ((iff_isPrimeRingB _).1 h)

/-- The `2 × 2` matrices over `ℤ/4` are not prime: the scalar matrix `2` squares to zero. -/
theorem not_matrix_zmod_four : ¬ Ring.IsPrimeRing (Matrix (Fin 2) (Fin 2) (ZMod 4)) :=
  fun h => PrimeRingSanity.not_isPrimeRing_matrix_zmod_four ((iff_isPrimeRingB _).1 h)

/-- The centre of a prime ring is an integral domain. -/
theorem isDomain_center (R : Type*) [Ring R] (h : Ring.IsPrimeRing R) :
    IsDomain (Subring.center R) :=
  PrimeRingSanity.isDomain_center_of_isPrimeRing R ((iff_isPrimeRingB R).1 h)

/-- For a commutative ring, the quotient by an ideal is a prime ring exactly when the ideal is
prime. -/
theorem quotient_iff (R : Type*) [CommRing R] (I : Ideal R) :
    Ring.IsPrimeRing (R ⧸ I) ↔ I.IsPrime :=
  (iff_isPrimeRingB _).trans (PrimeRingSanity.isPrimeRing_quotient_iff R I)

/-- A ring is prime if and only if it is nontrivial and the product of two non-zero left ideals
is not zero. -/
theorem iff_ideal_mul (R : Type*) [Ring R] :
    Ring.IsPrimeRing R ↔ Nontrivial R ∧ ∀ I J : Ideal R, I * J = ⊥ → I = ⊥ ∨ J = ⊥ :=
  (iff_isPrimeRingB R).trans (PrimeRingSanity.isPrimeRing_iff_ideal_mul R)

/-- A prime algebra of finite dimension over an algebraically closed field is isomorphic to an
algebra of square matrices of positive size over the field. -/
theorem exists_algEquiv_matrix (k R : Type*) [Field k] [IsAlgClosed k] [Ring R] [Algebra k R]
    [FiniteDimensional k R] (h : Ring.IsPrimeRing R) :
    ∃ n : ℕ, 0 < n ∧ Nonempty (R ≃ₐ[k] Matrix (Fin n) (Fin n) k) :=
  PrimeRingSanity.exists_algEquiv_matrix_of_isPrimeRing k R ((iff_isPrimeRingB R).1 h)

end Ring.IsPrimeRing.Sanity
