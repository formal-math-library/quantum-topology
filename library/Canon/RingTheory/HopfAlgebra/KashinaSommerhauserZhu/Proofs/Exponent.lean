/-
The exponent of a semisimple Hopf algebra in characteristic zero: proofs.
-/
import Canon.RingTheory.HopfAlgebra.KashinaSommerhauserZhu.Statements
import Canon.Lemmas.RefHopf.Semisimple

/-!
# The exponent of a semisimple Hopf algebra: proofs

* `Hopf.exponent_dvd_finrank_pow_three_proved`: the exponent is finite and divides the cube of
  the dimension.
* `Hopf.prime_dvd_exponent_of_dvd_finrank_proved`, `Hopf.prime_dvd_finrank_and_exponent_proved`:
  the exponent and the dimension have the same prime divisors.
-/

namespace Hopf

variable {K H : Type*} [Field K] [IsAlgClosed K] [CharZero K] [Ring H] [HopfAlgebra K H]
  [IsSemisimpleRing H]

/-- The exponent is finite and divides the cube of the dimension.

Route: finite dimension is `Hopf.finiteDimensional_of_isSemisimpleRing`; the bound of Etingof
and Gelaki is `Hopf.exponent_dvd_finrank_cube_of_isSemisimpleRing`, by determinants of the
R-matrix of the Drinfeld double. -/
theorem exponent_dvd_finrank_pow_three_proved :
    exponent K H ≠ 0 ∧ exponent K H ∣ Module.finrank K H ^ 3 :=
  ⟨(exponent_pos_of_isSemisimpleRing K H).ne', exponent_dvd_finrank_cube_of_semisimple K H⟩

/-- Cauchy's theorem for semisimple Hopf algebras.

Route: Larson–Radford is `Hopf.isInvolutory_of_isSemisimpleRing`. Departure: a cyclic rotation
of prime power order, congruent to one modulo the exponent, has trace one on the invariants
(`Hopf.prime_dvd_of_convPow_id_eq_one`), in place of the published Galois argument on Sweedler
powers of the integral. -/
theorem prime_dvd_exponent_of_dvd_finrank_proved (p : ℕ) (hp : p.Prime)
    (h : p ∣ Module.finrank K H) : exponent K H ≠ 0 ∧ p ∣ exponent K H :=
  ⟨(exponent_pos_of_isSemisimpleRing K H).ne',
    (prime_dvd_finrank_iff_dvd_exponent_of_isSemisimpleRing K H hp).1 h⟩

/-- The dimension and the exponent have the same prime divisors.

Route: one direction is Cauchy's theorem (`Hopf.prime_dvd_of_convPow_id_eq_one`); for the other,
in place of the divisibility of the cube, the identity has an order all of whose primes divide
the dimension (`Hopf.exists_convPow_id_eq_one_and_forall_prime_dvd`). -/
theorem prime_dvd_finrank_and_exponent_proved (p : ℕ) (hp : p.Prime) :
    (p ∣ Module.finrank K H → p ∣ exponent K H) ∧
      (p ∣ exponent K H → p ∣ Module.finrank K H) :=
  ⟨(prime_dvd_finrank_iff_dvd_exponent_of_isSemisimpleRing K H hp).1,
    (prime_dvd_finrank_iff_dvd_exponent_of_isSemisimpleRing K H hp).2⟩

end Hopf
