/-
Tests for the basis of a quantum torus over its centre.
-/
import Canon.Published2.QuantumTorus.CenterBasis
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Tests for `Published2.QuantumTorus.centerBasis`

The basis consists of the monomials `l ^ i m ^ j` up to scalars, so that the rank over the centre is
the square of the order of `q²`: it is one for `q = ±1`, where the quantum torus is commutative, and
four for `q = i`.  The powers `l ^ N` and `m ^ N` of the generators are central.
-/

namespace Published2.QuantumTorus.CenterBasisSanity

open Skein

variable {R : Type*} [CommRing R] {q : Rˣ}

/-- The generators of the quantum torus do not commute: they commute up to the factor `q²`. -/
theorem l_mul_m : Skein.QuantumTorus.e q detForm (1, 0) * Skein.QuantumTorus.e q detForm (0, 1) =
    ((q ^ 2 : Rˣ) : R) •
      (Skein.QuantumTorus.e q detForm (0, 1) * Skein.QuantumTorus.e q detForm (1, 0)) :=
  Skein.QuantumTorus.e_mul_e_comm _ _

/-- A power of a generator `e a` is the generator `e (n a)`. -/
private theorem e_pow (a : ℤ × ℤ) (n : ℕ) :
    Skein.QuantumTorus.e q detForm a ^ n = Skein.QuantumTorus.e q detForm (n • a) := by
  have h : detForm a a = 0 := sub_eq_zero.2 (mul_comm _ _)
  induction n with
  | zero => rw [pow_zero, zero_smul, Skein.QuantumTorus.e_zero]
  | succ n ih =>
    rw [pow_succ, ih, Skein.QuantumTorus.e_mul_e, map_nsmul, AddMonoidHom.nsmul_apply, h, smul_zero,
      zpow_zero, Units.val_one, one_smul, succ_nsmul]

variable [IsDomain R] {N : ℕ} [NeZero N]

/-- The basis vectors are the ordered monomials in the two generators, up to powers of `q`. -/
theorem pow_mul_pow (hq : orderOf (q ^ 2) = N) (i j : Fin N) :
    Skein.QuantumTorus.e q detForm (1, 0) ^ (i : ℕ) * Skein.QuantumTorus.e q detForm (0, 1) ^ (j : ℕ) =
      (q : R) ^ ((i : ℕ) * j) • centerBasis hq (i, j) := by
  rw [e_pow, e_pow, Skein.QuantumTorus.e_mul_e, centerBasis, Module.Basis.mk_apply]
  have h : detForm ((i : ℕ) • ((1, 0) : ℤ × ℤ)) ((j : ℕ) • ((0, 1) : ℤ × ℤ)) = ((i * j : ℕ) : ℤ) := by
    simp [detForm]
  rw [h, zpow_natCast, Units.val_pow_eq_pow_val]
  simp

/-- The rank of the quantum torus over its centre is the square of the order of `q²`. -/
theorem finrank_center (hq : orderOf (q ^ 2) = N) :
    Module.finrank (Subring.center (Skein.QuantumTorus R q detForm))
      (Skein.QuantumTorus R q detForm) = N ^ 2 := by
  have : Nontrivial (Skein.QuantumTorus R q detForm) := ⟨⟨_, 0, Skein.QuantumTorus.e_ne_zero 0⟩⟩
  rw [Module.finrank_eq_card_basis (centerBasis hq)]
  simp [sq]

/-- Example: for `q = i` the product of the second and the third vector of the basis is `i` times
the fourth. -/
theorem centerBasis_mul_I (h : orderOf (Units.mk0 Complex.I Complex.I_ne_zero ^ 2) = 2) :
    centerBasis h (1, 0) * centerBasis h (0, 1) = Complex.I • centerBasis h (1, 1) := by
  have h1 := pow_mul_pow h 1 0
  have h2 := pow_mul_pow h 0 1
  have h3 := pow_mul_pow h 1 1
  simp only [Fin.val_one, Fin.val_zero, pow_zero, pow_one, mul_one, one_mul, mul_zero,
    one_smul] at h1 h2 h3
  rw [← h1, ← h2, h3, Units.val_mk0]

/-- Example: for `q = i` the quantum torus has the rank four over its centre. -/
theorem finrank_center_I :
    Module.finrank
      (Subring.center (Skein.QuantumTorus ℂ (Units.mk0 Complex.I Complex.I_ne_zero) detForm))
      (Skein.QuantumTorus ℂ (Units.mk0 Complex.I Complex.I_ne_zero) detForm) = 4 := by
  have h : orderOf (Units.mk0 Complex.I Complex.I_ne_zero ^ 2) = 2 := by
    rw [← orderOf_units, Units.val_pow_eq_pow_val, Units.val_mk0, Complex.I_sq, orderOf_neg_one,
      if_neg (by simp [ringChar.eq_zero])]
  exact (finrank_center h).trans (by norm_num)

end Published2.QuantumTorus.CenterBasisSanity
