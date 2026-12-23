/-
Tests for the twist exponents.
-/
import Canon.ColoredJones.RossoJones
import Canon.Lemmas.FurtherNotions.FusionRing.NormTwo
import Canon.Lemmas.QuantumInvariant.WeightForm
import Canon.Lemmas.RootSystem.HighestRootCharacter
import Canon.Lemmas.RootSystem.LevelWeights
import Canon.Published3.RootSystem.TwistExponent

/-!
# Tests for the twist exponents

* Twice the exponent is `(β, β) + 2 (β, ρ)`.
* The twist scalar of the irreducible module of highest weight `β` is `q` to this exponent.
* For `𝔰𝔩₂` the exponent of `m α` is `m ^ 2 + m`.
* For a simple Lie algebra with roots of one length the exponent of the highest root, the highest
  weight of the adjoint representation, is the dual Coxeter number.
-/

namespace Published3.TwistExponentSanity

open QuantumGroup CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- Twice the exponent. -/
theorem two_mul_twistExponent (β : I → ℤ) :
    2 * twistExponent C β = C.rootNorm β + 2 * C.form β C.rho := by
  have h : C.form β (C.toWeight β + 2 • C.rho) = C.rootNorm β + 2 * C.form β C.rho := by
    rw [form_add_right, ← natCast_zsmul, form_smul_right]
    rfl
  rw [twistExponent, h]
  exact Int.mul_ediv_cancel' (dvd_add (FurtherNotions.FusionRing.two_dvd_rootNorm C β)
    (dvd_mul_right 2 _))

/-- The twist scalar is a power of `q = s ^ (2 D)`. -/
theorem twistScalar_toWeight [DecidableEq I] {K : Type*} [CommRing K] (s : Kˣ) (β : I → ℤ) :
    C.twistScalar s (C.toWeight β) = (s ^ (2 * C.index)) ^ twistExponent C β := by
  have h := two_mul_twistExponent C β
  rw [twistScalar, scaledWeightForm_toWeight_left, ← zpow_mul, mul_comm 2, mul_assoc, h,
    form_add_right, ← natCast_zsmul, form_smul_right]
  rfl

/-- The exponents for `𝔰𝔩₂`. -/
theorem twistExponent_typeA_one (m : ℤ) : twistExponent (typeA 1) (fun _ => m) = m ^ 2 + m := by
  have h := two_mul_twistExponent (typeA 1) fun _ => m
  have h1 : (fun _ : Fin 1 => m) = m • Pi.single 0 1 := by
    ext i
    rw [Subsingleton.elim i 0, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  have h2 : ((typeA 1).d 0 : ℤ) = 1 := rfl
  rw [h1, rootNorm_smul, rootNorm_single, form_smul_left, form_single_left, h2, rho] at h
  rw [h1]
  linarith

/-- The exponent of the adjoint representation. -/
theorem twistExponent_highestRoot (hC : C.IsFiniteType) (hI : C.IsIndecomposable)
    (hd : C.IsSymmetric) : twistExponent C C.highestRoot = C.dualCoxeterNumber := by
  have hθ := (hC.isGreatest_highestRoot hI).1
  have h := two_mul_twistExponent C C.highestRoot
  have h1 := C.rootNorm_eq_two_of_isSymmetric hd hθ
  have h2 : 0 ≤ C.form C.highestRoot C.rho :=
    C.form_nonneg C.highestRoot_nonneg fun _ => zero_le_one
  rw [dualCoxeterNumber, corootPairing, h1, Int.mul_ediv_cancel_left _ two_ne_zero,
    Nat.cast_add, Int.toNat_of_nonneg h2]
  push_cast
  linarith

end Published3.TwistExponentSanity
