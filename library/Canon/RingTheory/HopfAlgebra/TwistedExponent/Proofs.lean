/-
The exponent of Etingof and Gelaki in the involutory case: proofs.
-/
import Canon.RingTheory.HopfAlgebra.TwistedExponent.Statements

/-!
# The two exponents of an involutory Hopf algebra: proofs

When the antipode is an involution, all the twists `S⁻²ⁱ` are the identity, so the twisted
Sweedler powers are the Sweedler powers.
-/

open Coalgebra WithConv

namespace Hopf

/-- In the involutory case the twisted Sweedler powers are the Sweedler powers. -/
private theorem twistedSweedlerPower_eq_sweedlerPower
    {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    (hinv : (HopfAlgebra.antipode k : H →ₗ[k] H) ∘ₗ HopfAlgebra.antipode k = LinearMap.id)
    (hS : Function.Bijective (HopfAlgebra.antipode k : H → H)) (n : ℕ) :
    twistedSweedlerPower k H hS n = sweedlerPower k H n := by
  set T : Module.End k H := (LinearEquiv.ofBijective _ hS).symm.toLinearMap with hT
  have hTS : T = HopfAlgebra.antipode k := LinearMap.ext fun x => hS.1 <| by
    rw [hT, LinearEquiv.coe_coe]
    exact ((LinearEquiv.ofBijective _ hS).apply_symm_apply x).trans
      (LinearMap.congr_fun hinv x).symm
  have hT2 : T ^ 2 = 1 := by rw [hTS, pow_two]; exact hinv
  induction n with
  | zero => simp [twistedSweedlerPower, sweedlerPower]
  | succ n ih =>
    rw [twistedSweedlerPower, ← hT, pow_mul, hT2, one_pow, ih, sweedlerPower, sweedlerPower,
      pow_succ]
    rfl

/-- For an involutory Hopf algebra the exponent of Etingof and Gelaki is the untwisted exponent,
which is the exponent of the regular representation.

Route: the inverse of the antipode is the antipode, so every twist is the identity; an element
acts on the regular representation as a scalar exactly when it is that multiple of `1`.
Semisimplicity and characteristic zero are not used. -/
theorem twistedExponent_eq_exponent_of_antipode_sq_proved
    {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    (hinv : (HopfAlgebra.antipode k : H →ₗ[k] H) ∘ₗ HopfAlgebra.antipode k = LinearMap.id)
    (hS : Function.Bijective (HopfAlgebra.antipode k : H → H)) :
    twistedExponent k H hS = exponent k H ∧
      (IsAlgClosed k → CharZero k → IsSemisimpleRing H →
        twistedExponent k H hS = moduleExponent (Algebra.lmul k H)) := by
  have h : twistedExponent k H hS = exponent k H := by
    simp only [twistedExponent, exponent, twistedSweedlerPower_eq_sweedlerPower hinv hS]
  refine ⟨h, fun _ _ _ => h.trans ?_⟩
  simp only [exponent, moduleExponent]
  congr 1
  ext n
  refine and_congr_right fun _ => ⟨fun hn a v => by simp [hn a], fun hn a => ?_⟩
  simpa using hn a 1

end Hopf
