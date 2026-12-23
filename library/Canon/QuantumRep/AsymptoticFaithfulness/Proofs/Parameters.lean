/-
The parameters of the local form of asymptotic faithfulness.
-/
import Canon.Other.Proofs.QuantumInvariant.QuantumRep.Parameter
import Canon.Skein.FormalParameter
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The parameters of the local form

The formal parameter `-exp(iħ/4)` is the same power series in both parts of the library, and the parameter
`-exp(iπ/2k)` of the local form is a primitive root of unity of order `4 k`.

## Main results

* `QuantumRep.AsymptoticFaithfulness.formalParameter_eq_other`
* `QuantumRep.AsymptoticFaithfulness.isPrimitiveRoot_neg_toUnits_exp`
-/

noncomputable section

namespace QuantumRep.AsymptoticFaithfulness

/-- The two parts of the library have the same formal parameter. -/
theorem formalParameter_eq_other : Skein.formalParameter = Canon.QuantumRep.formalParameter :=
  Units.ext rfl

/-- The parameter of level `k` of the local form, as a complex number. -/
theorem coe_neg_toUnits_exp (k : ℕ) :
    ((-(Circle.toUnits (Circle.exp (Real.pi / (2 * k)))) : ℂˣ) : ℂ) =
      -Complex.exp (Real.pi * Complex.I / (2 * k)) := by
  rw [Units.val_neg]
  refine congrArg Neg.neg ?_
  show ((Circle.exp (Real.pi / (2 * k)) : Circle) : ℂ) = _
  rw [Circle.coe_exp]
  push_cast
  ring_nf

/-- The parameter `-exp(iπ/2k)` is a primitive root of unity of order `4 k`. -/
theorem isPrimitiveRoot_neg_toUnits_exp {k : ℕ} (hk : 0 < k) :
    IsPrimitiveRoot (-(Circle.toUnits (Circle.exp (Real.pi / (2 * k))))) (4 * k) := by
  refine IsPrimitiveRoot.coe_units_iff.1 ?_
  rw [coe_neg_toUnits_exp]
  have hco : (2 * k + 1).Coprime (4 * k) := by
    rw [show 4 * k = 2 * (2 * k) by ring]
    exact .mul_right (by simp [Nat.coprime_two_right, parity_simps]) (by simp)
  have h := Complex.isPrimitiveRoot_exp_of_coprime _ (4 * k) (by omega) hco
  convert h using 1
  rw [← mul_neg_one, ← Complex.exp_pi_mul_I, ← Complex.exp_add]
  congr 1
  have : ((k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  push_cast
  field_simp
  ring

end QuantumRep.AsymptoticFaithfulness

end
