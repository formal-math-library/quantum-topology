/-
The bar involution of the field `ℚ(q)`.
-/
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Canon.Lemmas.QuantumGroup.RatFuncInv

/-!
# The bar involution of `ℚ(q)`

`QuantumGroup.ratFuncBar` is the ring endomorphism of `ℚ(q) = RatFunc ℚ` that fixes `ℚ` and
sends `q = RatFunc.X` to `q⁻¹`.  It is an involution.  The bar involutions of quantum groups, of
Lusztig's algebra `f` and of their modules are semilinear with respect to it.
-/

namespace QuantumGroup

/-- The bar involution of the field `ℚ(q)`: the ring endomorphism that fixes `ℚ` and sends `q`
to `q⁻¹`, so that `f(q) ↦ f(q⁻¹)`.

See more: khovanov-lauda-iii p.8
See more: lauda-categorification-quantum-sl2 p.9 -/
noncomputable def ratFuncBar : RatFunc ℚ →+* RatFunc ℚ :=
  RatFunc.liftRingHom (Polynomial.eval₂RingHom (RatFunc.C : ℚ →+* RatFunc ℚ)
      ((RatFunc.X : RatFunc ℚ)⁻¹))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ eval₂_X_inv_injective)

end QuantumGroup
