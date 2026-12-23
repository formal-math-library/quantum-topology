/-
The twisted homology of degree zero of the circle for a representation of rank one.
-/
import Canon.Lemmas.RingTheory.ModuleOrder
import Canon.Lemmas.RingTheory.ModuleOrderTransport
import Canon.Lemmas.TwistedAlexander.Circle
import Canon.Lemmas.TwistedAlexander.Group

/-!
# The circle in degree zero

* `TwistedAlexanderB.isModuleOrder_circle_zero`: the order of the homology of degree zero of the
  circle for a representation of rank one.
-/

open scoped LaurentPolynomial TensorProduct

open LaurentPolynomial

namespace TwistedAlexanderB

/-- Let `g` be the class of the positive loop of the circle and let it act on `R` as multiplication
by `a`.  Then `a t^{φ(g)} - 1` is an order of the homology of degree zero for `φ`: the module `H₀`
is the module of coinvariants, in which `a t^{φ(g)}` is identified with the identity. -/
theorem isModuleOrder_circle_zero {R : Type} [CommRing R] (z : Circle)
    (φ : FundamentalGroup Circle z →* Multiplicative ℤ)
    (ρ : Representation R (FundamentalGroup Circle z) R) (g : FundamentalGroup Circle z)
    (hg : Circle.fundamentalGroupEquiv z g = Multiplicative.ofAdd 1) (a : R)
    (hρ : ∀ v : R, ρ g v = a * v) :
    IsModuleOrder φ ρ 0 (C a * T (φ g).toAdd - 1) := by
  obtain rfl := Circle.eq_positiveGenerator hg
  refine Module.IsOrderB.map_linearEquiv
    (AlgebraicTopology.quotientSpanEquivCircleTwistedHomologyZero z
      (Rep.of (coefficientRep φ ρ))
      (TensorProduct.AlgebraTensorModule.rid R R[T;T⁻¹] R[T;T⁻¹])
      (C a * T (φ (Circle.positiveGenerator z)).toAdd) fun x => ?_)
    (Module.isOrder_quotient_span_singleton _)
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, mul_add]
  | tmul p v =>
    change TensorProduct.AlgebraTensorModule.rid R R[T;T⁻¹] R[T;T⁻¹]
      (coefficientRep φ ρ (Circle.positiveGenerator z) (p ⊗ₜ[R] v)) = _
    rw [coefficientRep_apply_tmul, hρ, TensorProduct.AlgebraTensorModule.rid_tmul,
      TensorProduct.AlgebraTensorModule.rid_tmul, mul_smul, smul_eq_C_mul (r := a)]
    simp only [mul_smul_comm]
    ring_nf

end TwistedAlexanderB
