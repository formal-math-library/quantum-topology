/-
Reductions modulo h onto enveloping algebras.
-/
import Canon.Hadic.Core
import Canon.Published3.QuantumGroup.Truncation
import Canon.Published3.QuantumGroup.UhClassicalLimit

/-!
# Reductions modulo `h` of truncations and of tensor powers

The reduction modulo `h` from the quantized enveloping algebra `U_h(𝔤)` to the enveloping algebra
`U(𝔤)` is also defined on the truncations of `U_h(𝔤)` and on its completed tensor powers.

## Main definitions

* `Published3.DrinfeldJimbo.truncationToEnveloping`: the reduction modulo `h` of a truncation.
* `Published3.DrinfeldJimbo.tensorToEnveloping`: the reduction modulo `h` of a completed tensor
  power, with values in the tensor power of `U(𝔤)`.
-/

noncomputable section

namespace Published3.DrinfeldJimbo

open PowerSeries QuantumGroup
open scoped TensorProduct

variable (k : Type*) [Field k] [Algebra ℚ k] {I : Type*} [DecidableEq I] (C : CartanDatum I)
  (t : k⟦X⟧)

/-- The reduction modulo `h` is linear over the power series, which act on the enveloping algebra
through their constant coefficient. -/
theorem toEnveloping_series_smul (r : k⟦X⟧) (x : UhB k C t) :
    toEnveloping k C t (r • x) = constantCoeff r • toEnveloping k C t x := by
  have h (y : UhB k C t) : toEnveloping k C t y = modHEquiv k C t (UhB.toModH k C t y) := rfl
  rw [h, h, UhB.toModH_smul, map_smul]

/-- The **reduction modulo `h` of a truncation**: the ring homomorphism
`U_h(𝔤) / h^{N+1} U_h(𝔤) → U(𝔤)` that the reduction modulo `h` of the quantized enveloping algebra
induces on the quotient.

Original citation: Chari, Pressley, A Guide to Quantum Groups.
See more: standard notion (Etingof and Semenyakin, A brief introduction to quantum groups, arXiv:2106.05252,
Definition 4.5; Engeldinger, On the Drinfel'd-Kohno Equivalence of Groups and Quantum Groups,
arXiv:q-alg/9509001, Definition 4.5)
Convention: `𝔤` is given by Serre's presentation over a field of characteristic zero; the parameter of `U_h(𝔤)` is `q = e^{t h}` for a power series `t`. -/
def truncationToEnveloping (N : ℕ) :
    Truncation k C t (N + 1) →+* UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan) :=
  Ideal.Quotient.lift (Hadic.powIdeal k (UhB k C t) (N + 1)) (toEnveloping k C t).toRingHom
    fun a ha => by
      obtain ⟨y, rfl⟩ := (Hadic.mem_powIdeal k _).1 ha
      exact (toEnveloping_series_smul k C t _ y).trans (by simp)

/-- The homomorphism of `k`-algebras from the tensor power of `U_h(𝔤)` over the power series to that
of `U(𝔤)` over `k` that reduces every factor modulo `h`. -/
def tensorPowerToEnveloping (n : ℕ) : (⨂[k⟦X⟧] _ : Fin n, UhB k C t) →ₐ[k]
    ⨂[k] _ : Fin n, UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan) :=
  letI : Algebra k⟦X⟧
      (⨂[k] _ : Fin n, UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan)) :=
    Algebra.compHom _ constantCoeff
  haveI : IsScalarTower k k⟦X⟧
      (⨂[k] _ : Fin n, UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan)) :=
    .of_algebraMap_smul fun c x => by
      change constantCoeff (PowerSeries.C c) • x = c • x
      rw [constantCoeff_C]
  (PiTensorProduct.liftAlgHom (R := k⟦X⟧)
    { toFun := fun x => PiTensorProduct.tprod k fun i => toEnveloping k C t (x i)
      map_update_add' := fun x i a b => by
        simp only [Function.apply_update fun _ => toEnveloping k C t, map_add,
          MultilinearMap.map_update_add]
      map_update_smul' := fun x i r a => by
        simp only [Function.apply_update fun _ => toEnveloping k C t, toEnveloping_series_smul,
          MultilinearMap.map_update_smul]
        rfl }
    (congrArg (PiTensorProduct.tprod k) (funext fun _ => map_one (toEnveloping k C t)))
    fun x y => (congrArg (PiTensorProduct.tprod k) (funext fun i =>
      map_mul (toEnveloping k C t) (x i) (y i))).trans
        (PiTensorProduct.tprod_mul_tprod _ _).symm).restrictScalars k

theorem tensorPowerToEnveloping_smul (n : ℕ) (r : k⟦X⟧) (x : ⨂[k⟦X⟧] _ : Fin n, UhB k C t) :
    tensorPowerToEnveloping k C t n (r • x) =
      constantCoeff r • tensorPowerToEnveloping k C t n x := by
  let : Algebra k⟦X⟧
      (⨂[k] _ : Fin n, UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan)) :=
    Algebra.compHom _ constantCoeff
  rw [tensorPowerToEnveloping, AlgHom.coe_restrictScalars']
  exact map_smul _ r x

/-- The **reduction modulo `h` of a completed tensor power** of the quantized enveloping algebra
`U_h(𝔤)`: the homomorphism of `k`-algebras to the tensor power of the enveloping algebra `U(𝔤)` that
sends a tensor `x₁ ⊗ ⋯ ⊗ xₙ` to the tensor of the reductions of its factors, and the multiples of
`h` to zero.

See more: standard notion (V. G. Drinfeld, Quantum groups)
Convention: `𝔤` is given by Serre's presentation over a field of characteristic zero; the parameter of `U_h(𝔤)` is `q = e^{t h}` for a power series `t`. -/
def tensorToEnveloping (n : ℕ) : Hadic.completedPower k (UhB k C t) n →ₐ[k]
    ⨂[k] _ : Fin n, UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan) :=
  (Ideal.Quotient.liftₐ (Hadic.powIdeal k _ 1) (tensorPowerToEnveloping k C t n) fun a ha => by
      obtain ⟨y, rfl⟩ := (Hadic.mem_powIdeal k _).1 ha
      rw [tensorPowerToEnveloping_smul, pow_one, constantCoeff_X, zero_smul]).comp
    ((Pi.evalAlgHom k _ 1).comp ((Hadic.completedPower k (UhB k C t) n).val.restrictScalars k))

end Published3.DrinfeldJimbo

end
