/-
The bilinear map of the braiding of `Rep_q(G)` at a root of unity.
-/
import Canon.QuantumGroup.LusztigRepBraiding

/-!
# The form `q^B` at a root of unity

The braiding of `Rep_q(G)` depends on the bilinear map `q^B` of the weights, with values in the
powers of a root `q^(1/d)` of `q`.  Let `ℓ` be the order of `q` and let the `ℓ`-th power of
`q^(1/d)` be `1`.  Then `q^B` does not see the multiples of `ℓ`, which are the degrees of the
modules pulled back along the quantum Frobenius homomorphism.

* `QuantumGroup.RibbonDatum.bicharacter_nsmul_left`: `q^B (ℓ y, z) = 1`.
-/

namespace QuantumGroup.RibbonDatum

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}

/-- `q^B (ℓ y, z) = 1` when the root `q^(1/d)` has order dividing `ℓ`. -/
theorem bicharacter_nsmul_left (hD : D.qRoot ^ orderOf q = 1) (y z : Λ) :
    D.bicharacter (orderOf q • y) z = 1 := by
  rw [bicharacter, map_nsmul, AddMonoidHom.nsmul_apply, nsmul_eq_mul, zpow_mul, zpow_natCast, hD,
    one_zpow]

end QuantumGroup.RibbonDatum
