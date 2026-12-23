/-
The exponent of the ribbon element of a quantized enveloping algebra at a highest weight.
-/
import Canon.QuantumInvariant.WeightForm

/-!
# The exponent of the ribbon element

The ribbon element of the quantized enveloping algebra `U_h(𝔤)` is central. On the simple module of
highest weight `μ` it acts by `q ^ (-(μ, μ + 2ρ) / 2)`, where `q = exp h`. This file defines the
exponent.

## Main definition

* `Published3.QuantumGroup.ribbonExponent C μ`: the number `-(μ, μ + 2ρ) / 2`.
-/

namespace Published3.QuantumGroup

open _root_.QuantumGroup

/-- The **exponent of the ribbon element** at the weight `μ`: the number `-(μ, μ + 2ρ) / 2`, minus
half the eigenvalue of the Casimir element. The ribbon element of `U_h(𝔤)` acts on the simple module
of highest weight `μ` by `q` to this power, `q = exp h`.

See more: habiro-le-unified-simple-lie p.95
Convention: the inverse of the factor `f_μ` of the page, for `C` of finite type; the value is `0` if the Cartan matrix is singular. A weight is given by its values on the simple coroots; the form has `(α_i, α_j) = d_i a_ij` for the symmetrizers `d_i` of `C`. -/
def ribbonExponent {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (μ : I → ℤ) : ℚ :=
  -C.scaledWeightForm μ (μ + 2 • C.rho) / (2 * C.index)

end Published3.QuantumGroup
