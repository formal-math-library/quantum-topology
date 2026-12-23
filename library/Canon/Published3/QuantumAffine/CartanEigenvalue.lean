import Canon.QuantumGroup.QuantumAffine
import Mathlib.Algebra.BigOperators.Finprod

/-!
# The eigenvalues of the generators `h_{i,r}` of a quantum affine algebra

A monomial in the variables `Y_{i,a}^{±1}` prescribes eigenvalues of the elements `φ^±_{i,n}`, and
with them eigenvalues of the generators `h_{i,r}`.

## Main definition

* `Published3.QuantumAffine.hEigenvalue C q m i r`: the eigenvalue of `h_{i,r}` for the monomial
  `m`.
-/

noncomputable section

namespace Published3.QuantumAffine

open QuantumGroup QuantumGroup.QuantumAffine

variable {I : Type*} (C : CartanDatum I) (q : ℂˣ)

/-- The eigenvalue of the generator `h_{i,r}`, `r ≠ 0`, on a vector whose ℓ-weight is the monomial
`∏ Y_{j,a}^{m (j, a)}`: the number `[r]_{q_i} / r * ∑_a m (i, a) a ^ r`. For the highest weight
vector of a module on which `φ^±_i(z)` is `q_i ^ deg P_i * P_i(z q_i⁻¹) / P_i(z q_i)`, with the
Drinfeld polynomial `P_i = ∏ (1 - a_k z)`, the monomial is the product of the variables `Y_{i,a_k}`,
and the eigenvalue is `[r]_{q_i} / r * ∑_k a_k ^ r`.

See more: frenkel-hernandez-baxter-s-relations p.4
See more: frenkel-reshetikhin-q-characters-representations p.12
See more: frenkel-mukhin-combinatorics-q-characters p.11
See more: chari-a-n-pressley-quantum-affine-algebras p.11
Convention: `h_{i,r}` is normalised as by Chari–Pressley and by Frenkel–Hernandez, `φ^±_i(z) = k_i^{±1} exp (±(q_i - q_i⁻¹) ∑ h_{i,±r} z^{±r})`, so that the factor is (q_i^r - q_i^{-r}) / (r (q_i - q_i⁻¹)), without the factor (q_i - q_i⁻¹) / (q - q⁻¹) of Frenkel–Reshetikhin; r may be negative, and the value at r = 0, where there is no generator, is 0. -/
def hEigenvalue (m : I × ℂˣ →₀ ℤ) (i : I) (r : ℤ) : ℂ :=
  qInt (qPow C q i) r / r * ∑ᶠ a : ℂˣ, (m (i, a) : ℂ) * ((a ^ r : ℂˣ) : ℂ)

end Published3.QuantumAffine

end
