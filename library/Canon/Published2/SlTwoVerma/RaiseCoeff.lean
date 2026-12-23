import Canon.QuantumGroup.QNumber
import Mathlib.Algebra.Field.Defs

/-!
# The operator `E` in a Verma module of quantum `𝔰𝔩₂`

## Main definition

* `Published2.SlTwoVerma.raiseCoeff q s j`: the scalar by which `E` maps `F^j v` to `F^(j-1) v`.
-/

namespace Published2.SlTwoVerma

open QuantumGroup

/-- The scalar `[j] (s q^(1-j) - s⁻¹ q^(j-1)) / (q - q⁻¹)`, with the quantum integer `[j]`: the
operator `E` maps the vector `F^j v` of the Verma module with the highest weight `s` to this
multiple of `F^(j-1) v`. For `s = q ^ λ` it is the product `[j] [λ + 1 - j]`.

See more: standard textbooks
Convention: `E F - F E = (K - K⁻¹) / (q - q⁻¹)` and `K F K⁻¹ = q⁻² F`; for `q² = 1`, outside the domain, division by zero gives `0`. -/
noncomputable def raiseCoeff {k : Type*} [Field k] (q s : kˣ) (j : ℕ) : k :=
  qInt q j * (s * (q ^ (1 - j : ℤ) : kˣ) - (s⁻¹ : kˣ) * (q ^ (j - 1 : ℤ) : kˣ)) / (q - (q⁻¹ : kˣ))

end Published2.SlTwoVerma
