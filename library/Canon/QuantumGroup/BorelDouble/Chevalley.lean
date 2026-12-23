/-
The Chevalley generators of the Drinfeld double of a quantum Borel subalgebra of type `A`.
-/
import Canon.QuantumGroup.BorelDouble

/-!
# The Chevalley generators of `D_q(𝔟)`

The generators `E i`, `F i` of Schrader and Shapiro, written with hats where they are embedded in
a quantum torus, have the commutator `(q - q⁻¹) (K i - K' i)`.  Divided by `q - q⁻¹` they are the
Chevalley generators, with the commutator `(K i - K' i) / (q - q⁻¹)`.

## Main definitions

* `QuantumGroup.BorelDouble.chevalleyE`, `QuantumGroup.BorelDouble.chevalleyF`: these generators.
-/

namespace QuantumGroup.BorelDouble

variable (k : Type*) [Field k] (q : kˣ) (n : ℕ)

/-- The Chevalley generator `E i` of `D_q(𝔟)`: the generator `BorelDouble.E` of Schrader and
Shapiro divided by `q - q⁻¹`, so that with `chevalleyF` its commutator is
`δ i j (K i - K' i) / (q - q⁻¹)`.

See more: standard textbooks
Convention: the usual normalisation `[E i, F j] = δ i j (K i - K' i) / (q - q⁻¹)` of the Chevalley generators; for `q = ±1`, where it has no sense, the value is `0` by default. -/
noncomputable def chevalleyE (i : Fin n) : BorelDouble k q n :=
  ((q : k) - (q⁻¹ : kˣ))⁻¹ • E k q n i

/-- The Chevalley generator `F i` of `D_q(𝔟)`: the generator `BorelDouble.F` of Schrader and
Shapiro divided by `q - q⁻¹`.

See more: standard textbooks
Convention: the usual normalisation `[E i, F j] = δ i j (K i - K' i) / (q - q⁻¹)` of the Chevalley generators; for `q = ±1`, where it has no sense, the value is `0` by default. -/
noncomputable def chevalleyF (i : Fin n) : BorelDouble k q n :=
  ((q : k) - (q⁻¹ : kˣ))⁻¹ • F k q n i

end QuantumGroup.BorelDouble
