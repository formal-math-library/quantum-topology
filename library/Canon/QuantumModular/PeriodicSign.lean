import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.ModEq

/-!
# The periodic signs of unary theta series

The theta series whose Eichler integrals give the quantum invariants of Brieskorn spheres and of
torus knots have as coefficients two periodic functions with values `-1`, `0`, `1`.

## Main definitions

* `QuantumModular.brieskornSign p ℓ`: the odd sign of period `2 p₀ p₁ p₂` of a triple `ℓ`.
* `QuantumModular.minimalModelSign s t a b`: the even sign of period `2 s t` of the label `(a, b)`
  of the minimal model `M(s, t)`.
-/

namespace QuantumModular

/-- The sign `χ_{2P}^{(ℓ₀, ℓ₁, ℓ₂)}`, `P = p₀ p₁ p₂`: at the class modulo `2P` of
`P (1 + e₀ ℓ₀/p₀ + e₁ ℓ₁/p₁ + e₂ ℓ₂/p₂)`, for three units `eᵢ = ±1`, it is `-e₀ e₁ e₂`; it is `0`
on the other classes.

See more: hikami-quantum-invariant-brieskorn p.6
Convention: the classes that coincide add their signs, which happens to none for pairwise coprime `pᵢ` and `0 < ℓᵢ < pᵢ`; outside that range the value has no meaning. -/
def brieskornSign (p ℓ : Fin 3 → ℕ) (n : ℤ) : ℤ :=
  ∑ e : Fin 3 → ℤˣ,
    if n ≡ ((p 0 * p 1 * p 2 : ℕ) : ℤ) + e 0 * (ℓ 0 * (p 1 * p 2) : ℕ) +
        e 1 * (ℓ 1 * (p 0 * p 2) : ℕ) + e 2 * (ℓ 2 * (p 0 * p 1) : ℕ)
        [ZMOD 2 * (p 0 * p 1 * p 2 : ℕ)]
      then -((e 0 * e 1 * e 2 : ℤˣ) : ℤ) else 0

/-- The sign `χ_{2st}^{(a, b)}` of the minimal model `M(s, t)` at the label `(a, b)`: at the two
classes `± (a t - b s)` modulo `2st` it is `1`, at `± (a t + b s)` it is `-1`, and it is `0` on
the other classes.

See more: hikami-kirillov-torus-knot-minimal p.3
Convention: the classes that coincide add their signs, which happens to none for coprime `s`, `t` with `0 < a < s` and `0 < b < t`; outside that range the value has no meaning. -/
def minimalModelSign (s t a b : ℕ) (n : ℤ) : ℤ :=
  ∑ e : ℤˣ × ℤˣ,
    if n ≡ e.1 * (a * t : ℕ) + e.2 * (b * s : ℕ) [ZMOD 2 * s * t]
      then -((e.1 * e.2 : ℤˣ) : ℤ) else 0

end QuantumModular
