/-
Weight modules of the integral form of quantum `sl₂`.
-/
import Canon.QuantumGroup.RestrictedWeight

/-!
# Weight modules of the integral form of quantum `sl₂`

The integral form of the idempotented quantum group of `sl₂` is generated over `ℤ[q, q⁻¹]` by the
idempotents `1_n` of the integer weights and by the divided powers `E^(a) 1_n` and `F^(a) 1_n`.
Over a commutative ring `k` with a unit `q`, a module on which the idempotents are the projections
of a decomposition into weight spaces is given by the operators of the divided powers.

## Main definition

* `Published3.QuantumGroup.IntegralSl2Module q V`: the structures of such a module on a
  `k`-module `V`.
-/

namespace Published3.QuantumGroup

open _root_.QuantumGroup

/-- The structure of a **weight module of the integral form of quantum `sl₂`** on a module `V` over
a commutative ring `k`, at a unit `q` of `k`.  It consists of submodules `V_n = weight n`, the
weight spaces, one for each integer `n`, of which `V` is the direct sum, and of linear maps `E^(a)`
and `F^(a)` from `V` to `V`, the divided powers, one for each natural number `a`, such that

* `E^(a)` maps `V_n` to `V_(n + 2 a)` and `F^(a)` maps `V_n` to `V_(n - 2 a)`;
* `E^(0)` and `F^(0)` are the identity, `E^(a) E^(b) = [a + b choose a] E^(a + b)` and
  `F^(a) F^(b) = [a + b choose a] F^(a + b)`;
* on the vectors of weight `n`,
  `E^(a) F^(b) = ∑_j [a - b + n choose j] F^(b - j) E^(a - j)`, where `0 ≤ j ≤ min a b`.

The binomial coefficients are the balanced Gaussian ones at `q`.  The relation between
`F^(a) E^(b)` and the `E^(b - j) F^(a - j)` follows.

See more: rouquier-2-kac-moody p.34
See more: lauda-categorification-quantum-sl2 p.10
Convention: these are the unital modules of the first source, those with `V = ⊕ 1_n V`, in the case of `sl₂`, for which the second source has the relations of the algebra `AU̇`; both work over `ℤ[q, q⁻¹]`, and here the scalars are extended to a ring `k` with a unit `q`. -/
structure IntegralSl2Module {k : Type*} [CommRing k] (q : kˣ) (V : Type*) [AddCommGroup V]
    [Module k V] where
  /-- The weight space of an integer. -/
  weight : ℤ → Submodule k V
  /-- The weight spaces are independent. -/
  iSupIndep_weight : iSupIndep weight
  /-- The weight spaces span the module. -/
  iSup_weight : ⨆ n, weight n = ⊤
  /-- The divided powers `E^(a)`. -/
  E : ℕ → Module.End k V
  /-- The divided powers `F^(a)`. -/
  F : ℕ → Module.End k V
  /-- `E^(a)` raises the weight by `2 a`. -/
  E_mem : ∀ (a : ℕ) (n : ℤ), ∀ v ∈ weight n, E a v ∈ weight (n + 2 * a)
  /-- `F^(a)` lowers the weight by `2 a`. -/
  F_mem : ∀ (a : ℕ) (n : ℤ), ∀ v ∈ weight n, F a v ∈ weight (n - 2 * a)
  /-- `E^(0)` is the identity. -/
  E_zero : E 0 = 1
  /-- `F^(0)` is the identity. -/
  F_zero : F 0 = 1
  /-- The product of two divided powers of `E`. -/
  E_mul_E : ∀ a b, E a * E b = qBinomial q (a + b) a • E (a + b)
  /-- The product of two divided powers of `F`. -/
  F_mul_F : ∀ a b, F a * F b = qBinomial q (a + b) a • F (a + b)
  /-- The divided powers of `E` and of `F` on the vectors of weight `n`. -/
  E_F : ∀ (a b : ℕ) (n : ℤ), ∀ v ∈ weight n,
    E a (F b v) = ∑ j ∈ Finset.range (min a b + 1),
      qBinomialInt q (a - b + n) j • F (b - j) (E (a - j) v)

end Published3.QuantumGroup
