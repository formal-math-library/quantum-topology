/-
The weight basis of the representations `V_n` of the h-adic quantum group of `sl₂`.
-/
import Canon.QuantumGroup.DividedPower
import Canon.QuantumGroup.UhUniversalRMatrix
import Canon.Lemmas.QuantumGroup.CartanExamples

/-!
# The weight basis of `V_n`

Habiro's algebra `U_h = U_h(sl₂)`, with `v = e^{h/2}`, `q = v²` and `K = v^H`, is the `h`-adic
quantum group `QuantumGroup.UhB k (CartanDatum.typeA 1) (halfParameter k)` of the Cartan datum
of type `A₁` at the parameter `1/2`: there `QuantumGroup.UhB.q k (halfParameter k)` is `v`, and
`E`, `F`, `H`, `K` are the generators and the element `K` at the one index `0`.

A finite-dimensional representation of `U_h` is a module that is free of finite rank over
`k⟦X⟧`, and `V_n` is the irreducible one of rank `n + 1`.  A highest weight vector `v₀` of `V_n`
(`E v₀ = 0`, `H v₀ = n v₀`, and `v₀` generates `V_n`) gives the family `v_i = F̃^(i) v₀`,
`0 ≤ i ≤ n`, where `F̃^(i) = v^(-i(i-1)/2) F^(i) K^i` and `F^(i) = F^i / [i]_v!` is the quantum
divided power: the weight basis of `V_n`.

## Main definitions

* `QuantumGroup.UhB.tildeF k m`: the element `F̃^(m)` of `U_h(sl₂)`.
* `QuantumGroup.UhB.IsHighestWeightVector k ρ n v₀`: the module of the representation `ρ` is
  free of rank `n + 1` and `v₀` is a highest weight vector of weight `n` generating it.
* `QuantumGroup.UhB.weightBasis k ρ n v₀ hv`: the family `v_i` of such a vector, indexed by all
  integers `i` and zero outside `0 ≤ i ≤ n`.
-/

namespace QuantumGroup

namespace UhB

open PowerSeries

variable (k : Type*) [CommRing k] [Algebra ℚ k]

/-- The element `F̃^(m) = v^(-m(m-1)/2) F^(m) K^m` of `U_h(sl₂)` at `v = e^{h/2}`, where
`F^(m) = F^m / [m]_v!` is the quantum divided power of `F` in the balanced quantum integers
`[i]_v = (v^i - v^(-i)) / (v - v⁻¹)`. -/
noncomputable def tildeF (m : ℕ) : UhB k (CartanDatum.typeA 1) (halfParameter k) :=
  (((q k (halfParameter k))⁻¹ ^ (m * (m - 1) / 2) : (k⟦X⟧)ˣ) : k⟦X⟧) •
    (dividedPowerB (q k (halfParameter k)) (F k (CartanDatum.typeA 1) (halfParameter k) 0) m *
      (K k (CartanDatum.typeA 1) (halfParameter k) 0 :
        UhB k (CartanDatum.typeA 1) (halfParameter k)) ^ m)

/-- The conditions on a representation `ρ` of `U_h(sl₂)` on a module `V` over `k⟦X⟧`, a natural
number `n` and a vector `v₀` of `V` under which the weight basis is formed: `V` is free of rank
`n + 1` over `k⟦X⟧`, and `v₀` is a highest weight vector of `V`, that is, `E v₀ = 0`,
`H v₀ = n v₀`, and `v₀` generates `V`: every vector of `V` is `x v₀` for some `x` of `U_h(sl₂)`. -/
def IsHighestWeightVector {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V]
    (ρ : UhB k (CartanDatum.typeA 1) (halfParameter k) →ₐ[k⟦X⟧] Module.End k⟦X⟧ V) (n : ℕ)
    (v₀ : V) : Prop :=
  Module.Free k⟦X⟧ V ∧ Module.finrank k⟦X⟧ V = n + 1 ∧
    ρ (E k (CartanDatum.typeA 1) (halfParameter k) 0) v₀ = 0 ∧
    ρ (H k (CartanDatum.typeA 1) (halfParameter k) 0) v₀ = (n : k⟦X⟧) • v₀ ∧
    ∀ w : V, ∃ x : UhB k (CartanDatum.typeA 1) (halfParameter k), ρ x v₀ = w

/-- The weight basis of the representation `V_n` of `U_h(sl₂)` attached to a highest weight
vector `v₀`, as the family `v_i`, `i ∈ ℤ`: `v_i = F̃^(i) v₀` for `0 ≤ i ≤ n`, where
`F̃^(i) = v^(-i(i-1)/2) F^(i) K^i` (so `v_0 = v₀`), and `v_i = 0` for every other integer `i`.

Here `V_n` is a representation `ρ` of `U_h(sl₂)` on a module `V` that is free of rank `n + 1`
over `k⟦X⟧`, and `v₀` is a highest weight vector of it: `E v₀ = 0`, `H v₀ = n v₀`, and `v₀`
generates `V` (the hypothesis `hv`).

See more: habiro-unified-wrt p.18
See more: habiro-unified-wrt p.19
See more: habiro-unified-wrt p.18
See more: habiro-unified-wrt p.19
Convention: the source's conditions on `V_n` and `v₀` are the hypothesis `hv`, without irreducibility: over a field `k` every `V` with such a vector is isomorphic to the module `V_n` of matrices, with `v_0, …, v_n` a basis; `k` is any commutative `ℚ`-algebra, for the source's `ℚ`; `U_h(sl₂)` is `UhB k (CartanDatum.typeA 1) (halfParameter k)`, in which `q k (halfParameter k)` is the source's `v = e^{h/2}` and `K … 0` its `K = v^H`; a representation is an algebra map `ρ` to the endomorphisms of a `k⟦X⟧`-module; the value does not depend on the proof `hv`. -/
noncomputable def weightBasis {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V]
    (ρ : UhB k (CartanDatum.typeA 1) (halfParameter k) →ₐ[k⟦X⟧] Module.End k⟦X⟧ V) (n : ℕ)
    (v₀ : V) (_hv : IsHighestWeightVector k ρ n v₀) (i : ℤ) : V :=
  if 0 ≤ i ∧ i ≤ n then ρ (tildeF k i.toNat) v₀ else 0

end UhB

end QuantumGroup
