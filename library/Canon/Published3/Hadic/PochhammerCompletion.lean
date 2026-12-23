/-
The completion of a lattice with respect to the products `(1 - q)(1 - q²)⋯(1 - qⁿ)`.
-/
import Canon.Algebra.BigOperators.QPochhammer
import Canon.Lemmas.Hadic.Sum

/-!
# The completion of a lattice by the filtration `(q; q)_n`

Habiro and Lê show that the universal invariants of algebraically split bottom tangles lie in
integral forms of the completed tensor powers of `U_h(𝔤)`. These are lattices over `ℤ[q, q⁻¹]`,
completed by the submodules `(q; q)_n K`, where `(q; q)_n = (1 - q)(1 - q²)⋯(1 - qⁿ)`.

## Main definition

* `Published3.pochhammerCompletion k q K`: the completion of the lattice `K`.
-/

open PowerSeries

namespace Published3

/-- The completion `K̃` of a lattice `K` in a completed tensor power of the quantized enveloping
algebra `U_h(𝔤)`, for the filtration of `K` by the subgroups `(q; q)_n K`. It consists of the sums
`∑_{n ≥ 0} (q; q)_n x_n` with all `x_n` in `K`, which are taken in the `h`-adic topology.

See more: habiro-le-unified-simple-lie p.75
Convention: `K` is an additive subgroup of any module over the power series in `h` with coefficients in a ring `k`, and `q` any such series; in the source `q = e^h`, and the series all converge. -/
def pochhammerCompletion (k : Type*) [CommRing k] {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V]
    (q : k⟦X⟧) (K : AddSubgroup V) : AddSubgroup V where
  carrier := {x | ∃ a : ℕ → V, (∀ n, a n ∈ K) ∧
    Hadic.HasSum k (fun n => qPochhammerSelf q n • a n) x}
  add_mem' := fun ⟨a, ha, hx⟩ ⟨b, hb, hy⟩ => ⟨a + b, fun n => add_mem (ha n) (hb n), by
    simp only [Pi.add_apply, smul_add]
    exact hx.add k hy⟩
  zero_mem' := ⟨0, fun _ => zero_mem K, by
    simp only [Pi.zero_apply, smul_zero]
    exact Hadic.hasSum_zero k⟩
  neg_mem' := fun ⟨a, ha, hx⟩ => ⟨-a, fun n => neg_mem (ha n), by
    simp only [Pi.neg_apply, smul_neg]
    exact hx.neg k⟩

end Published3
