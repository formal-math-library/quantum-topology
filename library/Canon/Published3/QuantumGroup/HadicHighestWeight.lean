/-
Weight spaces and highest weight modules of the h-adic quantum group.
-/
import Canon.QuantumGroup.Uh

/-!
# Highest weight modules of `U_h(𝔤)`

Let `ρ` be a representation of the `h`-adic quantum group `U_h(𝔤)` of a Cartan datum on a module
`V` over the power series ring `k⟦X⟧`, `X = h`, for instance a topologically free one.  A weight `μ`
is given by its values `μ i = ⟨μ, α_i^∨⟩` on the simple coroots, its coordinates in the fundamental
weights.

## Main definitions

* `Published3.QuantumGroup.hadicWeightSpace ρ μ`: the weight subspace `V[μ]`.
* `Published3.QuantumGroup.IsHadicHighestWeightVector ρ μ e`: `e` is a highest weight vector of `V`.
* `Published3.QuantumGroup.IsHadicHighestWeightModule ρ μ`: `V` is a highest weight module, of
  highest weight `μ`.
-/

namespace Published3.QuantumGroup

open PowerSeries _root_.QuantumGroup

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {C : CartanDatum I} {t : k⟦X⟧}
  {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V] (ρ : UhB k C t →ₐ[k⟦X⟧] Module.End k⟦X⟧ V)

/-- The **weight subspace** `V[μ]` of a representation `ρ` of the `h`-adic quantum group `U_h(𝔤)` on
a `k⟦X⟧`-module `V`: the vectors `v` with `H_i v = ⟨μ, α_i^∨⟩ v` for every simple root `α_i`.

See more: habiro-le-unified-simple-lie p.90
Convention: the weight `μ` is given by the integers `μ i = ⟨μ, α_i^∨⟩`, and `H i` is the coroot, so that the source's `H_α = d_i • H i` acts on `V[μ]` as `(α, μ) = d_i μ_i`; `V` is any module over `k⟦X⟧`, where the source takes a topologically free one. -/
def hadicWeightSpace (μ : I → ℤ) : Submodule k⟦X⟧ V where
  carrier := {v | ∀ i, ρ (UhB.H k C t i) v = (μ i : k⟦X⟧) • v}
  add_mem' ha hb i := by rw [map_add, ha i, hb i, smul_add]
  zero_mem' i := by rw [map_zero, smul_zero]
  smul_mem' c v hv i := by rw [map_smul, hv i, smul_comm]

/-- The vector `e` is a **highest weight vector** of the `U_h(𝔤)`-module `V`, of weight `μ`: it is a
non-zero vector of the weight subspace `V[μ]`, it is killed by every `E_i`, and it generates `V` as
a module over `U_h(𝔤)`.

See more: habiro-le-unified-simple-lie p.90
Convention: `V` is any module over `k⟦X⟧` with an action `ρ` of `U_h(𝔤)`, where the source takes a topologically free one. -/
structure IsHadicHighestWeightVector (μ : I → ℤ) (e : V) : Prop where
  ne_zero : e ≠ 0
  mem_weightSpace : e ∈ hadicWeightSpace ρ μ
  map_E (i : I) : ρ (UhB.E k C t i) e = 0
  exists_map_eq (v : V) : ∃ x : UhB k C t, ρ x e = v

/-- The `U_h(𝔤)`-module `V` is a **highest weight module**, of highest weight `μ`: it has a highest
weight vector of weight `μ`.

See more: habiro-le-unified-simple-lie p.90
Convention: `V` is any module over `k⟦X⟧` with an action `ρ` of `U_h(𝔤)`, where the source takes a topologically free one. -/
def IsHadicHighestWeightModule (μ : I → ℤ) : Prop :=
  ∃ e : V, IsHadicHighestWeightVector ρ μ e

end Published3.QuantumGroup
