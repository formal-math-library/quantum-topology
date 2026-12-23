import Canon.Lemmas.Topology.FinsuppDirectLimit
import Mathlib.Algebra.Category.ModuleCat.Topology.Basic

/-!
# The space `R^∞`

`R^∞` is the real vector space of the sequences of real numbers with finitely many nonzero terms,
which is Mathlib's `ℕ →₀ ℝ`, with the direct limit topology of the chain
`ℝ⁰ ⊆ ℝ¹ ⊆ ℝ² ⊆ ⋯` of its coordinate subspaces.

## Main definitions

* `RealInfty`: the space `R^∞`, an object of the category `TopModuleCat ℝ` of the topological
  real vector spaces.
* `RealInfty.incl k`: the linear inclusion `ℝᵏ → R^∞`, the extension of a `k`-tuple by zeros.

That the direct limit topology is a vector space topology is proved in
`Canon.Lemmas.Topology.FinsuppDirectLimit`.
-/

/-- The extension of a `k`-tuple `(x₀, …, x_{k-1})` by zeros to the finitely supported sequence
`(x₀, …, x_{k-1}, 0, 0, …)`, as a linear map. -/
noncomputable def RealInfty.extendByZero (k : ℕ) : (Fin k → ℝ) →ₗ[ℝ] (ℕ →₀ ℝ) :=
  Finsupp.lmapDomain ℝ ℝ Fin.val ∘ₗ (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin k)).symm.toLinearMap

/-- The space `R^∞`: the real vector space of the sequences `(x₀, x₁, x₂, …)` of real numbers with
finitely many nonzero terms, with coordinatewise addition and scalar multiplication, which is
Mathlib's `ℕ →₀ ℝ`, together with the direct limit topology of the chain `ℝ⁰ ⊆ ℝ¹ ⊆ ℝ² ⊆ ⋯` of
its coordinate subspaces, each with its Euclidean topology. This is the finest topology for which
every extension by zeros `ℝᵏ → R^∞` is continuous: a set of sequences is open exactly when its
preimage in every `ℝᵏ` is open.

Convention: sequences are indexed from `0`, `ℝᵏ` is `Fin k → ℝ`, and the chain starts at `ℝ⁰ = 0`, which changes no open set; the object lies in `TopModuleCat ℝ`, the real vector spaces with a topology for which addition and scalar multiplication are continuous.

See more: standard textbooks -/
noncomputable def RealInfty : TopModuleCat.{0} ℝ where
  toModuleCat := ModuleCat.of ℝ (ℕ →₀ ℝ)
  topologicalSpace := ⨆ k, TopologicalSpace.coinduced (RealInfty.extendByZero k) inferInstance
  isTopologicalAddGroup := Finsupp.isTopologicalAddGroup_iSup_coinduced
  continuousSMul := Finsupp.continuousSMul_iSup_coinduced

namespace RealInfty

/-- A point of `R^∞` is a sequence of real numbers: `x i` is its `i`-th term. -/
instance : FunLike RealInfty ℕ ℝ := inferInstanceAs (FunLike (ℕ →₀ ℝ) ℕ ℝ)

/-- The inclusion `ℝᵏ → R^∞` of the `k`-th coordinate subspace: the extension of a `k`-tuple by
zeros, as a linear map into `R^∞`. -/
noncomputable def incl (k : ℕ) : (Fin k → ℝ) →ₗ[ℝ] RealInfty := extendByZero k

end RealInfty
