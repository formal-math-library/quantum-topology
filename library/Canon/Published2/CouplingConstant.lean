/-
Embeddings of Hilbert modules in copies of the standard form and the coupling constant of Murray and
von Neumann.
-/
import Canon.Published2.GNS
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The coupling constant

Let `A` be a finite von Neumann algebra with its trace `τ`.  A Hilbert space `H` on which `A` acts
is compared with the standard form `L²(A, τ)`: it embeds in the sum of countably many copies of it,
and the coupling constant `dim_A H` says how many copies it fills.  The embedding is recorded by
the adjoints of its components, which are operators from `L²(A, τ)` to `H`.

## Main definitions

* `Published2.TracialState.IsModuleBasis τ π L`: the adjoints of the operators `L i` are the
  components of such an embedding.
* `Published2.TracialState.couplingConstant τ π`: the coupling constant of the module.
-/

open scoped ENNReal

namespace Published2.TracialState

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The operators `L i` from `L²(A, τ)` to the left Hilbert module `H` over `A`, with action `π`,
are the adjoints of the components of an **isometry of modules** `u` from `H` to a sum of copies of
`L²(A, τ)`: they commute with the actions of `A`, and every vector `ξ` of `H` is the sum of the
vectors `L i (L i)⋆ ξ`, which says `u⋆ u = 1`.  The image of `u` need not be the whole sum, so the
operators need not be orthogonal to each other.

See more: banica-principles-operator-algebras p.244
See more: banica-principles-operator-algebras p.243
Convention: the source's isometry `u` from `H` to `L²(A) ⊗ ℓ²(ℕ)` with `u x = (x ⊗ 1) u` is given by its components `(L i)⋆`; the index set is arbitrary. -/
structure IsModuleBasis (τ : TracialState A) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) {ι : Type*}
    (L : ι → τ.L2 →L[ℂ] H) : Prop where
  /-- The operators commute with the actions of the algebra. -/
  intertwines : ∀ i a ξ, L i (τ.leftMul a ξ) = π a (L i ξ)
  /-- The products of the operators and their adjoints add up to the identity. -/
  hasSum : ∀ ξ, HasSum (fun i => L i (ContinuousLinearMap.adjoint (L i) ξ)) ξ

/-- The **coupling constant** `dim_A H` of Murray and von Neumann, for a left Hilbert module `H`
over `A` with action `π`: the trace of the projection `u u⋆` for an isometry of modules `u` from `H`
to a sum of copies of `L²(A, τ)`.  If `(L i)⋆` are the components of `u`, this trace is the sum of
the numbers `‖L i 1‖²`, where `1` is the vector of the unit in `L²(A, τ)`.  It is the same for all
isometries.

See more: banica-principles-operator-algebras p.244
Convention: it is written as an infimum over the isometries to countably many copies, so it is `∞` when there are none; `A` may be any algebra with a tracial state, in the source it is a factor of type II₁. -/
noncomputable def couplingConstant (τ : TracialState A) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) : ℝ≥0∞ :=
  ⨅ (L : ℕ → τ.L2 →L[ℂ] H) (_ : τ.IsModuleBasis π L), ∑' i, ‖L i (τ.toL2 1)‖ₑ ^ 2

end Published2.TracialState
