/-
Tangential structures on submanifolds of a real vector space.
-/
import Canon.Bordism.Higher.TangentSpace
import Mathlib.Topology.VectorBundle.Constructions

/-!
# Tangential structures on submanifolds

Let `E` be a real vector bundle over a space `X`.  An `(X, E)`-structure on a submanifold `M` of a
real vector space is a continuous map `f` from `M` to `X` with an isomorphism of vector bundles from
the tangent bundle of `M` onto the pullback of `E` along `f`.  Framings are the case of a point `X`,
orientations the case of the tautological bundle over `BSO(n)`.

## Main definitions

* `Published3.Submanifold.TangentialStructure F E M`: the `(X, E)`-structures on `M`.
-/

open Bundle HigherBord

noncomputable section

namespace Published3.Submanifold

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

/-- The total space of the tangent bundle of a submanifold `M` of `V`: the pairs `(x, v)` of a point
`x` of `M` and a vector `v` tangent to `M` at `x`, a subspace of `M × V`. -/
abbrev TangentBundle (M : {M : Set V // IsSubmanifold n M}) : Type _ :=
  {p : M.1 × V // p.2 ∈ tangentSpace M.1 (p.1 : V)}

/-- An *`(X, E)`-structure*, or *tangential structure*, on an `n`-dimensional submanifold `M` of the
vector space `V`, for a real vector bundle `E` over a space `X`: a continuous map `f : M → X`
(`base`) with an isomorphism of vector bundles `TM ≅ f*E`, that is, a linear isomorphism `triv x`
from the tangent space of `M` at `x` onto the fibre of `E` over `f x`, for every point `x` of `M`,
such that together they form a homeomorphism from the total space of `TM` onto that of `f*E`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.68
See more: calaque-scheimbauer-infinity-n-cobordisms p.69
Convention: the manifold is a submanifold of a finite-dimensional `V`, its tangent bundle a subspace of `M × V`; `E` has model fibre a normed space `F`, of dimension `n` as soon as a non-empty `M` has a structure. -/
structure TangentialStructure {X : Type*} [TopologicalSpace X] (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] (E : X → Type*) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    [VectorBundle ℝ F E] (M : {M : Set V // IsSubmanifold n M}) where
  /-- The map `f` from `M` to `X`. -/
  base : C(M.1, X)
  /-- The isomorphisms from the tangent spaces onto the fibres of `f*E`. -/
  triv (x : M.1) : tangentSpace M.1 (x : V) ≃ₗ[ℝ] E (base x)
  /-- The isomorphisms form a homeomorphism of total spaces. -/
  isHomeomorph_triv : IsHomeomorph fun p : TangentBundle M =>
    (TotalSpace.mk' F p.1.1 (triv p.1.1 ⟨p.1.2, p.2⟩) : TotalSpace F (base *ᵖ E))

end Published3.Submanifold
