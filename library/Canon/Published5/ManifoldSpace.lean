import Canon.Bordism.Higher.SubmanifoldSpace
import Mathlib.Data.Bundle

/-!
# The space of closed manifolds with a tangential structure

The submanifolds of a real vector space `V` that are closed as subsets, compact or not, form a
space in which a manifold may escape to infinity and disappear. This file adds a tangential
structure: a map of bundles from the tangent bundle of the manifold to a fixed vector bundle `E`.
For the bundle `E = θ^*γ_d` of a tangential structure `θ` and `V = ℝ^N` this is the space
`Ψ_θ(ℝ^N)`, from which the cobordism category and its classifying space are studied.

## Main definitions

* `Published5.tangentVectors M`: the total space of the tangent bundle of a submanifold `M` of
  `V`, a subspace of `V × V`.
* `Published5.ManifoldSpace F E d V`: the space of closed `d`-manifolds in `V` with a bundle map
  from the tangent bundle to `E`.
* `Published5.ManifoldSpace.empty`: the empty manifold, the base point.
-/

open Bundle HigherBord Set

namespace Published5

/-- The total space of the tangent bundle of a subset `M` of a real normed space `V`: the pairs of
a point of `M` and a vector tangent to `M` at it, with the topology of a subspace of `V × V`. -/
def tangentVectors {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (M : Set V) : Set (V × V) :=
  {q | q.1 ∈ M ∧ q.2 ∈ tangentSpace M q.1}

/-- The **space `Ψ_E(V)` of closed manifolds with an `E`-structure** in a real vector space `V`.
Its points are the pairs `(M, ℓ)` of a `d`-dimensional submanifold `M` of `V` without boundary,
closed as a subset but not always compact, and a bundle map `ℓ` from the tangent bundle of `M` to
`E`: a continuous map of the total spaces that is a linear isomorphism from each tangent space
onto a fibre. A pair is near `(M, ℓ)` when its manifold is near `M` on a compact part of `V`, as in
the space of closed submanifolds, and its bundle map has values near those of `ℓ` on a compact set
of tangent vectors.

For a fibration `θ` and `E = θ^*γ_d` the lifts of the Gauss map of `M` through `θ` are the bundle
maps that send each tangent vector to itself. The manifolds with a lift and those with a bundle map
form homotopy equivalent spaces.

See more: S. Galatius and O. Randal-Williams, Monoids of moduli spaces of manifolds, the spaces Ψ_θ(ℝ^n)
See more: schommer-pries-invertible-tft p.21
See more: gmtw-homotopy-type-cobordism p.19
Convention: the declaration is the set of these pairs, of which the topology is a separate declaration; a structure is a bundle map, to θ^*γ_d in the first source and to E in Example 2.13 of the second, in place of a lift of the Gauss map, which gives a homotopy equivalent space; V is meant to be finite-dimensional, E is any family of vector spaces with a topology on its total space. -/
structure ManifoldSpace {X : Type} (F : Type) (E : X → Type) [∀ x, AddCommMonoid (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] (d : ℕ) (V : Type)
    [NormedAddCommGroup V] [NormedSpace ℝ V] where
  /-- The manifold. -/
  manifold : ClosedSubmanifold (univ : Set V) d
  /-- The map from the tangent bundle of the manifold to `E`. -/
  toFun : tangentVectors manifold.1 → TotalSpace F E
  /-- The map is continuous. -/
  continuous_toFun : Continuous toFun
  /-- The map is a linear isomorphism from each tangent space onto a fibre. -/
  exists_linearEquiv (x : manifold.1) :
    ∃ (b : X) (L : tangentSpace manifold.1 (x : V) ≃ₗ[ℝ] E b),
      ∀ v : tangentSpace manifold.1 (x : V), toFun ⟨(x, v), x.2, v.2⟩ = TotalSpace.mk' F b (L v)

namespace ManifoldSpace

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Two structured manifolds are equal when they have the same points and the same value at each
tangent vector. -/
theorem ext {M N : ManifoldSpace F E d V} (h : M.manifold.1 = N.manifold.1)
    (h' : ∀ q hM hN, M.toFun ⟨q, hM⟩ = N.toFun ⟨q, hN⟩) : M = N := by
  obtain ⟨⟨M, hM⟩, f, hf, hf'⟩ := M
  obtain ⟨⟨N, hN⟩, g, hg, hg'⟩ := N
  obtain rfl : M = N := h
  obtain rfl : f = g := funext fun q => h' q.1 q.2 q.2
  rfl

/-- The underlying point of the space of closed submanifolds of `V`. -/
def forget (M : ManifoldSpace F E d V) : SubmanifoldSpace (univ : Set V) d :=
  M.manifold

/-- The structured manifolds whose bundle map sends the tangent vectors in `C` into `O`. -/
def valuesIn (C : Set (V × V)) (O : Set (TotalSpace F E)) : Set (ManifoldSpace F E d V) :=
  {M | ∀ q : tangentVectors M.manifold.1, q.1 ∈ C → M.toFun q ∈ O}

/-- The coarsest topology for which the underlying manifold is continuous in the space of closed
submanifolds and, for each compact set of vectors and each open set of the total space of `E`, the
structured manifolds that send the one into the other form an open set. -/
instance : TopologicalSpace (ManifoldSpace F E d V) :=
  .induced forget inferInstance ⊓
    .generateFrom {s | ∃ C O, IsCompact C ∧ IsOpen O ∧ s = valuesIn C O}

/-- The empty manifold. -/
def empty : ManifoldSpace F E d V where
  manifold := ⟨∅, empty_subset _, by simp, fun x hx => hx.elim⟩
  toFun q := q.2.1.elim
  continuous_toFun := continuous_of_const fun q => q.2.1.elim
  exists_linearEquiv x := x.2.elim

end ManifoldSpace

end Published5
