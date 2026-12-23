import Canon.Geometry.Manifold.Instances.Stiefel.Stable
import Canon.Lemmas.Links2.ManifoldSpace.Image
import Canon.Published2.ManifoldSpace.Space
import Mathlib.CategoryTheory.Subfunctor.Image

/-!
# Stabilisation of spaces of submanifolds

A submanifold of `ℝ^N` is also a submanifold of `ℝ^(N + 1)`. For manifolds with a tangential
structure this needs a map of the structures, which for the usual ones is the inclusion of the
planes of `ℝ^N` in the planes of `ℝ^(N + 1)`.

## Main definitions

* `Published2.ManifoldSpace.pushforward`: the map of spaces of submanifolds for an injective linear
  map.
* `Published2.ManifoldSpace.stabilise`: the map `ψ_θ(N, k) → ψ_θ(N + 1, k)`.
-/

open CategoryTheory Set

universe u v

noncomputable section

namespace Published2.ManifoldSpace

/-- The **map of spaces of submanifolds** for an injective linear map `f : V → V'`. A submanifold of
`V` with a `ξ`-structure goes to its image under `f`, and the value `y` of the structure at a point
to the value `j y` at the image of the point. Here `j` is a continuous map of the values that lies
over the map of subspaces that `f` induces.

See more: standard notion (S. Galatius, O. Randal-Williams, Monoids of moduli spaces of manifolds, Sections 2 and 3)
See more: schommer-pries-invertible-tft p.51
See more: schommer-pries-invertible-tft p.52
Convention: f is any injective linear map of finite-dimensional spaces, in place of the inclusion of ℝ^p in ℝ^(p + 1). -/
def pushforward {V V' : Type u} {Y Y' : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
    [TopologicalSpace Y] [TopologicalSpace Y'] (n : ℕ∞) (d : ℕ) {ξ : Y → Submodule ℝ V}
    {ξ' : Y' → Submodule ℝ V'} {f : V →L[ℝ] V'} (hf : Function.Injective f) (j : C(Y, Y'))
    (hξ : ∀ y, ξ' (j y) = (ξ y).map f.toLinearMap) :
    structuredFamilies n d univ ξ ⟶ structuredFamilies n d univ ξ' where
  app _ := ↾fun W =>
    ⟨fun p => Prod.map f j '' W.member p, W.isStructuredFamily.image hf j.continuous hξ⟩

/-- The **stabilisation** `ψ_θ(N, k) → ψ_θ(N + 1, k)`: a manifold in `ℝ^k × (-1, 1)^(N - k)` is
regarded as one in `ℝ^k × (-1, 1)^(N + 1 - k)`, with the last coordinate zero, and `j` takes the
values of its structure to values for the larger space.

See more: standard notion (S. Galatius, O. Randal-Williams, Monoids of moduli spaces of manifolds, Sections 2 and 3)
See more: schommer-pries-invertible-tft p.21
See more: schommer-pries-invertible-tft p.51
See more: schommer-pries-invertible-tft p.52
Convention: the new coordinate is the last one. -/
def stabilise {N : ℕ} {Y Y' : Type v} [TopologicalSpace Y] [TopologicalSpace Y'] (n : ℕ∞) (d k : ℕ)
    {ξ : Y → Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    {ξ' : Y' → Submodule ℝ (EuclideanSpace ℝ (Fin (N + 1)))} (j : C(Y, Y'))
    (hξ : ∀ y, ξ' (j y) = (ξ y).map (EuclideanSpace.stageInclusion N).toLinearMap) :
    (confined n d k ξ).toFunctor ⟶ (confined n d k ξ').toFunctor :=
  Subfunctor.lift ((confined n d k ξ).ι ≫ pushforward n d
    (f := (EuclideanSpace.stageInclusion N).toContinuousLinearMap)
    (EuclideanSpace.stageInclusion N).injective j hξ) (by
      rintro P _ ⟨W, rfl⟩ p _ ⟨z, hz, rfl⟩ i hi
      induction i using Fin.lastCases with
      | last => simp [EuclideanSpace.stageInclusion]
      | cast i => simpa [EuclideanSpace.stageInclusion] using W.2 p z hz i hi)

end Published2.ManifoldSpace
