/-
Systems of disjoint incompressible tori in a 3-manifold with chosen product neighbourhoods.
-/
import Canon.Manifold3.Incompressible
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Systems of thickened incompressible tori

A 3-manifold is cut along a system of disjoint incompressible tori by removing an open tubular
neighbourhood of each. The tubular neighbourhood of a torus that does not meet the boundary of an
orientable 3-manifold is a product `T² × ℝ`; here a product structure is chosen for each torus.

## Main definitions

* `Published3.IsThickenedTorusSystem I b`: the maps `b i` are smooth product neighbourhoods of the
  tori of a system of disjoint incompressible tori.
-/

open scoped Manifold ContDiff

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- The maps `b i : T² × ℝ → M` form a **system of thickened incompressible tori** in the 3-manifold
`M`. There are finitely many of them; they are diffeomorphisms onto disjoint open subsets of `M`,
the tubular neighbourhoods; and the tori `b i (T² × {0})` are incompressible, that is, their
fundamental groups inject into that of `M`.

See more: budney-jsj-knot-complements p.2
See more: afw-3-manifold-groups p.10
Convention: incompressible is read on fundamental groups; the neighbourhoods are open, without boundary points of `M`, and come with a parametrisation; there may be no torus, and parallel tori are allowed; stated for a manifold over any model, the case of the sources being dimension three. -/
structure IsThickenedTorusSystem (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {ι : Type*} (b : ι → (Circle × Circle) × ℝ → M) : Prop where
  /-- There are finitely many tori. -/
  finite : Finite ι
  /-- Their neighbourhoods are open and the product structures are smooth. -/
  isLocalDiffeomorph : ∀ i, IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) I ∞ (b i)
  /-- The product structures are injective and the neighbourhoods are disjoint. -/
  injective : Function.Injective fun p : ι × (Circle × Circle) × ℝ => b p.1 p.2
  /-- The tori are incompressible. -/
  isPi1Injective : ∀ i, Manifold3.IsPi1Injective (b i '' {p | p.2 = 0})

end Published3
