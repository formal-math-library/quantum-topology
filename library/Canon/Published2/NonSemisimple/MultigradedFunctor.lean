/-
Monoidal functors from decorated cobordisms to multigraded vector spaces.
-/
import Canon.CGP.CobordismFunctor
import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# Monoidal functors from decorated cobordisms to multigraded vector spaces

The graded theory of decorated surfaces gives a surface with `n` connected components a vector space
graded by `ℤⁿ`.  It is a monoidal functor to the category of multigraded vector spaces of finite
dimension, where the maps keep the total degree.

## Main definition

* `Published2.NonSemisimple.IsMultigradedFunctor obj part map μ ε`: monoidal functors from decorated
  cobordisms to multigraded vector spaces.
-/

open CategoryTheory MonoidalCategory CGP
open scoped TensorProduct

universe u

namespace Published2.NonSemisimple

variable {r : ℕ} [NeZero r] {K : Type u} [Field K]

/-- The vector spaces `obj S` of decorated surfaces, with the parts `part S k` of the multidegrees
`k` and the maps `map M` of decorated cobordisms, are a **monoidal functor from the category `Cob`
to multigraded vector spaces** of finite dimension, with the coherence isomorphisms `μ` and `ε`:

* they are a monoidal functor from `Cob` to the vector spaces of finite dimension over `K`;
* the space of a decorated surface `S` is the direct sum of its parts, whose multidegrees have one
  integer for each connected component of `S`;
* the map of a decorated cobordism keeps the total degree, the sum of these integers;
* `μ` sends a product of vectors of the multidegrees `k` and `k'` to a vector of the multidegree
  `(k, k')`.

See more: bcgp-non-semisimple-tqft p.36
See more: bcgp-non-semisimple-tqft p.34
Convention: the source has `K = ℂ`. -/
structure IsMultigradedFunctor (obj : DecoratedSurface r → FGModuleCat.{u} K)
    (part : ∀ S : DecoratedSurface r, (Fin S.numComponentsB → ℤ) → Submodule K (obj S))
    (map : ∀ {S T : DecoratedSurface r}, DecoratedCobordism S T → (obj S ⟶ obj T))
    (μ : ∀ S T : DecoratedSurface r, obj S ⊗ obj T ≅ obj (S.sum T))
    (ε : 𝟙_ (FGModuleCat.{u} K) ≅ obj (DecoratedSurface.empty r)) : Prop
    extends IsMonoidalCobordismFunctor obj map μ ε where
  /-- A space is the direct sum of its parts. -/
  isInternal : ∀ S : DecoratedSurface r, DirectSum.IsInternal (part S)
  /-- The maps of decorated cobordisms keep the total degree. -/
  map_mem : ∀ {S T : DecoratedSurface r} (M : DecoratedCobordism S T)
    (k : Fin S.numComponentsB → ℤ), ∀ x ∈ part S k,
      map M x ∈ ⨆ (l : Fin T.numComponentsB → ℤ) (_ : ∑ i, l i = ∑ i, k i), part T l
  /-- The coherence isomorphisms join the multidegrees. -/
  μ_mem : ∀ (S T : DecoratedSurface r) (k : Fin S.numComponentsB → ℤ)
    (k' : Fin T.numComponentsB → ℤ), ∀ x ∈ part S k, ∀ y ∈ part T k',
      FGModuleCat.isoToLinearEquiv (μ S T) (x ⊗ₜ[K] y) ∈ part (S.sum T) (Fin.append k k')

end Published2.NonSemisimple
