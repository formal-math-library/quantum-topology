/-
The image of a link under an injective immersion.
-/
import Canon.Knot.Basic

/-!
# Images of links

An injective immersion of manifolds, for instance a diffeomorphism, carries links to links.

## Main definition

* `Published3.imageLink L f`: the image of the link `L` under the injective immersion `f`.
-/

open scoped Manifold ContDiff

namespace Published3

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {M M' : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M'] {n : ℕ}

/-- The *image* of the link `L` in the manifold `M` under a smooth injective immersion `f` of `M`
into the manifold `M'`, for instance under a diffeomorphism of space.  It is the link in `M'` with
as many components as `L`, whose components are those of `L` followed by `f`.

See more: standard textbooks
Convention: a link is a numbered family of parametrized circles; the image keeps the numbering and the parameters, so also the directions. -/
def imageLink [IsManifold I' ∞ M'] [T2Space M'] (L : Knot.Link I M n) (f : M → M')
    (hf : ContMDiff I I' ∞ f) (hinj : Function.Injective f)
    (himm : ∀ x, Function.Injective (mfderiv I I' f x)) : Knot.Link I' M' n :=
  L.map f hf hinj himm

end Published3
