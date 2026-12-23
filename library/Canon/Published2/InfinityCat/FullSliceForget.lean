import Canon.Published2.InfinityCat.FullSlice

/-!
# The sources of objects over an object

The objects over an object `x` of an ∞-category whose sources lie in a full subcategory `D` form an
∞-category. A diagram with the shape `D` gives one with the shape of this ∞-category: every object
over `x` is replaced by its source. Colimits of such diagrams are the values of left Kan extensions,
and, over a manifold, factorization homology.

## Main definition

* `Published2.fullSlice.forget D t`: the functor `D_{/t} ⟶ D`.
-/

universe u

open CategoryTheory SSet InfinityCat

namespace Published2

variable {C Y : SSet.{u}}

/-- The **projection** `D_{/t} ⟶ D` from the objects of a full subcategory `D` over a diagram `t` to
`D`. It forgets the diagram: if `t` is a single object `x`, it sends a morphism from an object of
`D` to `x` to its source. For the disks over a manifold this is `Disk_{n/M} ⟶ Disk_n`.

See more: lurie-htt p.289
See more: ayala-francis-factorization-homology p.14 -/
noncomputable def fullSlice.forget (D : C.Subcomplex) (t : Y ⟶ C) :
    (fullSlice D t : SSet.{u}) ⟶ (D : SSet.{u}) :=
  D.fromPreimage (altSliceOver.forget t)

end Published2
