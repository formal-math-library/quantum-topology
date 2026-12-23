import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.Topology.Category.TopCat.Sphere

/-!
# The acyclic fibrations of topological spaces

In Quillen's model structure on topological spaces the maps that are both a fibration and a weak
equivalence are those with the right lifting property against the boundary inclusions of discs.

## Main definitions

* `Published2.acyclicFibrations`: the class of these maps.
-/

universe u

open CategoryTheory

namespace Published2

/-- The **acyclic fibrations** of topological spaces: the continuous maps `p : X → Y` with the right
lifting property against the inclusion `∂D^n → D^n` of the boundary of the disc, for every `n ≥ 0`.
So a map `D^n → Y` with a lift to `X` over the boundary has a lift to `X` that extends the given
one.

See more: schwede-global-homotopy-theory p.763
Convention: for n = 0 the disc is a point and its boundary is empty. -/
def acyclicFibrations : MorphismProperty TopCat.{u} :=
  (MorphismProperty.ofHoms TopCat.diskBoundaryInclusion.{u}).rlp

end Published2
