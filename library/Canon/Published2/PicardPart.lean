/-
The maximal Picard subgroupoid as a functor.
-/
import Canon.CobordismProgram.InvertibleTheories

/-!
# The maximal Picard subgroupoid as a functor

A symmetric monoidal functor sends invertible objects to invertible objects and invertible
morphisms to invertible morphisms, so it restricts to the maximal Picard subgroupoids.

## Main definitions

* `Published2.picardPart n`: the functor that takes a symmetric monoidal `(∞, n)`-category to its
  maximal Picard subgroupoid.
-/

universe u

open CategoryTheory HigherCat

namespace Published2

/-- The **functor of maximal Picard subgroupoids**: it takes a symmetric monoidal `(∞, n)`-category
to the part formed by its invertible objects and its invertible morphisms of all dimensions, and a
symmetric monoidal functor to its restriction to these parts.

See more: schommer-pries-invertible-tft p.7
See more: freed-hopkins-reflection-positivity-invertible-phases p.34
Convention: symmetric monoidal `(∞, n)`-categories are functors from Segal's category Γ to n-uple simplicial spaces, here any such functors, and the symmetric monoidal functors are the natural transformations between them. -/
def picardPart (n : ℕ) :
    (SegalGamma ⥤ NUpleSimplicialSpace.{u} n) ⥤ SegalGamma ⥤ NUpleSimplicialSpace.{u} n where
  obj := picardSubgroupoid
  map G :=
    { app := fun k =>
        { app := fun m => SSet.Subcomplex.lift _ (CobordismProgram.range_picardLevel_le G k m)
          naturality := fun m m' h => by
            ext q s
            exact Subtype.ext (congrArg (fun α => α.app q s.1) ((G.app k).naturality h)) }
      naturality := fun k k' ψ => by
        ext m q s
        exact Subtype.ext (congrArg (fun α => (α.app m).app q s.1) (G.naturality ψ)) }

end Published2
