import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat

/-!
# Essentially surjective functors between infinity-categories

## Main definitions

* `Published2.InfinityCat.IsEssentiallySurjective F`: the map `F` of simplicial sets is
  essentially surjective on homotopy categories.
-/

universe u

open CategoryTheory SSet

namespace Published2.InfinityCat

/-- A map `F : C ⟶ D` of simplicial sets is *essentially surjective* if the functor between the
homotopy categories of `C` and `D` that it induces is essentially surjective: every object of `D`
is isomorphic in the homotopy category to `F c` for some object `c` of `C`.

See more: lurie-htt p.61 -/
def IsEssentiallySurjective {C D : SSet.{u}} (F : C ⟶ D) : Prop :=
  (hoFunctor.map F).toFunctor.EssSurj

end Published2.InfinityCat
