import Canon.HigherCat.WeakEquivalence
import Mathlib.CategoryTheory.Comma.Over.Pullback

/-!
# Sharp maps and universal weak equivalences

Two properties of maps of simplicial sets that say when base change respects weak homotopy
equivalences.  The base change of a map of simplicial sets over `B` along a map `a : A ⟶ B` is the
map `A ×_B X ⟶ A ×_B Y` of fibre products.  A weak equivalence over `B` is universal if all its base
changes are weak equivalences, and a map to `B` is sharp if the base change along it keeps all weak
equivalences over `B`.

## Main definitions

* `Published2.SharpMap.IsUniversalWeakEquivalence`
* `Published2.SharpMap.IsSharp`
-/

universe u

open CategoryTheory

namespace Published2.SharpMap

/-- A map `f : X ⟶ Y` of simplicial sets over `B` is a **universal weak equivalence** if its base
change along every map `a : A ⟶ B` of simplicial sets, the map `A ×_B X ⟶ A ×_B Y` of fibre
products, is a weak homotopy equivalence.

See more: standard textbooks -/
def IsUniversalWeakEquivalence {B : SSet.{u}} {X Y : Over B} (f : X ⟶ Y) : Prop :=
  ∀ ⦃A : SSet.{u}⦄ (a : A ⟶ B), HigherCat.IsWeakEquivalence ((Over.pullback a).map f).left

/-- A map `q : X ⟶ B` of simplicial sets is **sharp** if base change along `q` keeps weak homotopy
equivalences: for every map `w : A' ⟶ A` of simplicial sets over `B` that is a weak homotopy
equivalence, the map `A' ×_B X ⟶ A ×_B X` of fibre products is one too.

See more: standard textbooks -/
def IsSharp {X B : SSet.{u}} (q : X ⟶ B) : Prop :=
  ∀ ⦃A' A : Over B⦄ (w : A' ⟶ A), HigherCat.IsWeakEquivalence w.left →
    HigherCat.IsWeakEquivalence ((Over.pullback q).map w).left

end Published2.SharpMap
