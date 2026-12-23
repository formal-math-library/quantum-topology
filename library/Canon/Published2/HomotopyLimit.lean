/-
Homotopy limits of diagrams of simplicial sets.
-/
import Canon.HigherCat.LevelwiseHolim.Cone
import Canon.HigherCat.WeakEquivalence

/-!
# Homotopy limit cones of simplicial sets

A cone over a diagram `F` of simplicial sets exhibits its point as a homotopy limit of `F` if the
map from the point to the homotopy limit of a diagram of Kan complexes weakly equivalent to `F` is
a weak equivalence. For a diagram of Kan complexes the cobar construction is the homotopy limit:
the space of homotopy coherent families of points.

## Main definitions

* `Published2.HomotopyLimit.IsHomotopyLimit c`: the cone `c` is a homotopy limit.
-/

universe u

open CategoryTheory Limits MonoidalCategory HigherCat

namespace Published2.HomotopyLimit

/-- The cone `c` over the diagram `F` of simplicial sets *exhibits its point as a homotopy limit*
of `F`: for some weak equivalence `w` from `F` to a diagram `F'` of Kan complexes, the map that
the cone gives from its point to the homotopy limit of `F'`, the space of homotopy coherent
families of points of the `F' j`, is a weak equivalence.

See more: lurie-htt p.852
Convention: the source takes an injectively fibrant `F'` and its limit. Here `F'` is only levelwise a Kan complex, and coherent families compute its homotopy limit. The choice of `F'` is immaterial. -/
def IsHomotopyLimit {J : Type} [SmallCategory J] {F : J ⥤ SSet.{u}} (c : Cone F) : Prop :=
  ∃ (F' : J ⥤ SSet.{u}) (w : F ⟶ F'),
    (∀ j, SSet.KanComplex (F'.obj j)) ∧ (∀ j, IsWeakEquivalence (w.app j)) ∧
      IsWeakEquivalence
        (constToCoherentNat c.pt ≫ coherentNat.postcomp (𝟙_ (J ⥤ SSet.{u})) (c.π ≫ w))

end Published2.HomotopyLimit
