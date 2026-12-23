import Canon.HigherCat.KMonoidal
import Canon.HigherCat.PostnikovTower

/-!
# Homotopy n-categories of monoidal higher categories

The homotopy n-category of an `(∞, n)`-category `X` is an n-category with a functor from `X` to it
through which the functors from `X` to all n-categories factor in an essentially unique way. If `X`
is k-tuply monoidal, then so is its homotopy n-category, and the universal property holds for
monoidal functors to k-tuply monoidal n-categories. Here k-tuply monoidal higher categories are
given by their k-fold deloopings, whose maps are the monoidal functors.

## Main definitions

* `Published3.SegalSpace.IsMonoidalHomotopyNCategory k f`: the map `f` exhibits its target as the
  homotopy n-category of its source.
-/

universe u

open CategoryTheory HigherCat

namespace Published3.SegalSpace

/-- A map `f` from `X` to `T` exhibits `T` as the homotopy n-category of the k-tuply monoidal
`(∞, n)`-category `X`, both in delooped form: `T` is a k-tuply monoidal n-category, that is, a
k-monoidal complete n-fold Segal space whose top morphisms between two parallel morphisms form a
set up to homotopy, and for every k-tuply monoidal n-category `Z` composition with `f` is an
equivalence from the space of maps `T ⟶ Z` to the space of maps `X ⟶ Z`.

See more: lurie-classification-tft-cobordism-hypothesis p.23
Convention: the source has `k = 0`; for larger `k` the maps of the k-fold deloopings are the monoidal functors. Here `n` counts all directions, the `k` of the delooping included, and `X` may be any n-uple simplicial space. -/
def IsMonoidalHomotopyNCategory (k : ℕ) {n : ℕ} {X T : NUpleSimplicialSpace.{u} n} (f : X ⟶ T) :
    Prop :=
  (IsKMonoidal k 0 T ∧ HasTruncatedCells 0 T) ∧
    ∀ Z : NUpleSimplicialSpace.{u} n, IsKMonoidal k 0 Z → HasTruncatedCells 0 Z →
      IsWeakEquivalence (coherentNat.precomp f Z)

end Published3.SegalSpace
