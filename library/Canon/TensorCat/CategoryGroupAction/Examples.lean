/-
Examples of actions of a group on a category.
-/
import Canon.TensorCat.CategoryGroupAction
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.CategoryTheory.Discrete.Basic

/-!
# Examples of group actions on categories

* `TensorCat.CategoryGroupAction.trivial G C`: the trivial action of `G` on `C`, by identity
  functors.
* `TensorCat.CategoryGroupAction.ofMulAction G X`: a group `G` acting on a type `X` acts on the
  discrete category of `X`, whose objects are the elements of `X`.
-/

namespace TensorCat

open CategoryTheory

universe w v u

namespace CategoryGroupAction

/-- The trivial action of `G` on `C`: every element acts by the identity functor, and the
isomorphisms `γ g h` are identities. -/
def trivial (G : Type w) [Group G] (C : Type u) [Category.{v} C] : CategoryGroupAction G C where
  F _ := 𝟭 C
  isEquivalence _ := inferInstance
  γ _ _ := Functor.leftUnitor (𝟭 C)
  assoc _ _ _ _ := by simp

/-- The action of `G` on the discrete category of a type `X` on which `G` acts: the element
`g` moves the object `x` to `g • x`. -/
def ofMulAction (G : Type w) [Group G] (X : Type u) [MulAction G X] :
    CategoryGroupAction G (Discrete X) where
  F g := (Discrete.equivalence (MulAction.toPerm g)).functor
  isEquivalence g := (Discrete.equivalence (MulAction.toPerm g)).isEquivalence_functor
  γ g h := Discrete.natIso fun x => Discrete.eqToIso
    (show g • h • x.as = (g * h) • x.as from (mul_smul g h x.as).symm)
  assoc _ _ _ _ := Subsingleton.elim _ _

end CategoryGroupAction

end TensorCat
