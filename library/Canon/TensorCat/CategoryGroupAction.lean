/-
Actions of a group on a category.
-/
import Mathlib.Algebra.Group.Defs
import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Equivalence

/-!
# Group actions on categories

An action of a group `G` on a category `C` is a monoidal functor from the discrete monoidal
category of `G` to the monoidal category of autoequivalences of `C`: it assigns to each `g : G`
an autoequivalence `T_g` of `C` and to each pair `g, h` an isomorphism of functors
`γ_{g,h} : T_g ∘ T_h ≅ T_{gh}`, and these are associative in the three ways of multiplying
three elements.

## Main definition

* `TensorCat.CategoryGroupAction G C`: an action of the group `G` on the category `C`, written
  out.

An action on a monoidal category by monoidal autoequivalences is `TensorCat.GroupAction`; it
has an underlying action on the category.
-/

namespace TensorCat

open CategoryTheory

universe w v u

/-- An action of the group `G` on the category `C`: for each `g` a functor `F g : C ⥤ C` that
is an equivalence of categories, and for each pair `g, h` a natural isomorphism `γ g h` from
the composite `F g ∘ F h` (first `F h`, then `F g`) to `F (g * h)`. For three elements the two
composites of these isomorphisms from `F g ∘ F h ∘ F k` to the functor of the product agree,
the functors of `(g * h) * k` and `g * (h * k)` being identified.

Convention: this is a monoidal functor from the discrete monoidal category of `G` to the autoequivalences of `C` without its unit constraint, which is not a datum: since `F 1` is an equivalence with `F 1 ∘ F 1 ≅ F 1`, there is exactly one isomorphism from `F 1` to the identity functor that `F 1` sends to `γ 1 1`, and it satisfies the unit laws.

See more: egno-tensor-categories p.52
See more: hesse-schweigert-valentino-frobenius-homotopy-fixed-points p.6
See more: egno-tensor-categories p.52 -/
structure CategoryGroupAction (G : Type w) [Group G] (C : Type u) [Category.{v} C] where
  /-- The functor by which `g` acts. -/
  F (g : G) : C ⥤ C
  /-- Each group element acts by an equivalence of categories. -/
  isEquivalence (g : G) : (F g).IsEquivalence
  /-- The isomorphism from acting by `h` and then by `g` to acting by `g * h`. -/
  γ (g h : G) : F h ⋙ F g ≅ F (g * h)
  /-- The two ways from `F g ∘ F h ∘ F k` to the action of the triple product agree. -/
  assoc (g h k : G) (X : C) :
    (γ g h).hom.app ((F k).obj X) ≫ (γ (g * h) k).hom.app X =
      (F g).map ((γ h k).hom.app X) ≫ (γ g (h * k)).hom.app X ≫
        eqToHom (congrArg (fun m => (F m).obj X) (mul_assoc g h k).symm)

namespace CategoryGroupAction

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C]

instance instIsEquivalenceF (T : CategoryGroupAction G C) (g : G) : (T.F g).IsEquivalence :=
  T.isEquivalence g

end CategoryGroupAction

end TensorCat
