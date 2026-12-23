/-
Actions of a group on a monoidal category.
-/
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.EqToHom
import Mathlib.Algebra.Group.Defs

/-!
# Group actions on monoidal categories

An action of a group `G` on a monoidal category `C` assigns to each `g : G` a monoidal
autoequivalence `T_g` of `C` and to each pair `g, h` an isomorphism of monoidal functors
`γ_{g,h} : T_g ∘ T_h ≅ T_{gh}`, associative in the three ways of multiplying three
elements. This is a monoidal functor from the discrete monoidal category of `G` to the
monoidal category of monoidal autoequivalences of `C`, written out.

* `TensorCat.GroupAction G C`: such an action.

For an action on a linear monoidal category one asks in addition that the functors `T_g`
are additive and linear, as hypotheses on `T.F g`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

/-- An action of the group `G` on the monoidal category `C`: for each `g` a functor
`F g : C ⥤ C` with a monoidal structure, which is an equivalence of categories, and for
each pair `g, h` a natural isomorphism `γ g h` from the composite `F g ∘ F h` (first
`F h`, then `F g`) to `F (g * h)`, which is monoidal. For three elements the two
composites of these isomorphisms from `F g ∘ F h ∘ F k` to the functor of the product
agree, the functors of `(g * h) * k` and `g * (h * k)` being identified.

Convention: the unit constraint of the monoidal functor `g ↦ F g` is not a datum; since `F 1` is an equivalence with `F 1 ∘ F 1 ≅ F 1`, a monoidal isomorphism from the identity functor to `F 1` exists.

See more: egno-tensor-categories p.52 -/
structure GroupAction (G : Type w) [Group G] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] where
  /-- The functor by which `g` acts. -/
  F (g : G) : C ⥤ C
  /-- The monoidal structure of the functor by which `g` acts. -/
  monoidal (g : G) : (F g).Monoidal
  /-- Each group element acts by an equivalence of categories. -/
  isEquivalence (g : G) : (F g).IsEquivalence
  /-- The isomorphism from acting by `h` and then by `g` to acting by `g * h`. -/
  γ (g h : G) : F h ⋙ F g ≅ F (g * h)
  /-- Each `γ g h` is an isomorphism of monoidal functors. -/
  γ_monoidal (g h : G) : NatTrans.IsMonoidal (γ g h).hom
  /-- The two ways from `F g ∘ F h ∘ F k` to the action of the triple product agree. -/
  assoc (g h k : G) (X : C) :
    (γ g h).hom.app ((F k).obj X) ≫ (γ (g * h) k).hom.app X =
      (F g).map ((γ h k).hom.app X) ≫ (γ g (h * k)).hom.app X ≫
        eqToHom (congrArg (fun m => (F m).obj X) (mul_assoc g h k).symm)

namespace GroupAction

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]

instance instMonoidalF (T : GroupAction G C) (g : G) : (T.F g).Monoidal :=
  T.monoidal g

instance instIsEquivalenceF (T : GroupAction G C) (g : G) : (T.F g).IsEquivalence :=
  T.isEquivalence g

instance instIsMonoidalγ (T : GroupAction G C) (g h : G) : NatTrans.IsMonoidal (T.γ g h).hom :=
  T.γ_monoidal g h

end GroupAction

end TensorCat
