/-
The composition of bimodule functors along a relative Deligne tensor product, balanced over the
centre of the middle category.
-/
import Canon.Published2.HomModule.Action
import Canon.TensorCat.BimoduleEndBimodule
import Canon.TensorCat.CentralBimoduleAction
import Canon.TensorCat.TC.Composite

/-!
# The composition functor on bimodule functors

Let `P` be the relative product `M ⊠_D N` of a finite `C`–`D`-bimodule category `M` and a finite
`D`–`E`-bimodule category `N`, and `P'` that of `M'` and `N'`.  Bimodule functors `F` from `M` to
`M'` and `G` from `N` to `N'` induce the functor `F ⊠_D G` from `P` to `P'`, with
`(F ⊠_D G) (m ⊠ n) = F m ⊠ G n`.  A central object `z` of `D` acts on the functors from `M` to `M'`
from the right, by `F ↦ F ∘ (- ⊙ᵣ z)`, and on those from `N` to `N'` from the left, by
`G ↦ (z ⊙ₗ -) ∘ G`; as `F` commutes with the action of `z`, which moves across `⊠`, the functor
`(F, G) ↦ F ⊠_D G` is balanced over the Drinfeld centre of `D`.

## Main definitions

* `Published.TensorCategory.EndComposition c c'`: the composition functor `(F, G) ↦ F ⊠_D G` for
  presentations `c` of `P` as `M ⊠_D N` and `c'` of `P'` as `M' ⊠_D N'`, with its balancing.
-/

noncomputable section

namespace Published.TensorCategory

open CategoryTheory MonoidalCategory MonoidalOpposite TensorCat

open DrinfeldCenter (linearMonoidalCat)

open Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe w v

/-- The left action of the monoidal category `Hom(b, b)`, with `f ⊗ g = f ∘ g`, on the category
`Hom(a, b)` of a bicategory: `f` sends `m : a ⟶ b` to `f ∘ m`. -/
@[instance_reducible]
def postcomp {B : Type*} [Bicategory B] (a b : B) :
    MonoidalLeftAction (EndMonoidal b)ᴹᵒᵖ (a ⟶ b) where
  actionObj f m := m ≫ unmop f
  actionHomLeft η m := Bicategory.whiskerLeft m (Quiver.Hom.unmop η)
  actionHomRight f _ _ θ := Bicategory.whiskerRight θ (unmop f)
  actionAssocIso f g m := (Bicategory.associator m (unmop g) (unmop f)).symm
  actionUnitIso m := Bicategory.rightUnitor m
  actionHom_comp f₁ f₂ g₁ g₂ := by simp [Bicategory.whisker_exchange_assoc]
  actionAssocIso_hom_naturality {_ c₂ c₃ _ d₁ _} f g h := by
    simpa using congrArg (Bicategory.whiskerLeft d₁ · ≫ _)
      (Bicategory.whisker_exchange (Quiver.Hom.unmop g) (Quiver.Hom.unmop f)).symm

variable {k : Type w} [Field k] {C D E : FinTensorCat.{w, v, v} k} {M M' : FinBimodCat k C D}
  {N N' : FinBimodCat k D E} {P P' : FinBimodCat k C E}

section Action

attribute [local instance] sectLUnitMonoidal sectRUnitMonoidal endofunctorMonoidalCategory

/-- The right action of the centre of `D` on the bimodule functors from `M` to `M'`, with
`F ⊙ᵣ z = F ∘ (- ⊙ᵣ z)`. -/
@[instance_reducible]
def centreRightAction (M M' : FinBimodCat k C D) :
    MonoidalRightAction (linearMonoidalCat k D.carrier) (M ⟶ M') :=
  letI : MonoidalRightAction M.endBimodule.carrier (M ⟶ M') := Published2.HomModule.precomp M M'
  MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
    ((M.endBimodule.right ⋙ DrinfeldCenter.forget M.endBimodule.carrier) ⋙
      MonoidalRightAction.curriedAction M.endBimodule.carrier (M ⟶ M'))

/-- The left action of the centre of `D` on the bimodule functors from `N` to `N'`, with
`z ⊙ₗ G = (z ⊙ₗ -) ∘ G`. -/
@[instance_reducible]
def centreLeftAction (N N' : FinBimodCat k D E) :
    MonoidalLeftAction (linearMonoidalCat k D.carrier) (N ⟶ N') :=
  letI : MonoidalLeftAction N'.endBimodule.carrier (N ⟶ N') := postcomp N N'
  MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop
    ((N'.endBimodule.left ⋙ DrinfeldCenter.forget N'.endBimodule.carrier) ⋙
      MonoidalLeftAction.curriedActionMop N'.endBimodule.carrier (N ⟶ N'))

end Action

attribute [local instance] centreRightAction centreLeftAction

/-- The value at `m` of the functor `F ⊙ᵣ z`, for a central object `z`, is `F (m ⊙ᵣ z)`. -/
def actRightIso (F : M ⟶ M') (z : linearMonoidalCat k D.carrier) (m : M.carrier) :
    (F ⊙ᵣ z).toFunctor.obj m ≅ F.toFunctor.obj (m ⊙ᵣ (DrinfeldCenter.forget D.carrier).obj z) :=
  F.toFunctor.mapIso (((MonoidalRightAction.curriedAction D.carrier M.carrier).obj
    ((DrinfeldCenter.forget D.carrier).obj z)).mapIso (λₗ m))

/-- The value at `n` of the functor `z ⊙ₗ G`, for a central object `z`, is `z ⊙ₗ G n`. -/
def actLeftIso (z : linearMonoidalCat k D.carrier) (G : N ⟶ N') (n : N.carrier) :
    (z ⊙ₗ G).toFunctor.obj n ≅ (DrinfeldCenter.forget D.carrier).obj z ⊙ₗ G.toFunctor.obj n :=
  ρᵣ _

/-- The **composition functor** `(F, G) ↦ F ⊠_D G` from the bimodule functors `M → M'` and `N → N'`
to those between the relative products `P = M ⊠_D N` and `P' = M' ⊠_D N'` over `D`, presented by `c`
and `c'`, as a functor balanced over the Drinfeld centre of `D`.  It consists of

* a functor `balanced` of two variables, right exact and linear in each, with a balancing
  `(F ∘ (- ⊙ᵣ z)) ⊠_D G ≅ F ⊠_D ((z ⊙ₗ -) ∘ G)` over the centre of `D`;
* isomorphisms `(F ⊠_D G) (m ⊠ n) ≅ F m ⊠ G n`, natural in all four variables, that exhibit
  `F ⊠_D G` as the bimodule functor induced by `F` and `G`, and under which the balancing is the
  passage `F (m ⊙ᵣ z) ⊠ G n ≅ (F m ⊙ᵣ z) ⊠ G n ≅ F m ⊠ (z ⊙ₗ G n)`.

These data are unique up to a unique isomorphism, as `P` has the universal property of the relative
product.

See more: kong-zheng-center-functor-fully p.24
Convention: relative products are given by their universal property, so the composition functor is presented by its values on the objects `m ⊠ n`; finite tensor categories, the multi-tensor categories of the source, are rigid and small. -/
structure EndComposition (c : FinBimodCat.Composite M N P)
    (c' : FinBimodCat.Composite M' N' P') where
  /-- The functor `(F, G) ↦ F ⊠_D G`, with its balancing over the centre of `D`. -/
  balanced : TensorCat.BalancedFunctor k (linearMonoidalCat k D.carrier) (M ⟶ M') (N ⟶ N')
    (P ⟶ P')
  /-- The isomorphisms `(F ⊠_D G) (m ⊠ n) ≅ F m ⊠ G n`. -/
  iso (F : M ⟶ M') (G : N ⟶ N') (m : M.carrier) (n : N.carrier) :
    ((balanced.functor.obj F).obj G).toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
      (c'.functor.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n)
  /-- The functor `F ⊠_D G` is induced by `F` and `G`. -/
  isInducedIso (F : M ⟶ M') (G : N ⟶ N') :
    c.IsInducedIso c' F G ((balanced.functor.obj F).obj G) (iso F G)
  /-- The isomorphisms are natural in `F` and `G`: the transformation `θ ⊠_D η` is `θ m ⊠ η n` at
  `m ⊠ n`. -/
  naturality {F F' : M ⟶ M'} {G G' : N ⟶ N'} (θ : F ⟶ F') (η : G ⟶ G') (m : M.carrier)
      (n : N.carrier) :
    ((balanced.functor.map θ).app G ≫ (balanced.functor.obj F').map η).1.app
          ((c.functor.functor.obj m).obj n) ≫ (iso F' G' m n).hom =
      (iso F G m n).hom ≫ (c'.functor.functor.map (θ.1.app m)).app _ ≫
        (c'.functor.functor.obj _).map (η.1.app n)
  /-- The balancing at `m ⊠ n`: the central object `z` leaves `F` by its lineator and moves across
  the product by the balancing of `c'`. -/
  balancing (F : M ⟶ M') (z : linearMonoidalCat k D.carrier) (G : N ⟶ N') (m : M.carrier)
      (n : N.carrier) :
    (balanced.balancing F z G).hom.1.app ((c.functor.functor.obj m).obj n) ≫
        (iso F (z ⊙ₗ G) m n).hom ≫ (c'.functor.functor.obj _).map (actLeftIso z G n).hom =
      (iso (F ⊙ᵣ z) G m n).hom ≫
        (c'.functor.functor.map ((actRightIso F z m).hom ≫
          δᵣ F.toFunctor m ((DrinfeldCenter.forget D.carrier).obj z))).app _ ≫
          (c'.functor.balancing _ ((DrinfeldCenter.forget D.carrier).obj z) _).hom

end Published.TensorCategory
