/-
The monoidal categories of bimodule endofunctors of a finite bimodule category.
-/
import Canon.Lemmas.CategoryTheory.Monoidal.OppositeLinear
import Canon.TensorCat.LinearMonoidalCat
import Canon.TensorCat.TC.Bicategory
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Opposite

/-!
# The monoidal category of bimodule endofunctors

For finite tensor categories `C` and `D` and a finite `C`–`D`-bimodule category `M`, the
bimodule endofunctors of `M` form a linear monoidal category, in two ways:

* `TensorCat.FinBimodCat.oppositeEndCat M`: with `F ⊗ G = G ∘ F`. It is Mathlib's monoidal
  category of endomorphisms of `M` in the bicategory of finite bimodule categories
  (`TensorCat.FinBimodCat.bicategory`).
* `TensorCat.FinBimodCat.endCat M`: with `F ⊗ G = F ∘ G`, its monoidal opposite.

Morphisms of bimodule functors are added and multiplied by scalars objectwise.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

namespace FinBimodCat

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} {M N : FinBimodCat k C D}

/-- The left action by a fixed object is additive on morphisms. -/
instance additive_actionLeft (c : C.carrier) : (actionLeft M.carrier c).Additive :=
  (M.leftAction_bilinear.1 c).1

/-- The left action by a fixed object is `k`-linear on morphisms. -/
instance linear_actionLeft (c : C.carrier) : (actionLeft M.carrier c).Linear k :=
  (M.leftAction_bilinear.1 c).2.1

/-- The right action by a fixed object is additive on morphisms. -/
instance additive_actionRight (d : D.carrier) : (actionRight M.carrier d).Additive :=
  (M.rightAction_bilinear.1 d).1

/-- The right action by a fixed object is `k`-linear on morphisms. -/
instance linear_actionRight (d : D.carrier) : (actionRight M.carrier d).Linear k :=
  (M.rightAction_bilinear.1 d).2.1

theorem isBimoduleTransformation_zero (F G : M ⟶ N) :
    IsBimoduleTransformation C.carrier D.carrier (0 : F.toFunctor ⟶ G.toFunctor) :=
  ⟨fun c _ =>
    ((congrArg _ ((actionLeft N.carrier c).map_zero _ _)).trans Limits.comp_zero).trans
      Limits.zero_comp.symm,
    fun _ d =>
    ((congrArg _ ((actionRight N.carrier d).map_zero _ _)).trans Limits.comp_zero).trans
      Limits.zero_comp.symm⟩

theorem isBimoduleTransformation_add {F G : M ⟶ N} (η θ : F ⟶ G) :
    IsBimoduleTransformation C.carrier D.carrier (η.1 + θ.1) :=
  ⟨fun c m =>
    (((congrArg _ (actionLeft N.carrier c).map_add).trans (Preadditive.comp_add ..)).trans
      (congrArg₂ (· + ·) (η.2.1 c m) (θ.2.1 c m))).trans (Preadditive.add_comp ..).symm,
    fun m d =>
    (((congrArg _ (actionRight N.carrier d).map_add).trans (Preadditive.comp_add ..)).trans
      (congrArg₂ (· + ·) (η.2.2 m d) (θ.2.2 m d))).trans (Preadditive.add_comp ..).symm⟩

theorem isBimoduleTransformation_neg {F G : M ⟶ N} (η : F ⟶ G) :
    IsBimoduleTransformation C.carrier D.carrier (-η.1) :=
  ⟨fun c m =>
    (((congrArg _ (actionLeft N.carrier c).map_neg).trans (Preadditive.comp_neg ..)).trans
      (congrArg Neg.neg (η.2.1 c m))).trans (Preadditive.neg_comp ..).symm,
    fun m d =>
    (((congrArg _ (actionRight N.carrier d).map_neg).trans (Preadditive.comp_neg ..)).trans
      (congrArg Neg.neg (η.2.2 m d))).trans (Preadditive.neg_comp ..).symm⟩

theorem isBimoduleTransformation_smul {F G : M ⟶ N} (r : k) (η : F ⟶ G) :
    IsBimoduleTransformation C.carrier D.carrier (r • η.1) :=
  ⟨fun c m =>
    (((congrArg _ ((actionLeft N.carrier c).map_smul r _)).trans (Linear.comp_smul ..)).trans
      (congrArg (r • ·) (η.2.1 c m))).trans (Linear.smul_comp ..).symm,
    fun m d =>
    (((congrArg _ ((actionRight N.carrier d).map_smul r _)).trans (Linear.comp_smul ..)).trans
      (congrArg (r • ·) (η.2.2 m d))).trans (Linear.smul_comp ..).symm⟩

/-- Morphisms of bimodule functors are added objectwise. -/
instance instPreadditiveHom : Preadditive (M ⟶ N) where
  homGroup F G :=
    letI : Zero (F ⟶ G) := ⟨⟨0, isBimoduleTransformation_zero F G⟩⟩
    letI : Add (F ⟶ G) := ⟨fun η θ => ⟨_, isBimoduleTransformation_add η θ⟩⟩
    letI : Neg (F ⟶ G) := ⟨fun η => ⟨_, isBimoduleTransformation_neg η⟩⟩
    { add_assoc := fun _ _ _ => Subtype.ext (add_assoc _ _ _)
      zero_add := fun _ => Subtype.ext (zero_add _)
      add_zero := fun _ => Subtype.ext (add_zero _)
      nsmul := nsmulRec
      zsmul := zsmulRec
      neg_add_cancel := fun _ => Subtype.ext (neg_add_cancel _)
      add_comm := fun _ _ => Subtype.ext (add_comm _ _) }
  add_comp _ _ _ _ _ _ := Subtype.ext (Preadditive.add_comp ..)
  comp_add _ _ _ _ _ _ := Subtype.ext (Preadditive.comp_add ..)

/-- Morphisms of bimodule functors are multiplied by scalars objectwise. -/
instance instLinearHom : Linear k (M ⟶ N) where
  homModule F G :=
    letI : SMul k (F ⟶ G) := ⟨fun r η => ⟨_, isBimoduleTransformation_smul r η⟩⟩
    { one_smul := fun _ => Subtype.ext (one_smul _ _)
      mul_smul := fun _ _ _ => Subtype.ext (mul_smul _ _ _)
      smul_zero := fun _ => Subtype.ext (smul_zero _)
      smul_add := fun _ _ _ => Subtype.ext (smul_add _ _ _)
      add_smul := fun _ _ _ => Subtype.ext (add_smul _ _ _)
      zero_smul := fun _ => Subtype.ext (zero_smul _ _) }
  smul_comp _ _ _ _ _ _ := Subtype.ext (Linear.smul_comp ..)
  comp_smul _ _ _ _ _ _ := Subtype.ext (Linear.comp_smul ..)

@[simp]
theorem zero₂_val_app (F G : M ⟶ N) (m : M.carrier) : (0 : F ⟶ G).1.app m = 0 :=
  rfl

@[simp]
theorem add₂_val_app {F G : M ⟶ N} (η θ : F ⟶ G) (m : M.carrier) :
    (η + θ).1.app m = η.1.app m + θ.1.app m :=
  rfl

@[simp]
theorem smul₂_val_app {F G : M ⟶ N} (r : k) (η : F ⟶ G) (m : M.carrier) :
    (r • η).1.app m = r • η.1.app m :=
  rfl

variable (M)

/-- The linear monoidal category of bimodule endofunctors of a finite bimodule category `M`
with `F ⊗ G = G ∘ F` (first `F`, then `G`): its objects are the right exact linear bimodule
functors `M ⟶ M`, its morphisms the bimodule transformations, added and multiplied by scalars
objectwise, and its monoidal structure is that of the endomorphisms of `M` in
`TensorCat.FinBimodCat.bicategory`, with the identity functor as unit.

See more: ostrik-module-categories-over p.4
Convention: the tensor product is composition in diagrammatic order; with `F ⊗ G = F ∘ G` the category is `TensorCat.FinBimodCat.endCat M`. The bimodule category is finite abelian over finite tensor categories, and bimodule functors are right exact linear, which for semisimple `M` is every linear one. -/
def oppositeEndCat : LinearMonoidalCat k :=
  have hp : MonoidalPreadditive (EndMonoidal M) :=
    { whiskerLeft_zero := fun {F _ _} => BimoduleFunctor.hom_ext (by ext m; rfl)
      zero_whiskerRight := fun {F _ _} => BimoduleFunctor.hom_ext (by
        ext m
        exact (haveI := F.isRightExactLinear.1; F.toFunctor.map_zero _ _))
      whiskerLeft_add := fun {F _ _} _ _ => BimoduleFunctor.hom_ext (by ext m; rfl)
      add_whiskerRight := fun {F _ _} _ _ => BimoduleFunctor.hom_ext (by
        ext m
        exact (haveI := F.isRightExactLinear.1; F.toFunctor.map_add)) }
  { carrier := EndMonoidal M
    monoidalPreadditiveB := hp
    monoidalLinear :=
      { whiskerLeft_smul := fun F {_ _} r _ => BimoduleFunctor.hom_ext (by ext m; rfl)
        smul_whiskerRight := fun r {_ _} _ F => BimoduleFunctor.hom_ext (by
          ext m
          exact (haveI := F.isRightExactLinear.1; haveI := F.isRightExactLinear.2.1
                 F.toFunctor.map_smul r _)) } }

/-- The linear monoidal category `Fun_{C|D}(M, M)` of bimodule endofunctors of a finite
bimodule category `M`, with `F ⊗ G = F ∘ G` (first `G`, then `F`) and the identity functor as
unit: the monoidal opposite of `TensorCat.FinBimodCat.oppositeEndCat M`, with the same objects,
morphisms, sums and scalar multiples.

See more: kong-zheng-center-functor-fully p.19
Convention: the bimodule category is finite abelian over finite tensor categories, and bimodule functors are right exact linear, which for semisimple `M` is every linear one. -/
def endCat : LinearMonoidalCat k where
  carrier := M.oppositeEndCat.carrierᴹᵒᵖ
  preadditive := Preadditive.monoidalOpposite
  linear := Linear.monoidalOpposite k
  monoidalPreadditiveB := MonoidalPreadditive.monoidalOpposite
  monoidalLinear := MonoidalLinear.monoidalOpposite k

/-- The functor that reads an object of `oppositeEndCat M` as the bimodule functor that it is. -/
def oppositeEndCat.toHom : M.oppositeEndCat ⥤ (M ⟶ M) where
  obj F := F
  map η := η

/-- The functor that reads an object of `endCat M` as the bimodule functor that it is. -/
def endCat.toHom : M.endCat ⥤ (M ⟶ M) where
  obj F := F.unmop
  map η := η.unmop

end FinBimodCat

end TensorCat
