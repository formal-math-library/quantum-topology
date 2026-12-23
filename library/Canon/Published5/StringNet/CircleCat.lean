import Canon.Lemmas.Published5.StringNet.StackLaws
import Mathlib.CategoryTheory.Category.Cat

/-!
# The category of boundary values on the circle

The boundary values on the circle are the objects of a category, whose morphisms are the string nets
on the annulus.

## Main definitions

* `Published5.StringNet.CircleCat`: this category.
* `Published5.StringNet.CircleCat.obj`, `Published5.StringNet.CircleCat.homMk`: boundary values and
  graphs as its objects and morphisms.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w v u

namespace Published5.StringNet

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsFusion k C]

/-- The category `Ĉ(S¹)` of boundary values on the circle, with colours in a pivotal fusion
category. The morphisms from `V` to `W` are the string nets on the annulus with the boundary value
`V*` on the upper and `W` on the lower circle, and they are composed by stacking annuli.

See more: kirillov-string-net-turaev-viro p.16
See more: kirillov-string-net-turaev-viro p.17 -/
noncomputable def CircleCat : Cat.{max w v u, u} :=
  have hC := isUnitCentral_of_isFusion k C
  @Cat.of (CircleValue C)
    { Hom := AnnulusSpace k
      id := fun V => SpaceWithLegs.mk k (identityGraph V)
      comp := fun f g => stackSpace k f g
      id_comp := mk_identityGraph_stackSpace k hC
      comp_id := stackSpace_mk_identityGraph k hC
      assoc := stackSpace_assoc k hC }

variable {C}

/-- A boundary value as an object of the category. -/
def CircleCat.obj (V : CircleValue C) : CircleCat k C :=
  V

/-- The class of a graph on the annulus as a morphism. -/
noncomputable def CircleCat.homMk {V W : CircleValue C} (G : AnnulusGraph V W) :
    CircleCat.obj k V ⟶ CircleCat.obj k W :=
  SpaceWithLegs.mk k G

/-- Composition is bilinear. -/
theorem CircleCat.exists_bilinear (V W X : CircleCat k C) :
    ∃ B : AnnulusSpace k V W →ₗ[k] AnnulusSpace k W X →ₗ[k] AnnulusSpace k V X,
      ∀ f g, B f g = CategoryStruct.comp (X := V) (Y := W) (Z := X) f g :=
  ⟨stackSpace k, fun _ _ => rfl⟩

noncomputable instance : Preadditive (CircleCat k C) where
  homGroup V W := Submodule.Quotient.addCommGroup (M := GraphWithLegs _ _ (annulusValue V W) →₀ k) _
  add_comp V W X f g h := by
    obtain ⟨B, hB⟩ := CircleCat.exists_bilinear k V W X
    exact (hB _ _).symm.trans ((B.map_add₂ f g h).trans (congrArg₂ _ (hB f h) (hB g h)))
  comp_add V W X f g h := by
    obtain ⟨B, hB⟩ := CircleCat.exists_bilinear k V W X
    exact (hB _ _).symm.trans (((B f).map_add g h).trans (congrArg₂ _ (hB f g) (hB f h)))

noncomputable instance : Linear k (CircleCat k C) where
  homModule V W := Submodule.Quotient.module (M := GraphWithLegs _ _ (annulusValue V W) →₀ k) _
  smul_comp V W X r f g := by
    obtain ⟨B, hB⟩ := CircleCat.exists_bilinear k V W X
    exact (hB _ _).symm.trans ((B.map_smul₂ r f g).trans (congrArg (r • ·) (hB f g)))
  comp_smul V W X f r g := by
    obtain ⟨B, hB⟩ := CircleCat.exists_bilinear k V W X
    exact (hB _ _).symm.trans (((B f).map_smul r g).trans (congrArg (r • ·) (hB f g)))

end Published5.StringNet
