import Canon.CategoryTheory.Linear.LinearCategory
import Canon.Lemmas.CategoryTheory.PiTensorComp
import Canon.Published5.StringNet.CircleCat

/-!
# The category of boundary values on several circles

## Main definitions

* `Published5.StringNet.CirclesCat`: the category, whose morphisms are the string nets on a disjoint
  union of annuli.
* `Published5.StringNet.CirclesCat.obj`, `Published5.StringNet.CirclesCat.homMk`: boundary values
  and graphs as its objects and morphisms.
-/

open CategoryTheory MonoidalCategory TensorCat PiTensorProduct
open scoped TensorProduct

universe w v u

namespace Published5.StringNet

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsFusion k C] (A : Type)

/-- The linear category `Ĉ(S)` of boundary values on a disjoint union `S` of finitely many circles
`a : A`, with colours in a pivotal fusion category. A boundary value on `S` is one on each circle.
The morphisms are the string nets on the disjoint union `S × I` of annuli, which are the tensor
product of the string nets on each annulus, and they are composed by stacking annuli.

See more: kirillov-string-net-turaev-viro p.16
See more: kirillov-string-net-turaev-viro p.17
Convention: for closed `S` with parametrised circles, as boundaries of surfaces; the string nets on a disjoint union are taken as the tensor product (p. 7). -/
noncomputable def CirclesCat : LinearCategory.{w, max w v u, u} k :=
  letI : Category (A → CircleValue C) :=
    { Hom V W := ⨂[k] a, (CircleCat.obj k (V a) ⟶ CircleCat.obj k (W a))
      id V := tprod k fun a => 𝟙 (CircleCat.obj k (V a))
      comp f g := map₂ (fun _ => Linear.comp _ _ _) f g
      id_comp := Linear.map₂_id_comp
      comp_id := Linear.map₂_comp_id
      assoc := Linear.map₂_assoc }
  letI : Preadditive (A → CircleValue C) :=
    { homGroup _ _ := PiTensorProduct.instAddCommGroup
      add_comp _ _ _ f g h := (map₂ fun _ => Linear.comp _ _ _).map_add₂ f g h
      comp_add _ _ _ f g h := (map₂ (fun _ => Linear.comp _ _ _) f).map_add g h }
  letI : Linear k (A → CircleValue C) :=
    { homModule _ _ := PiTensorProduct.instModule
      smul_comp _ _ _ r f g := (map₂ fun _ => Linear.comp _ _ _).map_smul₂ r f g
      comp_smul _ _ _ f r g := (map₂ (fun _ => Linear.comp _ _ _) f).map_smul r g }
  ⟨A → CircleValue C⟩

variable {C A}

/-- A boundary value as an object of the category. -/
def CirclesCat.obj (V : A → CircleValue C) : CirclesCat k C A :=
  V

/-- The class of a graph on the disjoint union of the annuli as a morphism. -/
noncomputable def CirclesCat.homMk {V W : A → CircleValue C} (F : ∀ a, AnnulusGraph (V a) (W a)) :
    CirclesCat.obj k V ⟶ CirclesCat.obj k W :=
  tprod k fun a => CircleCat.homMk k (F a)

end Published5.StringNet
