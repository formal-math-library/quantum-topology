/-
The cyclic isomorphism of the multiplicity spaces of a pivotal category.
-/
import Canon.Lemmas.Autonomous.ListTensor
import Canon.Lemmas.TensorCat.PivotalRotation
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The cyclic isomorphism of multiplicity spaces

The multiplicity space of a tuple `V₁, …, Vₙ` of objects of a monoidal category is the space of
morphisms from the unit object to `V₁ ⊗ ⋯ ⊗ Vₙ`. In a pivotal category the last strand of such a
morphism can be carried around to the front, which identifies the multiplicity space of
`V₁, …, Vₙ` with that of `Vₙ, V₁, …, Vₙ₋₁`.

* `TensorCat.cyclicIso k l V`: the cyclic isomorphism for the tuple `l ++ [V]`, as a linear
  equivalence.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory PivotalCategoryB Autonomous

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The cyclic isomorphism `z : ⟨V₁, …, Vₙ⟩ ≃ ⟨Vₙ, V₁, …, Vₙ₋₁⟩` of the multiplicity spaces of
a pivotal category `C` over a field `k`, where `⟨V₁, …, Vₙ⟩` is the space of morphisms from the
unit object to `V₁ ⊗ ⋯ ⊗ Vₙ`. For the tuple `l ++ [V]`, with `W` the tensor product of `l`, it
sends `φ : 𝟙 ⟶ W ⊗ V` to the composite `𝟙 ⟶ V ⊗ Vᘁ ⟶ V ⊗ ((W ⊗ V) ⊗ Vᘁ) ⟶ V ⊗ W` of the
coevaluation of `V`, the morphism `φ` between the two new strands, and the evaluation
`V ⊗ Vᘁ ⟶ 𝟙` of the pivotal structure (the pivotal isomorphism `V ≅ Vᘁᘁ` followed by the
evaluation of `Vᘁ`) on the last two strands: the last strand is carried around to the front.
The inverse carries `W` around to the front by the same formula.

See more: kirillov-balsam-turaev-viro-extended-tqft p.3
See more: kirillov-balsam-turaev-viro-extended-tqft p.3
Convention: the tensor product of a tuple is bracketed to the right and ends with the unit object, `V₁ ⊗ (V₂ ⊗ (⋯ ⊗ (Vₙ ⊗ 𝟙)))`; the suppressed associativity and unit isomorphisms are written out; the dual `X*` is Mathlib's right dual `Xᘁ`, with `𝟙 ⟶ X ⊗ Xᘁ` and `Xᘁ ⊗ X ⟶ 𝟙`. -/
def cyclicIso (l : List C) (V : C) :
    (𝟙_ C ⟶ listObj id (l ++ [V])) ≃ₗ[k] (𝟙_ C ⟶ listObj id (V :: l)) where
  toFun φ := η_ V (Vᘁ : C) ≫ V ◁ ((λ_ (Vᘁ : C)).inv ≫
    (φ ≫ (appIso id l [V]).hom ≫ listObj id l ◁ (ρ_ V).hom) ▷ (Vᘁ : C) ≫
    (α_ (listObj id l) V (Vᘁ : C)).hom ≫
    listObj id l ◁ ((pivotalIso V).hom ▷ (Vᘁ : C) ≫ ε_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C)) ≫
    (ρ_ (listObj id l)).hom)
  map_add' φ ψ := by
    simp only [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp,
      Preadditive.comp_add, MonoidalPreadditive.whiskerLeft_add]
  map_smul' a φ := by
    simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
      MonoidalLinear.whiskerLeft_smul, RingHom.id_apply]
  invFun ψ := (η_ (listObj id l) ((listObj id l)ᘁ : C) ≫ listObj id l ◁
    ((λ_ ((listObj id l)ᘁ : C)).inv ≫ ψ ▷ ((listObj id l)ᘁ : C) ≫
    (α_ V (listObj id l) ((listObj id l)ᘁ : C)).hom ≫
    V ◁ ((pivotalIso (listObj id l)).hom ▷ ((listObj id l)ᘁ : C) ≫
      ε_ ((listObj id l)ᘁ : C) (((listObj id l)ᘁ : C)ᘁ : C)) ≫
    (ρ_ V).hom)) ≫ listObj id l ◁ (ρ_ V).inv ≫ (appIso id l [V]).inv
  left_inv φ := by
    change rotateLast V (listObj id l) (rotateLast (listObj id l) V
      (φ ≫ (appIso id l [V]).hom ≫ listObj id l ◁ (ρ_ V).hom)) ≫
        listObj id l ◁ (ρ_ V).inv ≫ (appIso id l [V]).inv = φ
    rw [rotateLast_rotateLast, Category.assoc, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id, Category.comp_id]
  right_inv ψ := by
    change rotateLast (listObj id l) V ((rotateLast V (listObj id l) ψ ≫
      listObj id l ◁ (ρ_ V).inv ≫ (appIso id l [V]).inv) ≫
        (appIso id l [V]).hom ≫ listObj id l ◁ (ρ_ V).hom) = ψ
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
      Category.comp_id, rotateLast_rotateLast]

end TensorCat
