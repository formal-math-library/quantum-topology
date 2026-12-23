import Mathlib.CategoryTheory.Monoidal.CommMon_
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# The algebra of a boson

Let `X` be a boson of order two in a braided monoidal category with a biadditive tensor product: an
object with an isomorphism `ε : X ⊗ X ≅ 𝟙` whose braiding with itself is the identity.  The sum
`𝟙 ⊕ X` is then a commutative algebra, in which the unit object is the unit and the square of `X` is
the unit along `ε`.

## Main definition

* `Published5.bosonAlgebra X ε h`: the commutative algebra `𝟙 ⊕ X`.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj Limits

namespace Published5

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
variable [HasBinaryBiproducts C]

namespace BosonAlgebra

/-- Morphisms out of the value of an additive functor at a sum of two objects are determined on the
two summands. -/
theorem map_biprod_hom_ext {D E : Type*} [Category D] [Category E] [Preadditive D] [Preadditive E]
    (F : D ⥤ E) [F.Additive] {X Y : D} [HasBinaryBiproduct X Y] {Z : E} {f g : F.obj (X ⊞ Y) ⟶ Z}
    (h₁ : F.map biprod.inl ≫ f = F.map biprod.inl ≫ g)
    (h₂ : F.map biprod.inr ≫ f = F.map biprod.inr ≫ g) : f = g := by
  have h : ∀ u : F.obj (X ⊞ Y) ⟶ Z, u = F.map biprod.fst ≫ F.map biprod.inl ≫ u +
      F.map biprod.snd ≫ F.map biprod.inr ≫ u := fun u => by
    rw [← F.map_comp_assoc, ← F.map_comp_assoc, ← Preadditive.add_comp, ← F.map_add, biprod.total,
      F.map_id, Category.id_comp]
  rw [h f, h g, h₁, h₂]

/-- The multiplication of `𝟙 ⊕ X` in which `𝟙` acts on both summands as the unit object does, and
the product of `X` with itself is `ε : X ⊗ X ⟶ 𝟙`. -/
noncomputable def mul {X : C} (ε : X ⊗ X ⟶ 𝟙_ C) : (𝟙_ C ⊞ X) ⊗ (𝟙_ C ⊞ X) ⟶ 𝟙_ C ⊞ X :=
  (biprod.fst ⊗ₘ biprod.fst) ≫ (λ_ (𝟙_ C)).hom ≫ biprod.inl +
    (biprod.fst ⊗ₘ biprod.snd) ≫ (λ_ X).hom ≫ biprod.inr +
    (biprod.snd ⊗ₘ biprod.fst) ≫ (ρ_ X).hom ≫ biprod.inr +
    (biprod.snd ⊗ₘ biprod.snd) ≫ ε ≫ biprod.inl

variable {X : C} (ε : X ⊗ X ⟶ 𝟙_ C)

/-- The product of the summand `𝟙` with itself. -/
theorem inl_inl_mul : ((biprod.inl : 𝟙_ C ⟶ 𝟙_ C ⊞ X) ⊗ₘ biprod.inl) ≫ mul ε =
    (λ_ (𝟙_ C)).hom ≫ biprod.inl := by
  simp [mul, Preadditive.comp_add]

/-- The product of the summands `𝟙` and `X`. -/
theorem inl_inr_mul : ((biprod.inl : 𝟙_ C ⟶ 𝟙_ C ⊞ X) ⊗ₘ biprod.inr) ≫ mul ε =
    (λ_ X).hom ≫ biprod.inr := by
  simp [mul, Preadditive.comp_add]

/-- The product of the summands `X` and `𝟙`. -/
theorem inr_inl_mul : ((biprod.inr : X ⟶ 𝟙_ C ⊞ X) ⊗ₘ biprod.inl) ≫ mul ε =
    (ρ_ X).hom ≫ biprod.inr := by
  simp [mul, Preadditive.comp_add]

/-- The product of the summand `X` with itself. -/
theorem inr_inr_mul : ((biprod.inr : X ⟶ 𝟙_ C ⊞ X) ⊗ₘ biprod.inr) ≫ mul ε = ε ≫ biprod.inl := by
  simp [mul, Preadditive.comp_add]

/-- The inclusion of `𝟙` is a left unit. -/
theorem inl_whiskerRight_mul :
    (biprod.inl : 𝟙_ C ⟶ 𝟙_ C ⊞ X) ▷ (𝟙_ C ⊞ X) ≫ mul ε = (λ_ (𝟙_ C ⊞ X)).hom := by
  refine map_biprod_hom_ext (tensorLeft _) ?_ ?_ <;> dsimp only [curriedTensor_obj_map]
  · rw [← tensorHom_def'_assoc, inl_inl_mul, leftUnitor_naturality]
  · rw [← tensorHom_def'_assoc, inl_inr_mul, leftUnitor_naturality]

/-- The inclusion of `𝟙` is a right unit. -/
theorem whiskerLeft_inl_mul :
    (𝟙_ C ⊞ X) ◁ (biprod.inl : 𝟙_ C ⟶ 𝟙_ C ⊞ X) ≫ mul ε = (ρ_ (𝟙_ C ⊞ X)).hom := by
  refine map_biprod_hom_ext (tensorRight _) ?_ ?_ <;>
    dsimp only [Functor.flip_obj_map, curriedTensor_map_app]
  · rw [← tensorHom_def_assoc, inl_inl_mul, rightUnitor_naturality, unitors_equal]
  · rw [← tensorHom_def_assoc, inr_inl_mul, rightUnitor_naturality]

/-- The multiplication is associative if the two contractions of `X ⊗ X ⊗ X` agree. -/
theorem mul_assoc (hε : ε ▷ X ≫ (λ_ X).hom = (α_ X X X).hom ≫ X ◁ ε ≫ (ρ_ X).hom) :
    mul ε ▷ (𝟙_ C ⊞ X) ≫ mul ε = (α_ _ _ _).hom ≫ (𝟙_ C ⊞ X) ◁ mul ε ≫ mul ε := by
  obtain ⟨t, ht⟩ : ∃ t, (biprod.inr : X ⟶ 𝟙_ C ⊞ X) ▷ (𝟙_ C ⊞ X) ≫ mul ε = t := ⟨_, rfl⟩
  have h1 : X ◁ biprod.inl ≫ t = (ρ_ X).hom ≫ biprod.inr := by
    rw [← ht, ← tensorHom_def'_assoc, inr_inl_mul]
  have h2 : X ◁ biprod.inr ≫ t = ε ≫ biprod.inl := by
    rw [← ht, ← tensorHom_def'_assoc, inr_inr_mul]
  have h3 : (α_ X X (𝟙_ C ⊞ X)).hom ≫ X ◁ t ≫ t = ε ▷ (𝟙_ C ⊞ X) ≫ (λ_ (𝟙_ C ⊞ X)).hom := by
    refine map_biprod_hom_ext (tensorLeft _) ?_ ?_ <;> dsimp only [curriedTensor_obj_map]
    · rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, h1, whiskerLeft_comp_assoc,
        h2, whisker_exchange_assoc, leftUnitor_naturality, unitors_equal,
        rightUnitor_naturality_assoc, rightUnitor_tensor_hom_assoc]
    · rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, h2, whiskerLeft_comp_assoc,
        h1, whisker_exchange_assoc, leftUnitor_naturality, reassoc_of% hε]
  rw [← cancel_epi (α_ (𝟙_ C ⊞ X) (𝟙_ C ⊞ X) (𝟙_ C ⊞ X)).inv, Iso.inv_hom_id_assoc]
  refine map_biprod_hom_ext (tensorRight _) ?_ ?_ <;>
    dsimp only [Functor.flip_obj_map, curriedTensor_map_app]
  · rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, inl_whiskerRight_mul,
      ← whisker_exchange_assoc, inl_whiskerRight_mul, leftUnitor_naturality,
      leftUnitor_tensor_hom, Category.assoc]
  · rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, ht,
      ← whisker_exchange_assoc, ht]
    refine map_biprod_hom_ext (tensorRight _ ⋙ tensorLeft X) ?_ ?_ <;>
      dsimp only [Functor.comp_map, curriedTensor_obj_map, Functor.flip_obj_map,
        curriedTensor_map_app]
    · rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, h1,
        comp_whiskerRight_assoc, ht, ← whiskerLeft_comp_assoc, inl_whiskerRight_mul,
        triangle_assoc_comp_right_assoc]
    · rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, h2,
        comp_whiskerRight_assoc, inl_whiskerRight_mul, ← h3, ← whiskerLeft_comp_assoc, ht,
        Iso.inv_hom_id_assoc]

variable [BraidedCategory C]

omit [Preadditive C] [MonoidalPreadditive C] [HasBinaryBiproducts C] in
/-- If the braiding of `X` with itself is the identity, the two contractions of `X ⊗ X ⊗ X`
agree. -/
theorem contract_eq (h : (β_ X X).hom = 𝟙 (X ⊗ X)) :
    ε ▷ X ≫ (λ_ X).hom = (α_ X X X).hom ≫ X ◁ ε ≫ (ρ_ X).hom := by
  have h1 := BraidedCategory.braiding_naturality_left ε X
  rw [BraidedCategory.braiding_tensor_left_hom, h, braiding_tensorUnit_left] at h1
  simp only [whiskerLeft_id, id_whiskerRight, Category.id_comp, Iso.hom_inv_id_assoc] at h1
  rw [← reassoc_of% h1, Iso.inv_hom_id, Category.comp_id]

/-- If the braiding of `X` with itself is the identity, the multiplication is commutative. -/
theorem braiding_mul (h : (β_ X X).hom = 𝟙 (X ⊗ X)) :
    (β_ (𝟙_ C ⊞ X) (𝟙_ C ⊞ X)).hom ≫ mul ε = mul ε := by
  refine map_biprod_hom_ext (tensorRight _) ?_ ?_ <;>
    dsimp only [Functor.flip_obj_map, curriedTensor_map_app]
  · rw [BraidedCategory.braiding_naturality_left_assoc, whiskerLeft_inl_mul,
      inl_whiskerRight_mul, braiding_rightUnitor]
  · refine map_biprod_hom_ext (tensorLeft _) ?_ ?_ <;> dsimp only [curriedTensor_obj_map]
    · rw [← tensorHom_def'_assoc, ← tensorHom_def'_assoc,
        BraidedCategory.braiding_naturality_assoc, inl_inr_mul, inr_inl_mul,
        braiding_tensorUnit_right, Category.assoc, Iso.inv_hom_id_assoc]
    · rw [← tensorHom_def'_assoc, ← tensorHom_def'_assoc,
        BraidedCategory.braiding_naturality_assoc, h, Category.id_comp]

end BosonAlgebra

open BosonAlgebra in
/-- The commutative algebra `𝟙 ⊕ X` of a boson `X` of order two, an object of a braided monoidal
category with an isomorphism `ε : X ⊗ X ≅ 𝟙` whose braiding with itself is the identity.  Its unit
is the inclusion of `𝟙`, and `X` is multiplied with itself by `ε`.

See more: dno-structure-witt-group p.27
See more: dmno-witt-group-non p.8
Convention: `𝟙 ⊕ X` is the regular algebra of the subcategory `Rep(ℤ/2)` that the boson generates; the isomorphism `ε` is an argument. -/
noncomputable def bosonAlgebra [BraidedCategory C] (X : C) (ε : X ⊗ X ≅ 𝟙_ C)
    (h : (β_ X X).hom = 𝟙 (X ⊗ X)) : CommMon C :=
  letI : MonObj (𝟙_ C ⊞ X) :=
    { one := biprod.inl
      mul := mul ε.hom
      one_mul := inl_whiskerRight_mul _
      mul_one := whiskerLeft_inl_mul _
      mul_assoc := mul_assoc _ (contract_eq _ h) }
  { X := 𝟙_ C ⊞ X
    comm := ⟨braiding_mul _ h⟩ }

end Published5
