/-
The unit constraints of the Deligne tensor product of tensor categories.
-/
import Canon.CategoryTheory.Monoidal.StrongMonoidalFunctor
import Canon.Published.TensorCategory.VectBimodule

/-!
# Finite-dimensional vector spaces as the unit of the Deligne tensor product

The category `Vect` of finite-dimensional vector spaces is the unit of the Deligne tensor product: a
finite tensor category `C` is both `Vect ⊠ C` and `C ⊠ Vect`. The functor that exhibits it as
`Vect ⊠ C` sends the pair of `V` and `X` to `V ⊙ X`, where `⊙` is the canonical action of `Vect` on
`C`. It is monoidal, by the isomorphisms `(V ⊙ X) ⊗ (W ⊙ Y) ≅ (V ⊗ W) ⊙ (X ⊗ Y)`.

## Main definitions

* `Published.TensorCategory.vectProduct k C`: the monoidal functor from `Vect × C` to `C` that exhibits
  `C` as `Vect ⊠ C`.
* `Published.TensorCategory.productVect k C`: the monoidal functor from `C × Vect` to `C` that exhibits
  `C` as `C ⊠ Vect`.
-/

noncomputable section

namespace Published.TensorCategory

open CategoryTheory Limits MonoidalCategory Module TensorProduct

universe w

section Tensor

variable {k : Type w} [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [HasFiniteBiproducts C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The isomorphism `(V ⊗ W) ⊙ (X ⊗ Y) ≅ (V ⊙ X) ⊗ (W ⊙ Y)`, which takes `(v ⊗ w) ⊙ (X ⊗ Y)` to the
tensor product of `v ⊙ X` and `w ⊙ Y`. -/
def copowerTensor (V W : FGModuleCat.{w} k) (X Y : C) :
    copower (V ⊗ W) (X ⊗ Y) ≅ copower V X ⊗ copower W Y :=
  copowerAssocLeft V W (X ⊗ Y) ≪≫
    { hom := copowerMap (𝟙 V) (copowerComparison (tensorLeft X) W Y).hom
      inv := copowerMap (𝟙 V) (copowerComparison (tensorLeft X) W Y).inv
      hom_inv_id := by rw [← copowerMap_comp, Category.id_comp, Iso.hom_inv_id, copowerMap_id]
      inv_hom_id := by rw [← copowerMap_comp, Category.id_comp, Iso.inv_hom_id, copowerMap_id] } ≪≫
    copowerComparison (tensorRight (copower W Y)) V X

@[reassoc (attr := simp)]
theorem copowerι_tensor_hom (V W : FGModuleCat.{w} k) (X Y : C) (v : V) (w : W) :
    copowerι (V ⊗ W) (X ⊗ Y) (v ⊗ₜ[k] w) ≫ (copowerTensor V W X Y).hom =
      copowerι V X v ⊗ₘ copowerι W Y w := by
  have h₁ : copowerι W (X ⊗ Y) w ≫ (copowerComparison (tensorLeft X) W Y).hom =
      X ◁ copowerι W Y w := copowerι_comparison_hom (tensorLeft X) W Y w
  have h₂ : copowerι V (X ⊗ copower W Y) v ≫
      (copowerComparison (tensorRight (copower W Y)) V X).hom = copowerι V X v ▷ copower W Y :=
    copowerι_comparison_hom (tensorRight (copower W Y)) V X v
  simp only [copowerTensor, Iso.trans_hom, copowerι_assocLeft_hom_assoc]
  rw [copowerι_map_assoc]
  change copowerι W (X ⊗ Y) w ≫ (copowerComparison (tensorLeft X) W Y).hom ≫
    copowerι V (X ⊗ copower W Y) v ≫ (copowerComparison (tensorRight (copower W Y)) V X).hom = _
  rw [reassoc_of% h₁, h₂, tensorHom_def']

theorem copowerTensor_naturality_left {V V' : FGModuleCat.{w} k} (W : FGModuleCat.{w} k) {X X' : C}
    (Y : C) (a : V ⟶ V') (f : X ⟶ X') :
    (copowerTensor V W X Y).hom ≫ copowerMap a f ▷ copower W Y =
      copowerMap (a ▷ W) (f ▷ Y) ≫ (copowerTensor V' W X' Y).hom :=
  copower_hom_ext₂ fun v w => by
    have h : copowerι (V' ⊗ W) (X' ⊗ Y) ((a ▷ W).hom.hom (v ⊗ₜ[k] w)) ≫
        (copowerTensor V' W X' Y).hom = copowerι V' X' (a.hom.hom v) ⊗ₘ copowerι W Y w :=
      copowerι_tensor_hom V' W X' Y (a.hom.hom v) w
    rw [copowerι_tensor_hom_assoc, copowerι_map_assoc, h, ← tensorHom_id, ← tensorHom_id,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, copowerι_map, Category.id_comp,
      Category.comp_id]

theorem copowerTensor_naturality_right (V : FGModuleCat.{w} k) {W W' : FGModuleCat.{w} k} (X : C)
    {Y Y' : C} (b : W ⟶ W') (g : Y ⟶ Y') :
    (copowerTensor V W X Y).hom ≫ copower V X ◁ copowerMap b g =
      copowerMap (V ◁ b) (X ◁ g) ≫ (copowerTensor V W' X Y').hom :=
  copower_hom_ext₂ fun v w => by
    have h : copowerι (V ⊗ W') (X ⊗ Y') ((V ◁ b).hom.hom (v ⊗ₜ[k] w)) ≫
        (copowerTensor V W' X Y').hom = copowerι V X v ⊗ₘ copowerι W' Y' (b.hom.hom w) :=
      copowerι_tensor_hom V W' X Y' v (b.hom.hom w)
    rw [copowerι_tensor_hom_assoc, copowerι_map_assoc, h, ← id_tensorHom, ← id_tensorHom,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, copowerι_map, Category.id_comp,
      Category.comp_id]

theorem copowerTensor_associativity (U V W : FGModuleCat.{w} k) (X Y Z : C) :
    (copowerTensor (U ⊗ V) W (X ⊗ Y) Z).hom ≫ (copowerTensor U V X Y).hom ▷ copower W Z ≫
        (α_ (copower U X) (copower V Y) (copower W Z)).hom =
      copowerMap (α_ U V W).hom (α_ X Y Z).hom ≫ (copowerTensor U (V ⊗ W) X (Y ⊗ Z)).hom ≫
        copower U X ◁ (copowerTensor V W Y Z).hom :=
  copower_hom_ext₃ fun u v w => by
    have h₁ : copowerι (U ⊗ V) (X ⊗ Y) (u ⊗ₜ[k] v) ≫ (copowerTensor U V X Y).hom =
        copowerι U X u ⊗ₘ copowerι V Y v := copowerι_tensor_hom U V X Y u v
    have h₂ : copowerι (V ⊗ W) (Y ⊗ Z) (v ⊗ₜ[k] w) ≫ (copowerTensor V W Y Z).hom =
        copowerι V Y v ⊗ₘ copowerι W Z w := copowerι_tensor_hom V W Y Z v w
    rw [copowerι_tensor_hom_assoc, copowerι_map_assoc, associator_hom_tmul,
      copowerι_tensor_hom_assoc, ← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom, Category.comp_id, Category.comp_id, h₁, h₂, associator_naturality]

theorem copowerTensor_left_unitality (V : FGModuleCat.{w} k) (X : C) :
    (λ_ (copower V X)).inv = copowerMap (λ_ V).inv (λ_ X).inv ≫
      (copowerTensor (𝟙_ _) V (𝟙_ C) X).hom ≫ (copowerUnit (k := k) (𝟙_ C)).hom ▷ copower V X :=
  copower_hom_ext fun v => by
    have h : (λ_ V).inv.hom.hom v = (1 : k) ⊗ₜ[k] v := rfl
    have h' := copowerι_tensor_hom (𝟙_ (FGModuleCat.{w} k)) V (𝟙_ C) X (1 : k) v
    rw [copowerι_map_assoc, h, reassoc_of% h', ← tensorHom_id, tensorHom_comp_tensorHom,
      copowerι_unit_hom, one_smul, Category.comp_id, id_tensorHom, leftUnitor_inv_naturality]

theorem copowerTensor_right_unitality (V : FGModuleCat.{w} k) (X : C) :
    (ρ_ (copower V X)).inv = copowerMap (ρ_ V).inv (ρ_ X).inv ≫
      (copowerTensor V (𝟙_ _) X (𝟙_ C)).hom ≫ copower V X ◁ (copowerUnit (k := k) (𝟙_ C)).hom :=
  copower_hom_ext fun v => by
    have h : (ρ_ V).inv.hom.hom v = v ⊗ₜ[k] (1 : k) := rfl
    have h' := copowerι_tensor_hom V (𝟙_ (FGModuleCat.{w} k)) X (𝟙_ C) v (1 : k)
    rw [copowerι_map_assoc, h, reassoc_of% h', ← id_tensorHom, tensorHom_comp_tensorHom,
      copowerι_unit_hom, one_smul, Category.comp_id, tensorHom_id, rightUnitor_inv_naturality]

end Tensor

open scoped MonoidalLeftAction MonoidalRightAction

variable (k : Type w) [Field k] (C : Type*) [Category* C] [Preadditive C] [Linear k C]
  [HasFiniteBiproducts C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- **A tensor category as its Deligne tensor product with vector spaces**, `C = Vect ⊠ C`: the
monoidal functor from `Vect × C` to `C` that sends the pair of a finite-dimensional vector space `V`
and an object `X` to `V ⊙ X`, a direct sum of copies of `X`, one for each vector of a basis of `V`. The
isomorphism `(V ⊙ X) ⊗ (W ⊙ Y) ≅ (V ⊗ W) ⊙ (X ⊗ Y)` takes the tensor product of `v ⊙ X` and `w ⊙ Y` to
`(v ⊗ w) ⊙ (X ⊗ Y)`. For a finite tensor category `C` this functor is universal among the functors out
of `Vect × C` that are linear and right exact in each variable, so that `V ⊙ X` is `V ⊠ X`.

See more: standard textbooks
Convention: the functor is defined for every linear monoidal category with finite direct sums, on pairs of objects. -/
def vectProduct : StrongMonoidalFunctor (FGModuleCat.{w} k × C) C :=
  letI := vectLeftAction k C
  { obj p := p.1 ⊙ₗ p.2
    map f := f.1 ⊙ₗₘ f.2
    map_id p := copowerMap_id p.1 p.2
    map_comp f g := copowerMap_comp f.1 g.1 f.2 g.2
    core := .mk' (λₗ (𝟙_ C)).symm (fun p q => (copowerTensor p.1 q.1 p.2 q.2).symm)
      (fun f q => copowerTensor_naturality_left q.1 q.2 f.1 f.2)
      (fun p f => copowerTensor_naturality_right p.1 p.2 f.1 f.2)
      (fun p q r => copowerTensor_associativity p.1 q.1 r.1 p.2 q.2 r.2)
      (fun p => copowerTensor_left_unitality p.1 p.2)
      (fun p => copowerTensor_right_unitality p.1 p.2) }

/-- **A tensor category as its Deligne tensor product with vector spaces**, `C = C ⊠ Vect`: the
monoidal functor from `C × Vect` to `C` that sends the pair of an object `X` and a finite-dimensional
vector space `V` to `V ⊙ X`, a direct sum of copies of `X`, one for each vector of a basis of `V`. The
isomorphism `(V ⊙ X) ⊗ (W ⊙ Y) ≅ (V ⊗ W) ⊙ (X ⊗ Y)` takes the tensor product of `v ⊙ X` and `w ⊙ Y` to
`(v ⊗ w) ⊙ (X ⊗ Y)`. For a finite tensor category `C` this functor is universal among the functors out
of `C × Vect` that are linear and right exact in each variable, so that `V ⊙ X` is `X ⊠ V`.

See more: standard textbooks
Convention: the functor is defined for every linear monoidal category with finite direct sums, on pairs of objects. -/
def productVect : StrongMonoidalFunctor (C × FGModuleCat.{w} k) C :=
  letI := vectRightAction k C
  { obj p := p.1 ⊙ᵣ p.2
    map f := f.1 ⊙ᵣₘ f.2
    map_id p := copowerMap_id p.2 p.1
    map_comp f g := copowerMap_comp f.2 g.2 f.1 g.1
    core := .mk' (ρᵣ (𝟙_ C)).symm (fun p q => (copowerTensor p.2 q.2 p.1 q.1).symm)
      (fun f q => copowerTensor_naturality_left q.2 q.1 f.2 f.1)
      (fun p f => copowerTensor_naturality_right p.2 p.1 f.2 f.1)
      (fun p q r => copowerTensor_associativity p.2 q.2 r.2 p.1 q.1 r.1)
      (fun p => copowerTensor_left_unitality p.2 p.1)
      (fun p => copowerTensor_right_unitality p.2 p.1) }

end Published.TensorCategory
