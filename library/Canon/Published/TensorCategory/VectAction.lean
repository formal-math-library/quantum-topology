/-
The action of finite-dimensional vector spaces on a linear category with finite direct sums.
-/
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# The action of finite-dimensional vector spaces on a linear category

A `k`-linear category with finite direct sums is in an essentially unique way a module category over
the monoidal category `Vect` of finite-dimensional vector spaces over `k`, on the left and on the
right. The object `V ⊙ X` is a direct sum of copies of `X`, one for each vector of a basis of `V`.
A vector `v` of `V` gives a morphism `v ⊙ X : X ⟶ V ⊙ X`, linear in `v`, and these morphisms are
universal: a morphism `V ⊙ X ⟶ Y` is the same as a linear map from `V` to the space of morphisms
`X ⟶ Y`.

## Main definitions

* `Published.TensorCategory.vectLeftAction k C`: the left module category structure.
* `Published.TensorCategory.vectRightAction k C`: the right module category structure.
-/

noncomputable section

namespace Published.TensorCategory

open CategoryTheory Limits MonoidalCategory Module TensorProduct

universe w

section Copower

variable {k : Type w} [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [HasFiniteBiproducts C]

/-- The object `V ⊙ X`: a direct sum of copies of `X`, one for each vector of a basis of `V`. -/
def copower (V : FGModuleCat.{w} k) (X : C) : C :=
  ⨁ fun _ : Fin (finrank k V) => X

/-- The morphism `v ⊙ X : X ⟶ V ⊙ X` given by a vector `v` of `V`. It is linear in `v`, and a vector
of the basis gives the inclusion of its copy of `X`. -/
def copowerι (V : FGModuleCat.{w} k) (X : C) : V →ₗ[k] (X ⟶ copower V X) :=
  (finBasis k V).constr k fun i => biproduct.ι (fun _ => X) i

theorem copowerι_basis (V : FGModuleCat.{w} k) (X : C) (i : Fin (finrank k V)) :
    copowerι V X (finBasis k V i) = biproduct.ι (fun _ => X) i :=
  (finBasis k V).constr_basis k _ i

/-- The universal property of `V ⊙ X`: a linear map `φ` from `V` to the morphisms `X ⟶ Y` gives the
morphism `V ⊙ X ⟶ Y` whose composite with `v ⊙ X` is `φ v`, for every vector `v`. -/
def copowerDesc {V : FGModuleCat.{w} k} {X Y : C} :
    (V →ₗ[k] (X ⟶ Y)) ≃ₗ[k] (copower V X ⟶ Y) :=
  .symm
  { toFun f := Linear.rightComp k X f ∘ₗ copowerι V X
    invFun φ := biproduct.desc fun i => φ (finBasis k V i)
    map_add' f g := LinearMap.ext fun v => Preadditive.comp_add _ _ _ _ _ _
    map_smul' c f := LinearMap.ext fun v => Linear.comp_smul _ _ _ _ _ _
    left_inv f := biproduct.hom_ext' _ _ fun i => by
      rw [biproduct.ι_desc, LinearMap.comp_apply, copowerι_basis]
      rfl
    right_inv φ := (finBasis k V).ext fun i => by
      rw [LinearMap.comp_apply, copowerι_basis]
      exact biproduct.ι_desc _ i }

@[reassoc (attr := simp)]
theorem copowerι_desc {V : FGModuleCat.{w} k} {X Y : C} (φ : V →ₗ[k] (X ⟶ Y)) (v : V) :
    copowerι V X v ≫ copowerDesc φ = φ v :=
  LinearMap.congr_fun (copowerDesc.symm_apply_apply φ) v

/-- Two morphisms out of `V ⊙ X` agree if their composites with every `v ⊙ X` do. -/
theorem copower_hom_ext {V : FGModuleCat.{w} k} {X Y : C} {f g : copower V X ⟶ Y}
    (h : ∀ v : V, copowerι V X v ≫ f = copowerι V X v ≫ g) : f = g :=
  copowerDesc.symm.injective (LinearMap.ext h)

/-- Two morphisms out of `(V ⊗ W) ⊙ X` agree if they do on pure tensors. -/
theorem copower_hom_ext₂ {V W : FGModuleCat.{w} k} {X Y : C} {f g : copower (V ⊗ W) X ⟶ Y}
    (h : ∀ (v : V) (w : W),
      copowerι (V ⊗ W) X (v ⊗ₜ[k] w) ≫ f = copowerι (V ⊗ W) X (v ⊗ₜ[k] w) ≫ g) : f = g :=
  copowerDesc.symm.injective (TensorProduct.ext' h)

/-- Two morphisms out of `((U ⊗ V) ⊗ W) ⊙ X` agree if they do on pure tensors. -/
theorem copower_hom_ext₃ {U V W : FGModuleCat.{w} k} {X Y : C} {f g : copower ((U ⊗ V) ⊗ W) X ⟶ Y}
    (h : ∀ (u : U) (v : V) (w : W),
      copowerι ((U ⊗ V) ⊗ W) X ((u ⊗ₜ[k] v : (U ⊗ V : FGModuleCat.{w} k)) ⊗ₜ[k] w) ≫ f =
        copowerι ((U ⊗ V) ⊗ W) X ((u ⊗ₜ[k] v : (U ⊗ V : FGModuleCat.{w} k)) ⊗ₜ[k] w) ≫ g) :
    f = g :=
  copowerDesc.symm.injective (TensorProduct.ext_threefold h)

/-- The morphism `a ⊙ f : V ⊙ X ⟶ W ⊙ Y` given by a linear map `a : V ⟶ W` and a morphism
`f : X ⟶ Y`. Its composite with `v ⊙ X` is the composite of `f` and `(a v) ⊙ Y`. -/
def copowerMap {V W : FGModuleCat.{w} k} {X Y : C} (a : V ⟶ W) (f : X ⟶ Y) :
    copower V X ⟶ copower W Y :=
  copowerDesc (Linear.leftComp k _ f ∘ₗ copowerι W Y ∘ₗ a.hom.hom)

@[reassoc (attr := simp)]
theorem copowerι_map {V W : FGModuleCat.{w} k} {X Y : C} (a : V ⟶ W) (f : X ⟶ Y) (v : V) :
    copowerι V X v ≫ copowerMap a f = f ≫ copowerι W Y (a.hom.hom v) :=
  copowerι_desc _ _

theorem copowerMap_id (V : FGModuleCat.{w} k) (X : C) :
    copowerMap (𝟙 V) (𝟙 X) = 𝟙 (copower V X) :=
  copower_hom_ext fun v => by simp

theorem copowerMap_comp {U V W : FGModuleCat.{w} k} {X Y Z : C} (a : U ⟶ V) (b : V ⟶ W) (f : X ⟶ Y)
    (g : Y ⟶ Z) : copowerMap (a ≫ b) (f ≫ g) = copowerMap a f ≫ copowerMap b g :=
  copower_hom_ext fun v => by simp

theorem copowerMap_add_left {V W : FGModuleCat.{w} k} {X Y : C} (a b : V ⟶ W) (f : X ⟶ Y) :
    copowerMap (a + b) f = copowerMap a f + copowerMap b f :=
  copower_hom_ext fun v => by
    rw [Preadditive.comp_add, copowerι_map, copowerι_map, copowerι_map, ← Preadditive.comp_add,
      ← map_add]
    rfl

theorem copowerMap_smul_left {V W : FGModuleCat.{w} k} {X Y : C} (c : k) (a : V ⟶ W) (f : X ⟶ Y) :
    copowerMap (c • a) f = c • copowerMap a f :=
  copower_hom_ext fun v => by
    rw [Linear.comp_smul, copowerι_map, copowerι_map, ← Linear.comp_smul, ← map_smul]
    rfl

theorem copowerMap_add_right {V W : FGModuleCat.{w} k} {X Y : C} (a : V ⟶ W) (f g : X ⟶ Y) :
    copowerMap a (f + g) = copowerMap a f + copowerMap a g :=
  copower_hom_ext fun v => by
    rw [Preadditive.comp_add, copowerι_map, copowerι_map, copowerι_map, Preadditive.add_comp]

theorem copowerMap_smul_right {V W : FGModuleCat.{w} k} {X Y : C} (c : k) (a : V ⟶ W) (f : X ⟶ Y) :
    copowerMap a (c • f) = c • copowerMap a f :=
  copower_hom_ext fun v => by
    rw [Linear.comp_smul, copowerι_map, copowerι_map, Linear.smul_comp]

/-- The isomorphism `k ⊙ X ≅ X`, which takes `c ⊙ X` to the multiple by `c` of the identity. -/
def copowerUnit (X : C) : copower (𝟙_ (FGModuleCat.{w} k)) X ≅ X where
  hom := copowerDesc (V := 𝟙_ (FGModuleCat.{w} k)) (LinearMap.toSpanSingleton k _ (𝟙 X))
  inv := copowerι (𝟙_ (FGModuleCat.{w} k)) X (1 : k)
  hom_inv_id := copower_hom_ext fun (c : k) => by
    rw [copowerι_desc_assoc]
    change (c • 𝟙 X) ≫ copowerι (𝟙_ (FGModuleCat.{w} k)) X (1 : k) = _
    rw [Linear.smul_comp, Category.id_comp, Category.comp_id, ← map_smul]
    exact congrArg _ (mul_one c)
  inv_hom_id := (copowerι_desc _ _).trans (one_smul k _)

@[reassoc (attr := simp)]
theorem copowerι_unit_hom (X : C) (c : k) :
    copowerι (𝟙_ (FGModuleCat.{w} k)) X c ≫ (copowerUnit X).hom = c • 𝟙 X :=
  copowerι_desc _ _

@[reassoc]
theorem copowerUnit_hom_naturality {X Y : C} (f : X ⟶ Y) :
    copowerMap (𝟙 (𝟙_ (FGModuleCat.{w} k))) f ≫ (copowerUnit Y).hom = (copowerUnit X).hom ≫ f :=
  copower_hom_ext fun (c : k) => by simp

/-- The isomorphism `(V ⊗ W) ⊙ X ≅ V ⊙ (W ⊙ X)`, which takes `(v ⊗ w) ⊙ X` to the composite of
`w ⊙ X` and `v ⊙ (W ⊙ X)`. -/
def copowerAssocLeft (V W : FGModuleCat.{w} k) (X : C) :
    copower (V ⊗ W) X ≅ copower V (copower W X) where
  hom := copowerDesc (V := V ⊗ W) (TensorProduct.lift
    ((Linear.comp X (copower W X) (copower V (copower W X))).flip.compl₁₂
      (copowerι V _) (copowerι W X)))
  inv := copowerDesc (copowerDesc.toLinearMap ∘ₗ
    (TensorProduct.mk k V W).compr₂ (copowerι (V ⊗ W) X))
  hom_inv_id := copower_hom_ext₂ fun v w => by
    rw [copowerι_desc_assoc, Category.comp_id]
    exact (Category.assoc _ _ _).trans ((congrArg _ (copowerι_desc _ _)).trans (copowerι_desc _ _))
  inv_hom_id := copower_hom_ext fun v => copower_hom_ext fun w => by
    rw [copowerι_desc_assoc, Category.comp_id]
    exact (copowerι_desc_assoc _ _ _).trans (copowerι_desc _ _)

@[reassoc (attr := simp)]
theorem copowerι_assocLeft_hom (V W : FGModuleCat.{w} k) (X : C) (v : V) (w : W) :
    copowerι (V ⊗ W) X (v ⊗ₜ[k] w) ≫ (copowerAssocLeft V W X).hom =
      copowerι W X w ≫ copowerι V (copower W X) v :=
  copowerι_desc _ _

@[reassoc (attr := simp)]
theorem copowerι_assocLeft_inv (V W : FGModuleCat.{w} k) (X : C) (v : V) (w : W) :
    copowerι W X w ≫ copowerι V (copower W X) v ≫ (copowerAssocLeft V W X).inv =
      copowerι (V ⊗ W) X (v ⊗ₜ[k] w) := by
  rw [← copowerι_assocLeft_hom_assoc, Iso.hom_inv_id, Category.comp_id]

/-- The isomorphism `(V ⊗ W) ⊙ X ≅ W ⊙ (V ⊙ X)`, which takes `(v ⊗ w) ⊙ X` to the composite of
`v ⊙ X` and `w ⊙ (V ⊙ X)`. -/
def copowerAssocRight (V W : FGModuleCat.{w} k) (X : C) :
    copower (V ⊗ W) X ≅ copower W (copower V X) where
  hom := copowerDesc (V := V ⊗ W) (TensorProduct.lift
    ((Linear.comp X (copower V X) (copower W (copower V X))).compl₁₂
      (copowerι V X) (copowerι W _)))
  inv := copowerDesc (copowerDesc.toLinearMap ∘ₗ
    (TensorProduct.mk k V W).flip.compr₂ (copowerι (V ⊗ W) X))
  hom_inv_id := copower_hom_ext₂ fun v w => by
    rw [copowerι_desc_assoc, Category.comp_id]
    exact (Category.assoc _ _ _).trans ((congrArg _ (copowerι_desc _ _)).trans (copowerι_desc _ _))
  inv_hom_id := copower_hom_ext fun w => copower_hom_ext fun v => by
    rw [copowerι_desc_assoc, Category.comp_id]
    exact (copowerι_desc_assoc _ _ _).trans (copowerι_desc _ _)

@[reassoc (attr := simp)]
theorem copowerι_assocRight_hom (V W : FGModuleCat.{w} k) (X : C) (v : V) (w : W) :
    copowerι (V ⊗ W) X (v ⊗ₜ[k] w) ≫ (copowerAssocRight V W X).hom =
      copowerι V X v ≫ copowerι W (copower V X) w :=
  copowerι_desc _ _

@[reassoc (attr := simp)]
theorem copowerι_assocRight_inv (V W : FGModuleCat.{w} k) (X : C) (v : V) (w : W) :
    copowerι V X v ≫ copowerι W (copower V X) w ≫ (copowerAssocRight V W X).inv =
      copowerι (V ⊗ W) X (v ⊗ₜ[k] w) := by
  rw [← copowerι_assocRight_hom_assoc, Iso.hom_inv_id, Category.comp_id]

theorem associator_hom_tmul (U V W : FGModuleCat.{w} k) (u : U) (v : V) (w : W) :
    (α_ U V W).hom.hom.hom ((u ⊗ₜ[k] v : (U ⊗ V : FGModuleCat.{w} k)) ⊗ₜ[k] w) =
      u ⊗ₜ[k] (v ⊗ₜ[k] w : (V ⊗ W : FGModuleCat.{w} k)) :=
  rfl

end Copower

variable (k : Type w) [Field k] (C : Type*) [Category* C] [Preadditive C] [Linear k C]
  [HasFiniteBiproducts C]

/-- The **canonical left action of finite-dimensional vector spaces** on a `k`-linear category `C`
with finite direct sums, which makes `C` a left module category over the monoidal category `Vect` of
finite-dimensional vector spaces over `k`. It sends `V` and `X` to a direct sum of copies of `X`, one
for each vector of a basis of `V`, so that the morphisms from `V ⊙ X` to `Y` are the linear maps from
`V` to the space of morphisms from `X` to `Y`. The constraint `k ⊙ X ≅ X` takes `c ⊙ X` to the
multiple by `c` of the identity, and `(V ⊗ W) ⊙ X ≅ V ⊙ (W ⊙ X)` takes `(v ⊗ w) ⊙ X` to the composite
of `w ⊙ X` and `v ⊙ (W ⊙ X)`.

See more: dsps-dualizable-tensor-categories p.40
Convention: `C` need not be abelian; the bases and the direct sums are chosen, and every other choice gives the same action up to a unique isomorphism. -/
@[instance_reducible]
def vectLeftAction : MonoidalLeftAction (FGModuleCat.{w} k) C where
  actionObj V X := copower V X
  actionHomLeft a X := copowerMap a (𝟙 X)
  actionHomRight V _ _ f := copowerMap (𝟙 V) f
  actionHom a f := copowerMap a f
  actionAssocIso V W X := copowerAssocLeft V W X
  actionUnitIso X := copowerUnit X
  actionHom_def _ _ := copower_hom_ext fun v => by simp
  actionHomRight_id V X := copowerMap_id V X
  id_actionHomLeft V X := copowerMap_id V X
  actionHom_comp := copowerMap_comp
  actionAssocIso_hom_naturality _ _ _ := copower_hom_ext₂ fun v w => by simp
  actionUnitIso_hom_naturality f := (copowerUnit_hom_naturality f).symm
  whiskerLeft_actionHomLeft _ _ _ _ _ := copower_hom_ext₂ fun v w => by simp
  whiskerRight_actionHomLeft _ _ _ := copower_hom_ext₂ fun v w => by simp
  associator_actionHom U V W X := copower_hom_ext₃ fun u v w => by
    rw [copowerι_map_assoc, Category.id_comp, associator_hom_tmul, copowerι_assocLeft_hom_assoc,
      copowerι_assocLeft_hom_assoc, copowerι_map, copowerι_assocLeft_hom,
      copowerι_assocLeft_hom_assoc]
    rfl
  leftUnitor_actionHom V X := copower_hom_ext₂ fun (c : k) v => by
    rw [copowerι_map, Category.id_comp, copowerι_assocLeft_hom_assoc, copowerι_unit_hom,
      Linear.comp_smul, Category.comp_id]
    exact map_smul (copowerι V X) c v
  rightUnitor_actionHom V X := copower_hom_ext₂ fun v (c : k) => by
    rw [copowerι_map, Category.id_comp, copowerι_assocLeft_hom_assoc, copowerι_map,
      copowerι_unit_hom_assoc, Linear.smul_comp, Category.id_comp]
    exact map_smul (copowerι V X) c v

/-- The **canonical right action of finite-dimensional vector spaces** on a `k`-linear category `C`
with finite direct sums, which makes `C` a right module category over the monoidal category `Vect` of
finite-dimensional vector spaces over `k`. It sends `X` and `V` to the same object `V ⊙ X` as the
left action, and the constraint `(V ⊗ W) ⊙ X ≅ W ⊙ (V ⊙ X)` takes `(v ⊗ w) ⊙ X` to the composite of
`v ⊙ X` and `w ⊙ (V ⊙ X)`.

See more: dsps-dualizable-tensor-categories p.40
Convention: `C` need not be abelian; the bases and the direct sums are chosen, and every other choice gives the same action up to a unique isomorphism. -/
@[instance_reducible]
def vectRightAction : MonoidalRightAction (FGModuleCat.{w} k) C where
  actionObj X V := copower V X
  actionHomLeft f V := copowerMap (𝟙 V) f
  actionHomRight X _ _ a := copowerMap a (𝟙 X)
  actionHom f a := copowerMap a f
  actionAssocIso X V W := copowerAssocRight V W X
  actionUnitIso X := copowerUnit X
  actionHom_def _ _ := copower_hom_ext fun v => by simp
  actionHomRight_id V X := copowerMap_id V X
  id_actionHomLeft V X := copowerMap_id V X
  actionHom_comp f g a b := copowerMap_comp a b f g
  actionAssocIso_hom_naturality _ _ _ := copower_hom_ext₂ fun v w => by simp
  actionUnitIso_hom_naturality f := (copowerUnit_hom_naturality f).symm
  actionHomRight_whiskerRight _ _ _ := copower_hom_ext₂ fun v w => by simp
  whiskerRight_actionHomLeft _ _ _ _ _ := copower_hom_ext₂ fun v w => by simp
  actionHom_associator U V W X := copower_hom_ext₃ fun u v w => by
    rw [copowerι_map_assoc, Category.id_comp, associator_hom_tmul, copowerι_assocRight_hom_assoc,
      copowerι_assocRight_hom, copowerι_assocRight_hom_assoc, copowerι_map,
      copowerι_assocRight_hom_assoc]
    rfl
  actionHom_leftUnitor V X := copower_hom_ext₂ fun (c : k) v => by
    rw [copowerι_map, Category.id_comp, copowerι_assocRight_hom_assoc, copowerι_map,
      copowerι_unit_hom_assoc, Linear.smul_comp, Category.id_comp]
    exact map_smul (copowerι V X) c v
  actionHom_rightUnitor V X := copower_hom_ext₂ fun v (c : k) => by
    rw [copowerι_map, Category.id_comp, copowerι_assocRight_hom_assoc, copowerι_unit_hom,
      Linear.comp_smul, Category.comp_id]
    exact map_smul (copowerι V X) c v

end Published.TensorCategory
