import Canon.AlgebraicTopology.FactorizationHomology.Koszul
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Data.PNat.Basic

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.FactorizationHomology.Koszul

section Semigroup

def pnatAddSemigroup : NonUnitalMon Type where
  X := ℕ+
  mul := TypeCat.ofHom fun p ↦ p.1 + p.2
  mul_assoc := ConcreteCategory.hom_ext _ _ fun p ↦ add_assoc p.1.1 p.1.2 p.2

end Semigroup

section Truncation

def IsSubsingleton : ObjectProperty Type := fun X ↦ Subsingleton X

instance : IsSubsingleton.IsMonoidal where
  prop_unit := inferInstanceAs (Subsingleton PUnit)
  prop_tensor X Y hX hY := by
    change Subsingleton (X × Y)
    have : Subsingleton X := hX
    have : Subsingleton Y := hY
    infer_instance

abbrev SubsingletonType : Type 1 := IsSubsingleton.FullSubcategory

instance (X Y : SubsingletonType) : Subsingleton (X ⟶ Y) :=
  ⟨fun _ _ ↦ ObjectProperty.hom_ext _
    (ConcreteCategory.hom_ext _ _ fun _ ↦ @Subsingleton.elim _ Y.2 _ _)⟩

def subsingletonIso {X Y : SubsingletonType} (f : X.obj → Y.obj) (g : Y.obj → X.obj) :
    X ≅ Y where
  hom := ObjectProperty.homMk (TypeCat.ofHom f)
  inv := ObjectProperty.homMk (TypeCat.ofHom g)
  hom_inv_id := Subsingleton.elim _ _
  inv_hom_id := Subsingleton.elim _ _

def truncation : Type ⥤ SubsingletonType where
  obj X := ⟨PLift (Nonempty X), inferInstanceAs (Subsingleton (PLift _))⟩
  map f := ObjectProperty.homMk (TypeCat.ofHom fun h ↦ ⟨h.down.map f⟩)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

def truncationAdj : truncation ⊣ IsSubsingleton.ι :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun X ↦ TypeCat.ofHom fun x ↦ (⟨⟨x⟩⟩ : PLift (Nonempty X))
          naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }
      counit :=
        { app := fun Y ↦ ObjectProperty.homMk (TypeCat.ofHom fun h ↦ Classical.choice h.down)
          naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
      left_triangle := NatTrans.ext (funext fun _ ↦ Subsingleton.elim _ _)
      right_triangle := by
        ext Y x
        exact @Subsingleton.elim _ Y.2 _ _ }

instance truncationMonoidal : truncation.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := subsingletonIso (fun _ ↦ ⟨⟨PUnit.unit⟩⟩) fun _ ↦ PUnit.unit
      μIso := fun _ _ ↦ subsingletonIso
        (fun p ↦ ⟨p.1.down.elim fun x ↦ p.2.down.elim fun y ↦ ⟨(x, y)⟩⟩)
        (fun h ↦ (⟨h.down.map Prod.fst⟩, ⟨h.down.map Prod.snd⟩))
      μIso_hom_natural_left := fun _ _ ↦ Subsingleton.elim _ _
      μIso_hom_natural_right := fun _ _ ↦ Subsingleton.elim _ _
      associativity := fun _ _ _ ↦ Subsingleton.elim _ _
      left_unitality := fun _ ↦ Subsingleton.elim _ _
      right_unitality := fun _ ↦ Subsingleton.elim _ _ }

def truncationNonUnitalLocalization : NonUnitalLocalization IsSubsingleton.ι where
  L := truncation
  adj := truncationAdj
  fullyFaithful := IsSubsingleton.fullyFaithfulι
  monoidal := truncationMonoidal

end Truncation

section CommAlgebra

open TopDisk Finsupp

variable {n : ℕ}

theorem mapDomain_eq_of_eq {α β : Type*} {φ ψ : α → β} (h : φ = ψ) (a : α →₀ ℕ) :
    mapDomain φ a = mapDomain ψ a :=
  h ▸ rfl

end CommAlgebra

section Radford

universe v u

section RadfordGeneral
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

theorem rightDualIso_hom_eval {X Y₁ Y₂ : C} (p₁ : ExactPairing X Y₁) (p₂ : ExactPairing X Y₂) :
    (rightDualIso p₁ p₂).hom ▷ X ≫ @ExactPairing.evaluation _ _ _ X Y₂ p₂ =
      @ExactPairing.evaluation _ _ _ X Y₁ p₁ := by
  have := @rightAdjointMate_comp_evaluation C _ _ X X ⟨Y₂⟩ ⟨Y₁⟩ (𝟙 X)
  exact this.trans (by simp)

theorem pairing_ext {X Y W : C} [ExactPairing X Y] {g h : W ⟶ Y}
    (H : g ▷ X ≫ ε_ X Y = h ▷ X ≫ ε_ X Y) : g = h := by
  have key : ∀ k : W ⟶ Y, k = (ρ_ W).inv ≫ W ◁ η_ X Y ≫ (α_ _ _ _).inv ≫
      (k ▷ X ≫ ε_ X Y) ▷ Y ≫ (λ_ Y).hom := fun k ↦ by
    have e : W ◁ η_ X Y ≫ (α_ W X Y).inv ≫ k ▷ X ▷ Y =
        k ▷ 𝟙_ C ≫ Y ◁ η_ X Y ≫ (α_ Y X Y).inv := by
      rw [← whisker_exchange_assoc]; simp
    rw [comp_whiskerRight, Category.assoc, reassoc_of% e]
    simp
  rw [key g, key h, H]

theorem dualTensorIso_hom_eval [RightRigidCategory C] {Z A B : C} (e : Z ≅ A ⊗ B) :
    (dualTensorIso e).hom ▷ (A ⊗ B) ≫ ε_ (A ⊗ B) (Bᘁ ⊗ Aᘁ) = Zᘁ ◁ e.inv ≫ ε_ Z Zᘁ := by
  have h := rightDualIso_hom_eval (HasRightDual.exact (X := Z))
    (exactPairingCongrLeft (Y := Bᘁ ⊗ Aᘁ) e)
  change _ ≫ ((Bᘁ ⊗ Aᘁ) ◁ e.hom ≫ ε_ (A ⊗ B) (Bᘁ ⊗ Aᘁ)) = _ at h
  rw [← h, whisker_exchange_assoc, ← whiskerLeft_comp_assoc, e.inv_hom_id]
  simp [dualTensorIso]

theorem dualTensorIso_inv_eval [RightRigidCategory C] {Z A B : C} (e : Z ≅ A ⊗ B) :
    (dualTensorIso e).inv ▷ Z ≫ ε_ Z Zᘁ = (Bᘁ ⊗ Aᘁ) ◁ e.hom ≫ ε_ (A ⊗ B) (Bᘁ ⊗ Aᘁ) := by
  have h := dualTensorIso_hom_eval e
  calc _ = (Bᘁ ⊗ Aᘁ) ◁ e.hom ≫ (dualTensorIso e).inv ▷ (A ⊗ B) ≫ Zᘁ ◁ e.inv ≫ ε_ Z Zᘁ := by
        rw [← whisker_exchange_assoc, ← whiskerLeft_comp_assoc, e.hom_inv_id]; simp
    _ = _ := by rw [← h, ← comp_whiskerRight_assoc, Iso.inv_hom_id]; simp

theorem unitors_natural {A B QA QB : C} {g : QA ⟶ QB} {a : QA ⟶ A} {b : QB ⟶ B} {f : A ⟶ B}
    (h : g ≫ b = a ≫ f) :
    g ▷ 𝟙_ C ≫ (ρ_ QB).hom ≫ b ≫ (λ_ B).inv = ((ρ_ QA).hom ≫ a ≫ (λ_ A).inv) ≫ 𝟙_ C ◁ f := by
  rw [rightUnitor_naturality_assoc, reassoc_of% h]
  simp

theorem unitors_tensor {Q X Y QX QY : C} (q : Q ⟶ QX ⊗ QY) (a : QX ⟶ X) (b : QY ⟶ Y) :
    (ρ_ Q).hom ≫ (q ≫ (a ⊗ₘ b)) ≫ (λ_ (X ⊗ Y)).inv = q ▷ 𝟙_ C ≫ (α_ _ _ _).hom ≫
      QX ◁ ((ρ_ QY).hom ≫ b ≫ (λ_ Y).inv) ≫ (α_ _ _ _).inv ≫
        ((ρ_ QX).hom ≫ a ≫ (λ_ X).inv) ▷ Y ≫ (α_ _ _ _).hom := by
  rw [Category.assoc, ← rightUnitor_naturality_assoc q]
  congr 1
  rw [MonoidalCategory.tensorHom_def']
  monoidal

end RadfordGeneral

section RadfordVec

open scoped TensorProduct
variable {K : Type u} [Field K]

theorem eval_apply (V : FGModuleCat.{u} K) (f : Module.Dual K V) (x : V) :
    (ε_ V Vᘁ).hom.hom (f ⊗ₜ[K] x) = f x := FGModuleCat.FGModuleCatEvaluation_apply' K V f x

theorem tensorEval_apply (A B : FGModuleCat.{u} K) (g : Module.Dual K B)
    (h : Module.Dual K A) (a : A) (b : B) :
    (ε_ (A ⊗ B) (Bᘁ ⊗ Aᘁ)).hom.hom ((g ⊗ₜ[K] h) ⊗ₜ[K] (a ⊗ₜ[K] b)) = h a * g b := by
  change g (h a • b) = _
  simp

abbrev toDual {V : FGModuleCat.{u} K} (φ : (Vᘁ : FGModuleCat K)) : Module.Dual K V := φ

theorem mate_apply {X Y : FGModuleCat.{u} K} (f : X ⟶ Y) (g : Module.Dual K Y) (x : X) :
    toDual ((fᘁ).hom.hom g) x = g (f.hom.hom x) := by
  have h := congrArg (fun m ↦ m.hom.hom (g ⊗ₜ[K] x)) (rightAdjointMate_comp_evaluation f)
  exact h

def evIso (V : FGModuleCat.{u} K) : V ≅ (Vᘁ)ᘁ where
  hom := ObjectProperty.homMk (ModuleCat.ofHom (Module.Dual.eval K V))
  inv := ObjectProperty.homMk (ModuleCat.ofHom (Module.evalEquiv K V).symm.toLinearMap)
  hom_inv_id := by ext x; exact (Module.evalEquiv K V).symm_apply_apply x
  inv_hom_id := by ext x; exact (Module.evalEquiv K V).apply_symm_apply x

theorem evIso_hom_apply (V : FGModuleCat.{u} K) (x : V) (f : Module.Dual K V) :
    toDual ((evIso V).hom.hom.hom x) f = f x := rfl

theorem evIso_natural {X Y : FGModuleCat.{u} K} (f : X ⟶ Y) :
    (evIso X).hom ≫ (fᘁ)ᘁ = f ≫ (evIso Y).hom := by
  ext x
  refine LinearMap.ext fun (g : Module.Dual K Y) ↦ ?_
  exact (mate_apply (fᘁ) _ g).trans (mate_apply f g x)

theorem dualTensorIso_inv_apply {Z A B : FGModuleCat.{u} K} (e : Z ≅ A ⊗ B)
    (g : Module.Dual K B) (h : Module.Dual K A) (w : Z) :
    toDual ((dualTensorIso e).inv.hom.hom (g ⊗ₜ[K] h)) w =
      (ε_ (A ⊗ B) (Bᘁ ⊗ Aᘁ)).hom.hom ((g ⊗ₜ[K] h) ⊗ₜ[K] e.hom.hom.hom w) :=
  congrArg (fun m ↦ m.hom.hom ((g ⊗ₜ[K] h) ⊗ₜ[K] w)) (dualTensorIso_inv_eval e)

theorem tensor_ext₄ {M N P Q R : Type u} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q] [AddCommGroup R] [Module K R]
    {f g : (M ⊗[K] N) ⊗[K] (P ⊗[K] Q) →ₗ[K] R}
    (h : ∀ m n p q, f ((m ⊗ₜ n) ⊗ₜ (p ⊗ₜ q)) = g ((m ⊗ₜ n) ⊗ₜ (p ⊗ₜ q))) : f = g := by
  ext m n p q
  exact h m n p q

abbrev doubleDualTensorIso (X Y : FGModuleCat.{u} K) : ((X ⊗ Y)ᘁ)ᘁ ≅ (Xᘁ)ᘁ ⊗ (Yᘁ)ᘁ :=
  dualTensorIso (dualTensorIso (Iso.refl (X ⊗ Y)))

theorem evIso_tensor (X Y : FGModuleCat.{u} K) :
    (evIso (X ⊗ Y)).hom ≫ (doubleDualTensorIso X Y).hom = (evIso X).hom ⊗ₘ (evIso Y).hom := by
  apply pairing_ext (X := Yᘁ ⊗ Xᘁ)
  rw [comp_whiskerRight_assoc, dualTensorIso_hom_eval]
  refine FGModuleCat.hom_ext (tensor_ext₄ fun x y (g : Module.Dual K Y) (h : Module.Dual K X) ↦ ?_)
  change toDual ((dualTensorIso (Iso.refl (X ⊗ Y))).inv.hom.hom (g ⊗ₜ[K] h)) (x ⊗ₜ[K] y) =
    (ε_ (Yᘁ ⊗ Xᘁ) ((Xᘁ)ᘁ ⊗ (Yᘁ)ᘁ)).hom.hom
      (((evIso X).hom.hom.hom x ⊗ₜ[K] (evIso Y).hom.hom.hom y) ⊗ₜ[K] (g ⊗ₜ[K] h))
  have h1 := dualTensorIso_inv_apply (Iso.refl (X ⊗ Y)) g h (x ⊗ₜ[K] y)
  have h2 := tensorEval_apply X Y g h x y
  have h3 := tensorEval_apply (Yᘁ) (Xᘁ) ((evIso X).hom.hom.hom x) ((evIso Y).hom.hom.hom y) g h
  rw [h1, h3]
  exact h2.trans (mul_comm _ _)

abbrev quadEv (X : FGModuleCat.{u} K) : X ≅ quadDual X :=
  evIso X ≪≫ evIso ((Xᘁ)ᘁ)

theorem quadEv_natural {X Y : FGModuleCat.{u} K} (f : X ⟶ Y) :
    (quadEv X).hom ≫ (((fᘁ)ᘁ)ᘁ)ᘁ = f ≫ (quadEv Y).hom := by
  simp only [quadEv, Iso.trans_hom, Category.assoc, evIso_natural]
  rw [← Category.assoc, evIso_natural, Category.assoc]

theorem quadEv_tensor (X Y : FGModuleCat.{u} K) :
    (quadEv (X ⊗ Y)).hom ≫ (quadDualTensorIso X Y).hom = (quadEv X).hom ⊗ₘ (quadEv Y).hom := by
  apply pairing_ext (X := ((Yᘁ)ᘁ)ᘁ ⊗ ((Xᘁ)ᘁ)ᘁ)
  rw [comp_whiskerRight_assoc,
    show quadDualTensorIso X Y = dualTensorIso (dualTensorIso (doubleDualTensorIso X Y)) from rfl,
    dualTensorIso_hom_eval]
  refine FGModuleCat.hom_ext (tensor_ext₄ fun x y u v ↦ ?_)
  change toDual ((dualTensorIso (doubleDualTensorIso X Y)).inv.hom.hom (u ⊗ₜ[K] v))
      ((evIso (X ⊗ Y)).hom.hom.hom (x ⊗ₜ[K] y)) =
    (ε_ (((Yᘁ)ᘁ)ᘁ ⊗ ((Xᘁ)ᘁ)ᘁ) (quadDual X ⊗ quadDual Y)).hom.hom
      (((quadEv X).hom.hom.hom x ⊗ₜ[K] (quadEv Y).hom.hom.hom y) ⊗ₜ[K] (u ⊗ₜ[K] v))
  have h1 := dualTensorIso_inv_apply (doubleDualTensorIso X Y) u v
    ((evIso (X ⊗ Y)).hom.hom.hom (x ⊗ₜ[K] y))
  have h4 : (doubleDualTensorIso X Y).hom.hom.hom ((evIso (X ⊗ Y)).hom.hom.hom (x ⊗ₜ[K] y)) =
      (evIso X).hom.hom.hom x ⊗ₜ[K] (evIso Y).hom.hom.hom y :=
    congrArg (fun m ↦ m.hom.hom (x ⊗ₜ[K] y)) (evIso_tensor X Y)
  have h2 := tensorEval_apply ((Xᘁ)ᘁ) ((Yᘁ)ᘁ) u v ((evIso X).hom.hom.hom x)
    ((evIso Y).hom.hom.hom y)
  have h3 := tensorEval_apply (((Yᘁ)ᘁ)ᘁ) (((Xᘁ)ᘁ)ᘁ) ((quadEv X).hom.hom.hom x)
    ((quadEv Y).hom.hom.hom y) u v
  rw [h1, h4, h3]
  exact h2.trans (mul_comm _ _)

theorem quadEv_inv_natural {X Y : FGModuleCat.{u} K} (f : X ⟶ Y) :
    (((fᘁ)ᘁ)ᘁ)ᘁ ≫ (quadEv Y).inv = (quadEv X).inv ≫ f := by
  rw [Iso.eq_inv_comp, ← Category.assoc, quadEv_natural, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

theorem quadEv_inv_tensor (X Y : FGModuleCat.{u} K) :
    (quadEv (X ⊗ Y)).inv = (quadDualTensorIso X Y).hom ≫ ((quadEv X).inv ⊗ₘ (quadEv Y).inv) := by
  rw [← cancel_epi (quadEv (X ⊗ Y)).hom, Iso.hom_inv_id, reassoc_of% quadEv_tensor,
    MonoidalCategory.tensorHom_comp_tensorHom, Iso.hom_inv_id, Iso.hom_inv_id,
    MonoidalCategory.id_tensorHom_id]

end RadfordVec

end Radford

section Sweedler

theorem neg_tensorHom {C : Type*} [Category C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] {W X Y Z : C} (f : W ⟶ X) (h : Y ⟶ Z) : (-f) ⊗ₘ h = -(f ⊗ₘ h) := by
  rw [eq_neg_iff_add_eq_zero, ← MonoidalPreadditive.add_tensor, neg_add_cancel,
    MonoidalPreadditive.zero_tensor]

theorem tensorHom_neg {C : Type*} [Category C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] {W X Y Z : C} (f : W ⟶ X) (h : Y ⟶ Z) : f ⊗ₘ (-h) = -(f ⊗ₘ h) := by
  rw [eq_neg_iff_add_eq_zero, ← MonoidalPreadditive.tensor_add, neg_add_cancel,
    MonoidalPreadditive.tensor_zero]

structure SweedlerRep where
  V : FGModuleCat.{0} ℚ
  g : V ⟶ V
  x : V ⟶ V
  g_g : g ≫ g = 𝟙 V
  x_x : x ≫ x = 0
  x_g : x ≫ g = -(g ≫ x)

namespace SweedlerRep

@[ext]
structure Hom (A B : SweedlerRep) where
  hom : A.V ⟶ B.V
  comm_g : A.g ≫ hom = hom ≫ B.g
  comm_x : A.x ≫ hom = hom ≫ B.x

attribute [reassoc] Hom.comm_g Hom.comm_x

instance : Category SweedlerRep where
  Hom := Hom
  id A := ⟨𝟙 A.V, by simp, by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, by rw [f.comm_g_assoc, g.comm_g, Category.assoc],
    by rw [f.comm_x_assoc, g.comm_x, Category.assoc]⟩

@[ext]
theorem hom_ext {A B : SweedlerRep} {f g : A ⟶ B} (h : f.hom = g.hom) : f = g := Hom.ext h

@[simp] theorem id_hom (A : SweedlerRep) : (𝟙 A : A ⟶ A).hom = 𝟙 A.V := rfl

@[simp] theorem comp_hom {A B C : SweedlerRep} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

def forget : SweedlerRep ⥤ FGModuleCat.{0} ℚ where
  obj A := A.V
  map f := f.hom

@[simp] theorem forget_map {A B : SweedlerRep} (f : A ⟶ B) : forget.map f = f.hom := rfl

@[simp] theorem forget_obj (A : SweedlerRep) : forget.obj A = A.V := rfl

instance : forget.Faithful where
  map_injective h := Hom.ext h

def isoMk {A B : SweedlerRep} (e : A.V ≅ B.V) (hg : A.g ≫ e.hom = e.hom ≫ B.g)
    (hx : A.x ≫ e.hom = e.hom ≫ B.x) : A ≅ B where
  hom := ⟨e.hom, hg, hx⟩
  inv := ⟨e.inv, by rw [Iso.comp_inv_eq, Category.assoc, hg, e.inv_hom_id_assoc],
    by rw [Iso.comp_inv_eq, Category.assoc, hx, e.inv_hom_id_assoc]⟩
  hom_inv_id := Hom.ext e.hom_inv_id
  inv_hom_id := Hom.ext e.inv_hom_id

open MonoidalPreadditive Preadditive in
abbrev tensor (A B : SweedlerRep) : SweedlerRep where
  V := A.V ⊗ B.V
  g := A.g ⊗ₘ B.g
  x := A.x ⊗ₘ 𝟙 B.V + A.g ⊗ₘ B.x
  g_g := by rw [tensorHom_comp_tensorHom, A.g_g, B.g_g, id_tensorHom_id]
  x_x := by
    simp only [add_comp, comp_add, tensorHom_comp_tensorHom, A.x_x, B.x_x, A.g_g, A.x_g,
      Category.id_comp, Category.comp_id, zero_tensor, tensor_zero, neg_tensorHom]
    abel
  x_g := by
    simp only [add_comp, comp_add, tensorHom_comp_tensorHom, A.x_g, B.x_g, Category.id_comp,
      Category.comp_id, neg_tensorHom, tensorHom_neg]
    abel

abbrev unit : SweedlerRep where
  V := 𝟙_ _
  g := 𝟙 _
  x := 0
  g_g := by simp
  x_x := by simp
  x_g := by simp

open MonoidalPreadditive Preadditive in
instance : MonoidalCategoryStruct SweedlerRep where
  tensorObj := tensor
  whiskerLeft X _ _ f := ⟨X.V ◁ f.hom, by
      dsimp only [tensor, unit]
      rw [← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, f.comm_g]; simp, by
      dsimp only [tensor, unit]
      rw [← id_tensorHom]
      simp only [add_comp, comp_add, tensorHom_comp_tensorHom, f.comm_x, Category.id_comp,
        Category.comp_id]⟩
  whiskerRight f Y := ⟨f.hom ▷ Y.V, by
      dsimp only [tensor, unit]
      rw [← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, f.comm_g]; simp, by
      dsimp only [tensor, unit]
      rw [← tensorHom_id]
      simp only [add_comp, comp_add, tensorHom_comp_tensorHom, f.comm_x, f.comm_g,
        Category.id_comp, Category.comp_id]⟩
  tensorHom f g := ⟨f.hom ⊗ₘ g.hom, by
      dsimp only [tensor, unit]
      rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, f.comm_g, g.comm_g], by
      dsimp only [tensor, unit]
      simp only [add_comp, comp_add, tensorHom_comp_tensorHom, f.comm_x, f.comm_g, g.comm_x,
        Category.id_comp, Category.comp_id]⟩
  tensorUnit := unit
  associator X Y Z := isoMk (α_ X.V Y.V Z.V)
    (by change ((_ ⊗ₘ _) ⊗ₘ _) ≫ _ = _ ≫ (_ ⊗ₘ (_ ⊗ₘ _)); rw [associator_naturality])
    (by
      dsimp only [tensor, unit]
      simp only [add_comp, comp_add, add_tensor, tensor_add, associator_naturality]
      rw [← id_tensorHom_id]
      abel)
  leftUnitor X := isoMk (λ_ X.V)
    (by change (𝟙 _ ⊗ₘ X.g) ≫ _ = _ ≫ X.g; rw [id_tensorHom]; exact leftUnitor_naturality X.g)
    (by
      dsimp only [tensor, unit]
      rw [zero_tensor, zero_add, id_tensorHom]; exact leftUnitor_naturality X.x)
  rightUnitor X := isoMk (ρ_ X.V)
    (by change (X.g ⊗ₘ 𝟙 _) ≫ _ = _ ≫ X.g; rw [tensorHom_id]; exact rightUnitor_naturality X.g)
    (by
      dsimp only [tensor, unit]
      rw [tensor_zero, add_zero, tensorHom_id]; exact rightUnitor_naturality X.x)

instance : MonoidalCategory SweedlerRep :=
  Monoidal.induced forget
    { μIso _ _ := Iso.refl _
      εIso := Iso.refl _
      whiskerLeft_eq _ _ _ _ := by
        simp only [forget_map, Iso.refl_hom, Iso.refl_inv]; rfl
      whiskerRight_eq _ _ := by
        simp only [forget_map, Iso.refl_hom, Iso.refl_inv]; rfl
      tensorHom_eq _ _ := by
        simp only [forget_map, Iso.refl_hom, Iso.refl_inv]; rfl
      associator_eq _ _ _ := by
        dsimp only [forget]
        simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, tensorIso_hom]
        erw [id_tensorHom_id, Category.id_comp, id_tensorHom_id, Category.id_comp,
          Category.comp_id]; rfl
      leftUnitor_eq _ := by
        dsimp only [forget]
        simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, tensorIso_hom]
        erw [id_tensorHom_id, Category.id_comp]; rfl
      rightUnitor_eq _ := by
        dsimp only [forget]
        simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, tensorIso_hom]
        erw [id_tensorHom_id, Category.id_comp]; rfl }

attribute [reassoc] g_g x_x x_g

@[reassoc]
theorem g_x (A : SweedlerRep) : A.g ≫ A.x = -(A.x ≫ A.g) := by rw [A.x_g, neg_neg]

abbrev antipodeX (A : SweedlerRep) : A.V ⟶ A.V := -(A.x ≫ A.g)

theorem g_antipodeX (A : SweedlerRep) : A.g ≫ antipodeX A = A.x := by
  rw [Preadditive.comp_neg, g_x_assoc, Preadditive.neg_comp, neg_neg, Category.assoc, g_g,
    Category.comp_id]

theorem antipodeX_g (A : SweedlerRep) : antipodeX A ≫ A.g = -A.x := by
  rw [Preadditive.neg_comp, Category.assoc, g_g, Category.comp_id]

theorem antipodeX_antipodeX (A : SweedlerRep) : antipodeX A ≫ antipodeX A = 0 := by
  simp only [antipodeX, Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc,
    g_x_assoc, x_x_assoc, Limits.zero_comp, neg_zero]

end SweedlerRep

theorem mate_neg {X Y : FGModuleCat.{0} ℚ} (f : X ⟶ Y) : (-f)ᘁ = -(fᘁ) := by
  ext (φ : Module.Dual ℚ Y)
  refine LinearMap.ext fun v ↦ ?_
  change toDual (((-f)ᘁ).hom.hom φ) v = -(toDual ((fᘁ).hom.hom φ) v)
  rw [mate_apply, mate_apply]
  exact map_neg φ _

theorem mate_zero {X Y : FGModuleCat.{0} ℚ} : (0 : X ⟶ Y)ᘁ = 0 := by
  ext (φ : Module.Dual ℚ Y)
  refine LinearMap.ext fun v ↦ ?_
  change toDual (((0 : X ⟶ Y)ᘁ).hom.hom φ) v = 0
  rw [mate_apply]
  exact map_zero φ

namespace SweedlerRep

open MonoidalPreadditive Preadditive

abbrev dual (A : SweedlerRep) : SweedlerRep where
  V := A.Vᘁ
  g := A.gᘁ
  x := (antipodeX A)ᘁ
  g_g := by rw [← comp_rightAdjointMate, A.g_g, rightAdjointMate_id]
  x_x := by rw [← comp_rightAdjointMate, antipodeX_antipodeX, mate_zero]
  x_g := by rw [← comp_rightAdjointMate, ← comp_rightAdjointMate, g_antipodeX, antipodeX_g,
    mate_neg, neg_neg]

def ev (A : SweedlerRep) : dual A ⊗ A ⟶ 𝟙_ SweedlerRep :=
  ⟨ε_ A.V A.Vᘁ, by
    change (A.gᘁ ⊗ₘ A.g) ≫ _ = _ ≫ 𝟙 _
    rw [tensorHom_def', Category.assoc, rightAdjointMate_comp_evaluation,
      ← whiskerLeft_comp_assoc, A.g_g, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      Category.comp_id], by
    change ((antipodeX A)ᘁ ⊗ₘ 𝟙 _ + A.gᘁ ⊗ₘ A.x : A.Vᘁ ⊗ A.V ⟶ A.Vᘁ ⊗ A.V) ≫ ε_ A.V A.Vᘁ =
      ε_ A.V A.Vᘁ ≫ (0 : 𝟙_ (FGModuleCat ℚ) ⟶ 𝟙_ _)
    rw [tensorHom_id, tensorHom_def', add_comp, Category.assoc, rightAdjointMate_comp_evaluation,
      rightAdjointMate_comp_evaluation, ← whiskerLeft_comp_assoc, ← add_comp,
      ← MonoidalPreadditive.whiskerLeft_add, neg_add_cancel, MonoidalPreadditive.whiskerLeft_zero,
      Limits.zero_comp, Limits.comp_zero]⟩

def coev (A : SweedlerRep) : 𝟙_ SweedlerRep ⟶ A ⊗ dual A :=
  ⟨η_ A.V A.Vᘁ, by
    change 𝟙 _ ≫ _ = _ ≫ (A.g ⊗ₘ A.gᘁ)
    rw [tensorHom_def', coevaluation_comp_rightAdjointMate_assoc, ← comp_whiskerRight, A.g_g,
      id_whiskerRight, Category.id_comp, Category.comp_id], by
    change (0 : 𝟙_ (FGModuleCat ℚ) ⟶ 𝟙_ _) ≫ η_ A.V A.Vᘁ =
      η_ A.V A.Vᘁ ≫ (A.x ⊗ₘ 𝟙 _ + A.g ⊗ₘ (antipodeX A)ᘁ : A.V ⊗ A.Vᘁ ⟶ A.V ⊗ A.Vᘁ)
    rw [tensorHom_id, tensorHom_def', comp_add, coevaluation_comp_rightAdjointMate_assoc,
      ← comp_whiskerRight, antipodeX_g, ← comp_add, ← MonoidalPreadditive.add_whiskerRight,
      add_neg_cancel, MonoidalPreadditive.zero_whiskerRight, Limits.comp_zero, Limits.zero_comp]⟩

instance exactPairing (A : SweedlerRep) : ExactPairing A (dual A) where
  coevaluation' := coev A
  evaluation' := ev A
  coevaluation_evaluation' := Hom.ext (ExactPairing.coevaluation_evaluation A.V A.Vᘁ)
  evaluation_coevaluation' := Hom.ext (ExactPairing.evaluation_coevaluation A.V A.Vᘁ)

instance : RightRigidCategory SweedlerRep where
  rightDual A := { rightDual := dual A }

theorem rightDual_x (A : SweedlerRep) : (Aᘁ).x = (antipodeX A)ᘁ := rfl

theorem mate_hom {A B : SweedlerRep} (f : A ⟶ B) : (fᘁ).hom = f.homᘁ := rfl

theorem quadDualTensorIso_hom (A B : SweedlerRep) :
    (quadDualTensorIso A B).hom.hom = (quadDualTensorIso A.V B.V).hom := rfl

theorem rightDual_rightDual_x (A : SweedlerRep) : ((Aᘁ)ᘁ).x = -((A.xᘁ)ᘁ) := by
  change (-((antipodeX A)ᘁ ≫ A.gᘁ))ᘁ = _
  rw [← comp_rightAdjointMate, g_antipodeX, mate_neg]

theorem quadDual_x (A : SweedlerRep) : (quadDual A).x = (((A.xᘁ)ᘁ)ᘁ)ᘁ := by
  change ((((Aᘁ)ᘁ)ᘁ)ᘁ).x = _
  rw [rightDual_rightDual_x, rightDual_rightDual_x, mate_neg, mate_neg, neg_neg]

def quadEvH (A : SweedlerRep) : A ≅ quadDual A :=
  isoMk (quadEv A.V) (quadEv_natural A.g).symm (by rw [quadDual_x]; exact (quadEv_natural A.x).symm)

theorem quadEvH_inv_natural {A B : SweedlerRep} (f : A ⟶ B) :
    (((fᘁ)ᘁ)ᘁ)ᘁ ≫ (quadEvH B).inv = (quadEvH A).inv ≫ f :=
  Hom.ext (quadEv_inv_natural f.hom)

set_option maxRecDepth 2000 in
theorem quadEvH_inv_tensor (A B : SweedlerRep) :
    (quadEvH (A ⊗ B)).inv =
      (quadDualTensorIso A B).hom ≫ ((quadEvH A).inv ⊗ₘ (quadEvH B).inv) := by
  apply Hom.ext
  rw [comp_hom, quadDualTensorIso_hom]
  exact quadEv_inv_tensor A.V B.V

abbrev sign : SweedlerRep where
  V := 𝟙_ _
  g := -𝟙 _
  x := 0
  g_g := by simp
  x_x := by simp
  x_g := by simp

def signSq : sign ⊗ sign ≅ 𝟙_ SweedlerRep :=
  isoMk (λ_ (𝟙_ (FGModuleCat ℚ)))
    (by
      change ((-𝟙 (𝟙_ (FGModuleCat ℚ))) ⊗ₘ (-𝟙 (𝟙_ (FGModuleCat ℚ)))) ≫ _ = _ ≫ 𝟙 _
      rw [neg_tensorHom, tensorHom_neg, neg_neg, id_tensorHom_id, Category.id_comp,
        Category.comp_id])
    (by
      change ((0 : 𝟙_ (FGModuleCat ℚ) ⟶ _) ⊗ₘ 𝟙 _ + (-𝟙 (𝟙_ (FGModuleCat ℚ))) ⊗ₘ 0) ≫
        (λ_ (𝟙_ (FGModuleCat ℚ))).hom = _ ≫ 0
      rw [MonoidalPreadditive.zero_tensor, MonoidalPreadditive.tensor_zero, add_zero,
        Limits.zero_comp, Limits.comp_zero])

def gIso (A : SweedlerRep) : A.V ≅ A.V := ⟨A.g, A.g, A.g_g, A.g_g⟩

def signBraid (A : SweedlerRep) : A ⊗ sign ≅ sign ⊗ A :=
  isoMk (ρ_ A.V ≪≫ gIso A ≪≫ (λ_ A.V).symm)
    (by
      change (A.g ⊗ₘ (-𝟙 (𝟙_ (FGModuleCat ℚ)))) ≫ ((ρ_ A.V).hom ≫ A.g ≫ (λ_ A.V).inv) =
        ((ρ_ A.V).hom ≫ A.g ≫ (λ_ A.V).inv) ≫ ((-𝟙 (𝟙_ (FGModuleCat ℚ))) ⊗ₘ A.g)
      simp only [tensorHom_neg, neg_tensorHom, tensorHom_id, id_tensorHom, Preadditive.neg_comp,
        Preadditive.comp_neg, Category.assoc, rightUnitor_naturality_assoc,
        ← leftUnitor_inv_naturality, g_g_assoc])
    (by
      change (A.x ⊗ₘ 𝟙 _ + A.g ⊗ₘ (0 : 𝟙_ (FGModuleCat ℚ) ⟶ _) : A.V ⊗ 𝟙_ _ ⟶ A.V ⊗ 𝟙_ _) ≫
          ((ρ_ A.V).hom ≫ A.g ≫ (λ_ A.V).inv) =
        ((ρ_ A.V).hom ≫ A.g ≫ (λ_ A.V).inv) ≫
          ((0 : 𝟙_ (FGModuleCat ℚ) ⟶ _) ⊗ₘ 𝟙 _ + (-𝟙 (𝟙_ (FGModuleCat ℚ))) ⊗ₘ A.x)
      simp only [MonoidalPreadditive.tensor_zero, add_zero,
        zero_add, neg_tensorHom, MonoidalPreadditive.zero_whiskerRight, tensorHom_id, id_tensorHom,
        Preadditive.comp_neg,
        Preadditive.neg_comp, Category.assoc, rightUnitor_naturality_assoc,
        ← leftUnitor_inv_naturality, g_x_assoc, neg_neg])

theorem signBraid_natural {A B : SweedlerRep} (f : A ⟶ B) :
    f ▷ sign ≫ (signBraid B).hom = (signBraid A).hom ≫ sign ◁ f := by
  apply Hom.ext
  change f.hom ▷ _ ≫ (ρ_ B.V).hom ≫ B.g ≫ (λ_ B.V).inv =
    ((ρ_ A.V).hom ≫ A.g ≫ (λ_ A.V).inv) ≫ _ ◁ f.hom
  rw [rightUnitor_naturality_assoc, ← f.comm_g_assoc, Category.assoc, Category.assoc,
    leftUnitor_inv_naturality]

theorem signBraid_tensor (A B : SweedlerRep) :
    (signBraid (A ⊗ B)).hom = (α_ A B sign).hom ≫ A ◁ (signBraid B).hom ≫ (α_ A sign B).inv ≫
      (signBraid A).hom ▷ B ≫ (α_ sign A B).hom := by
  apply Hom.ext
  change (ρ_ (A.V ⊗ B.V)).hom ≫ (A.g ⊗ₘ B.g) ≫ (λ_ (A.V ⊗ B.V)).inv =
    (α_ A.V B.V _).hom ≫ A.V ◁ ((ρ_ B.V).hom ≫ B.g ≫ (λ_ B.V).inv) ≫ (α_ A.V _ B.V).inv ≫
      ((ρ_ A.V).hom ≫ A.g ≫ (λ_ A.V).inv) ▷ B.V ≫ (α_ _ A.V B.V).hom
  rw [MonoidalCategory.tensorHom_def']
  monoidal

end SweedlerRep

namespace SweedlerRep

theorem sign_not_iso_unit : IsEmpty (sign ≅ 𝟙_ SweedlerRep) := by
  refine ⟨fun e ↦ ?_⟩
  have h : -e.hom.hom = e.hom.hom := by
    have := e.hom.comm_g
    change (-𝟙 _) ≫ e.hom.hom = e.hom.hom ≫ 𝟙 _ at this
    rwa [Preadditive.neg_comp, Category.id_comp, Category.comp_id] at this
  have h0 : e.hom.hom = 0 := by
    have h2 : (2 : ℚ) • e.hom.hom = 0 := by
      rw [two_smul]
      nth_rw 1 [← h]
      exact neg_add_cancel _
    rwa [smul_eq_zero, or_iff_right two_ne_zero] at h2
  have h3 := congrArg Hom.hom e.hom_inv_id
  rw [comp_hom, h0, Limits.zero_comp, id_hom] at h3
  have h4 := congrArg (fun f : 𝟙_ (FGModuleCat ℚ) ⟶ 𝟙_ _ ↦ f.hom.hom (1 : ℚ)) h3
  simp only at h4
  exact zero_ne_one (α := ℚ) h4

end SweedlerRep

end Sweedler

end QT.Witnesses.AlgebraicTopology.FactorizationHomology.Koszul
