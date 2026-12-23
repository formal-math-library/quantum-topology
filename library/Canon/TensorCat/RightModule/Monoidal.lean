import Canon.Lemmas.TensorCat.LocalModule.MonoidalLinear
import Canon.TensorCat.RightModule.Iso

/-!
# The tensor product over a commutative algebra of right modules

Let `A` be a commutative algebra in a braided monoidal category `C` that has coequalizers
preserved by the tensor product in each variable.  A right `A`-module becomes an `A`-`A`-bimodule
with the left action `A ⊗ M ⟶ M ⊗ A ⟶ M`, the braiding `c_{A,M}` followed by the action.  This
makes the category `TensorCat.RightMod A` of right modules monoidal: `M ⊗_A N` is the
coequalizer of the two maps `(M ⊗ A) ⊗ N ⟶ M ⊗ N` given by the action on `M` and by the left
action on `N`, and the unit object is `A`.

The coherence laws are those of Mathlib's bicategory of algebras and bimodules
(`Bimod.monBicategory`), of which right modules with this left action form a full subcategory.

## Main definitions

* `TensorCat.RightMod.monoidal`: the monoidal category of right modules over `A`.
* `TensorCat.RightMod.tensorπ M N`: the projection `M ⊗ N ⟶ M ⊗_A N`.
-/

universe w v u

open CategoryTheory MonoidalCategory BraidedCategory Limits MonObj

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A] [IsCommMonObj A]

namespace RightMod

/-- Acting twice is insensitive to the order of the two factors of a commutative algebra. -/
theorem act_comm (M : RightMod A) :
    M.X ◁ (β_ A A).hom ≫ (α_ M.X A A).inv ≫ M.act ▷ A ≫ M.act =
      (α_ M.X A A).inv ≫ M.act ▷ A ≫ M.act := by
  rw [← M.act_mul, ← Category.assoc, ← whiskerLeft_comp, IsCommMonObj.mul_comm]

omit [IsCommMonObj A] in
/-- The unit of `A` acts trivially from the left. -/
theorem lact_one (M : RightMod A) :
    η[A] ▷ M.X ≫ (β_ A M.X).hom ≫ M.act = (λ_ M.X).hom := by
  rw [← Category.assoc, braiding_naturality_left, Category.assoc, M.act_one, braiding_rightUnitor]

/-- The left action through the braiding is associative. -/
theorem lact_mul (M : RightMod A) :
    μ[A] ▷ M.X ≫ (β_ A M.X).hom ≫ M.act =
      (α_ A A M.X).hom ≫ A ◁ ((β_ A M.X).hom ≫ M.act) ≫ (β_ A M.X).hom ≫ M.act := by
  rw [← Category.assoc (μ ▷ M.X), braiding_naturality_left, Category.assoc, M.act_mul]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [braiding_naturality_right_assoc, braiding_tensor_left_hom, braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [act_comm, Iso.hom_inv_id_assoc]

/-- The left action through the braiding commutes with the right action. -/
theorem lact_act (M : RightMod A) :
    ((β_ A M.X).hom ≫ M.act) ▷ A ≫ M.act =
      (α_ A M.X A).hom ≫ A ◁ M.act ≫ (β_ A M.X).hom ≫ M.act := by
  rw [braiding_naturality_right_assoc, braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight]
  rw [act_comm, Iso.hom_inv_id_assoc]

omit [IsCommMonObj A] in
/-- Morphisms of right modules commute with the left actions. -/
theorem hom_lact {M N : RightMod A} (f : M ⟶ N) :
    ((β_ A M.X).hom ≫ M.act) ≫ f.1 = A ◁ f.1 ≫ (β_ A N.X).hom ≫ N.act := by
  rw [Category.assoc, f.2, braiding_naturality_right_assoc]

/-- For `A` itself the left action through the braiding is the multiplication. -/
theorem mul_lact : (β_ A A).hom ≫ μ[A] = μ[A] :=
  IsCommMonObj.mul_comm A

/-- The `A`-`A`-bimodule of a right module: the right action is the given one, the left action
is the braiding `A ⊗ M ⟶ M ⊗ A` followed by the right action. -/
abbrev toBimod (M : RightMod A) : Bimod (Mon.mk A) (Mon.mk A) where
  X := M.X
  actLeft := (β_ A M.X).hom ≫ M.act
  one_actLeft := lact_one M
  left_assoc := lact_mul M
  actRight := M.act
  actRight_one := M.act_one
  right_assoc := M.act_mul
  middle_assoc := lact_act M

variable (A) in
/-- The functor from right modules to `A`-`A`-bimodules given by the braiding. -/
def bimodFunctor : RightMod A ⥤ Bimod (Mon.mk A) (Mon.mk A) where
  obj M := M.toBimod
  map f :=
    { hom := f.1
      left_act_hom := hom_lact f
      right_act_hom := f.2 }

variable (A) in
/-- The functor from right modules to bimodules is fully faithful. -/
def bimodFullyFaithful : (bimodFunctor A).FullyFaithful where
  preimage f := ⟨f.hom, f.right_act_hom⟩

instance bimodFunctor_faithful : (bimodFunctor A).Faithful :=
  (bimodFullyFaithful A).faithful

/-- A commutative algebra as a right module over itself, acting by multiplication. -/
def unit (A : C) [MonObj A] : RightMod A where
  X := A
  act := μ[A]
  act_one := MonObj.mul_one A
  act_mul := by rw [MonObj.mul_assoc, Iso.inv_hom_id_assoc]

variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The projection onto the coequalizer underlying the tensor product of the bimodules of two
right modules. -/
noncomputable abbrev bimodπ (M N : RightMod A) :
    M.X ⊗ N.X ⟶ Bimod.TensorBimod.X M.toBimod N.toBimod :=
  coequalizer.π (M.toBimod.actRight ▷ N.toBimod.X)
    ((α_ M.toBimod.X A N.toBimod.X).hom ≫ M.toBimod.X ◁ N.toBimod.actLeft)

omit [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
theorem bimodπ_condition (M N : RightMod A) :
    M.act ▷ N.X ≫ bimodπ M N =
      (α_ M.X A N.X).hom ≫ M.X ◁ ((β_ A N.X).hom ≫ N.act) ≫ bimodπ M N :=
  (coequalizer.condition (M.toBimod.actRight ▷ N.toBimod.X)
    ((α_ M.toBimod.X A N.toBimod.X).hom ≫ M.toBimod.X ◁ N.toBimod.actLeft)).trans
      (Category.assoc _ _ _)

/-- The left action of `A` on the tensor product of the bimodules of two right modules is the
braiding followed by the right action. -/
theorem tensor_actLeft (M N : RightMod A) :
    Bimod.TensorBimod.actLeft M.toBimod N.toBimod =
      (β_ A (Bimod.TensorBimod.X M.toBimod N.toBimod)).hom ≫
        Bimod.TensorBimod.actRight M.toBimod N.toBimod := by
  have : Epi (A ◁ bimodπ M N) := inferInstanceAs (Epi ((tensorLeft A).map (coequalizer.π _ _)))
  have hl : A ◁ bimodπ M N ≫ Bimod.TensorBimod.actLeft M.toBimod N.toBimod =
      (α_ A M.X N.X).inv ≫ ((β_ A M.X).hom ≫ M.act) ▷ N.X ≫ bimodπ M N :=
    Bimod.TensorBimod.whiskerLeft_π_actLeft M.toBimod N.toBimod
  have hr : bimodπ M N ▷ A ≫ Bimod.TensorBimod.actRight M.toBimod N.toBimod =
      (α_ M.X N.X A).hom ≫ M.X ◁ N.act ≫ bimodπ M N :=
    Bimod.TensorBimod.π_tensor_id_actRight M.toBimod N.toBimod
  rw [← cancel_epi (A ◁ bimodπ M N), hl, braiding_naturality_right_assoc, hr,
    braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, comp_whiskerRight]
  rw [bimodπ_condition]
  simp

/-- The tensor product `M ⊗_A N` of two right modules over a commutative algebra `A`: the
coequalizer of two morphisms `(M ⊗ A) ⊗ N ⟶ M ⊗ N`, the action of `A` on `M` and the braiding
`A ⊗ N ⟶ N ⊗ A` followed by the action on `N`, with `A` acting through `N`. -/
noncomputable def tensor (M N : RightMod A) : RightMod A where
  X := coequalizer (M.act ▷ N.X) ((α_ M.X A N.X).hom ≫ M.X ◁ N.toBimod.actLeft)
  act := Bimod.TensorBimod.actRight M.toBimod N.toBimod
  act_one := Bimod.TensorBimod.actRight_one' M.toBimod N.toBimod
  act_mul := Bimod.TensorBimod.right_assoc' M.toBimod N.toBimod

section Induced

attribute [local instance] LocalMod.bimodMonoidal

/-- The tensor product of the bimodules of two right modules is the bimodule of their tensor
product. -/
noncomputable def bimodTensorIso (M N : RightMod A) :
    M.toBimod ⊗ N.toBimod ≅ (tensor M N).toBimod :=
  Bimod.isoOfIso (Iso.refl _)
    (((Category.comp_id _).trans (tensor_actLeft M N)).trans
      ((congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.id_comp _)).symm)
    ((Category.comp_id _).trans
      ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)).symm)

/-- The unit bimodule is the bimodule of `A` as a right module over itself. -/
noncomputable def bimodUnitIso : 𝟙_ (Bimod (Mon.mk A) (Mon.mk A)) ≅ (unit A).toBimod :=
  Bimod.isoOfIso (Iso.refl _)
    (((Category.comp_id _).trans (mul_lact (A := A)).symm).trans
      ((congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.id_comp _)).symm)
    ((Category.comp_id _).trans
      ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)).symm)

/-- The operations `⊗_A`, `A`, associator and unitors on right modules, those of bimodules. -/
@[instance_reducible]
noncomputable def monoidalCategoryStruct : MonoidalCategoryStruct (RightMod A) where
  tensorObj := tensor
  whiskerLeft M _ _ f :=
    ⟨(Bimod.whiskerLeft M.toBimod ((bimodFunctor A).map f)).hom,
      (Bimod.whiskerLeft M.toBimod ((bimodFunctor A).map f)).right_act_hom⟩
  whiskerRight f N :=
    ⟨(Bimod.whiskerRight ((bimodFunctor A).map f) N.toBimod).hom,
      (Bimod.whiskerRight ((bimodFunctor A).map f) N.toBimod).right_act_hom⟩
  tensorUnit := unit A
  associator M N K :=
    (bimodFullyFaithful A).preimageIso
      (((bimodTensorIso (tensor M N) K).symm ≪≫
          ((bimodTensorIso M N).symm ⊗ᵢ Iso.refl K.toBimod)) ≪≫
        α_ M.toBimod N.toBimod K.toBimod ≪≫
        ((Iso.refl M.toBimod ⊗ᵢ bimodTensorIso N K) ≪≫ bimodTensorIso M (tensor N K)))
  leftUnitor M :=
    (bimodFullyFaithful A).preimageIso
      (((bimodTensorIso (unit A) M).symm ≪≫ (bimodUnitIso.symm ⊗ᵢ Iso.refl M.toBimod)) ≪≫
        λ_ M.toBimod)
  rightUnitor M :=
    (bimodFullyFaithful A).preimageIso
      (((bimodTensorIso M (unit A)).symm ≪≫ (Iso.refl M.toBimod ⊗ᵢ bimodUnitIso.symm)) ≪≫
        ρ_ M.toBimod)

attribute [local instance] monoidalCategoryStruct

/-- The functor to bimodules carries the operations on right modules to those of bimodules. -/
noncomputable def inducingData : Monoidal.InducingFunctorData (bimodFunctor A) where
  μIso := bimodTensorIso
  εIso := bimodUnitIso
  whiskerLeft_eq _ _ _ _ :=
    Bimod.hom_ext _ _ ((Category.id_comp _).trans (Category.comp_id _)).symm
  whiskerRight_eq _ _ :=
    Bimod.hom_ext _ _ ((Category.id_comp _).trans (Category.comp_id _)).symm
  tensorHom_eq _ _ :=
    Bimod.hom_ext _ _ ((Category.id_comp _).trans (Category.comp_id _)).symm
  associator_eq _ _ _ := (bimodFullyFaithful A).map_preimage _
  leftUnitor_eq _ := (bimodFullyFaithful A).map_preimage _
  rightUnitor_eq _ := (bimodFullyFaithful A).map_preimage _

variable (A) in
/-- The monoidal category `C_A` of right modules over a commutative algebra `A` of a braided
monoidal category with coequalizers preserved by the tensor product.  A right module is a left
module through the braiding `A ⊗ M ⟶ M ⊗ A` followed by its action; `M ⊗_A N` is the coequalizer
of the right action on `M` and the left action on `N`, with `A` acting through `N`; the unit
object is `A` with its multiplication; the associator and the unitors are those of
`A`-`A`-bimodules.

Convention: `⊗_+`: the left action is through `c_{A,M}`, as in EGNO (8.23) and Kirillov–Ostrik; DMNO take its opposite `⊗_-`, so here the free functor is central from `C` with the reversed braiding. Setting: as for Mathlib's bimodules, coequalizers preserved by tensoring, as in rigid categories.

See more: egno-tensor-categories p.229
See more: kirillov-ostrik-ade p.7
See more: dmno-witt-group-non p.12 -/
noncomputable instance monoidal : MonoidalCategory (RightMod A) :=
  Monoidal.induced (bimodFunctor A) inducingData

end Induced

/-- The projection `M ⊗ N ⟶ M ⊗_A N` from the tensor product in `C` of the underlying objects
of two right modules onto that of their tensor product over `A`. -/
noncomputable def tensorπ (M N : RightMod A) : M.X ⊗ N.X ⟶ (M ⊗ N).X :=
  coequalizer.π (M.act ▷ N.X) ((α_ M.X A N.X).hom ≫ M.X ◁ N.toBimod.actLeft)

instance epi_tensorπ (M N : RightMod A) : Epi (tensorπ M N) :=
  inferInstanceAs (Epi (coequalizer.π _ _))

/-- The projection equalizes the right action on the first factor and the left action on the
second. -/
theorem tensorπ_condition (M N : RightMod A) :
    M.act ▷ N.X ≫ tensorπ M N =
      (α_ M.X A N.X).hom ≫ M.X ◁ ((β_ A N.X).hom ≫ N.act) ≫ tensorπ M N :=
  bimodπ_condition M N

/-- The morphism out of `M ⊗_A N` induced by a morphism `f` out of `M ⊗ N` that gives the same
result whether `A` acts on `M` from the right or on `N` from the left. -/
noncomputable def tensorDesc {M N : RightMod A} {Z : C} (f : M.X ⊗ N.X ⟶ Z)
    (h : M.act ▷ N.X ≫ f = (α_ M.X A N.X).hom ≫ M.X ◁ ((β_ A N.X).hom ≫ N.act) ≫ f) :
    (M ⊗ N).X ⟶ Z :=
  coequalizer.desc f (by
    rw [Category.assoc]
    exact h)

/-- The morphism induced on the tensor product restricts to the given one. -/
@[reassoc (attr := simp)]
theorem tensorπ_desc {M N : RightMod A} {Z : C} (f : M.X ⊗ N.X ⟶ Z)
    (h : M.act ▷ N.X ≫ f = (α_ M.X A N.X).hom ≫ M.X ◁ ((β_ A N.X).hom ≫ N.act) ≫ f) :
    tensorπ M N ≫ tensorDesc f h = f :=
  coequalizer.π_desc _ _

/-- The algebra acts on `M ⊗_A N` through the second factor. -/
@[reassoc]
theorem tensorπ_act (M N : RightMod A) :
    tensorπ M N ▷ A ≫ (M ⊗ N).act = (α_ M.X N.X A).hom ≫ M.X ◁ N.act ≫ tensorπ M N :=
  Bimod.TensorBimod.π_tensor_id_actRight M.toBimod N.toBimod

/-- `M ⊗_A f` is induced by `M ⊗ f`. -/
theorem tensorπ_whiskerLeft (M : RightMod A) {N₁ N₂ : RightMod A} (f : N₁ ⟶ N₂) :
    tensorπ M N₁ ≫ (M ◁ f).1 = M.X ◁ f.1 ≫ tensorπ M N₂ :=
  (ι_colimMap _ _).trans rfl

/-- `f ⊗_A N` is induced by `f ⊗ N`. -/
theorem tensorπ_whiskerRight {M₁ M₂ : RightMod A} (f : M₁ ⟶ M₂) (N : RightMod A) :
    tensorπ M₁ N ≫ (f ▷ N).1 = f.1 ▷ N.X ≫ tensorπ M₂ N :=
  (ι_colimMap _ _).trans rfl

set_option backward.isDefEq.respectTransparency false in
/-- The associator of right modules is induced by the associator of the ambient category. -/
@[reassoc]
theorem tensorπ_associator (M N K : RightMod A) :
    tensorπ M N ▷ K.X ≫ tensorπ (M ⊗ N) K ≫ (α_ M N K).hom.1 =
      (α_ M.X N.X K.X).hom ≫ M.X ◁ tensorπ N K ≫ tensorπ M (N ⊗ K) := by
  let _ := LocalMod.bimodMonoidal (C := C)
  have h := congrArg Bimod.Hom.hom ((inducingData (A := A)).associator_eq M N K)
  simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, tensorHom_id,
    id_tensorHom] at h
  have h' : (α_ M N K).hom.1 =
      (𝟙 _ ≫ (Bimod.whiskerRight (bimodTensorIso M N).inv K.toBimod).hom) ≫
        Bimod.AssociatorBimod.hom M.toBimod N.toBimod K.toBimod ≫
        (Bimod.whiskerLeft M.toBimod (bimodTensorIso N K).hom).hom ≫ 𝟙 _ := h
  have ha : tensorπ (M ⊗ N) K ≫ (Bimod.whiskerRight (bimodTensorIso M N).inv K.toBimod).hom =
      coequalizer.π ((M.toBimod.tensorBimod N.toBimod).actRight ▷ K.toBimod.X)
        ((α_ _ _ _).hom ≫ (M.toBimod.tensorBimod N.toBimod).X ◁ K.toBimod.actLeft) := by
    change coequalizer.π _ _ ≫ colimMap _ = _
    rw [ι_colimMap]
    exact (congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)
  have hc : coequalizer.π (M.toBimod.actRight ▷ (N.toBimod.tensorBimod K.toBimod).X)
        ((α_ _ _ _).hom ≫ M.toBimod.X ◁ (N.toBimod.tensorBimod K.toBimod).actLeft) ≫
      (Bimod.whiskerLeft M.toBimod (bimodTensorIso N K).hom).hom = tensorπ M (N ⊗ K) := by
    change coequalizer.π _ _ ≫ colimMap _ = _
    rw [ι_colimMap]
    exact (congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.id_comp _)
  have hb : tensorπ M N ▷ K.X ≫
      coequalizer.π ((M.toBimod.tensorBimod N.toBimod).actRight ▷ K.toBimod.X)
        ((α_ _ _ _).hom ≫ (M.toBimod.tensorBimod N.toBimod).X ◁ K.toBimod.actLeft) ≫
      Bimod.AssociatorBimod.hom M.toBimod N.toBimod K.toBimod =
    (α_ M.X N.X K.X).hom ≫ M.X ◁ tensorπ N K ≫
      coequalizer.π (M.toBimod.actRight ▷ (N.toBimod.tensorBimod K.toBimod).X)
        ((α_ _ _ _).hom ≫ M.toBimod.X ◁ (N.toBimod.tensorBimod K.toBimod).actLeft) :=
    bimod_π_associator_hom M.toBimod N.toBimod K.toBimod
  rw [h']
  simp only [Category.id_comp, Category.comp_id]
  rw [reassoc_of% ha, reassoc_of% hb, hc]

/-- The inverse associator of right modules is induced by the inverse associator of the
ambient category. -/
@[reassoc]
theorem tensorπ_associator_inv (M N K : RightMod A) :
    M.X ◁ tensorπ N K ≫ tensorπ M (N ⊗ K) ≫ (α_ M N K).inv.1 =
      (α_ M.X N.X K.X).inv ≫ tensorπ M N ▷ K.X ≫ tensorπ (M ⊗ N) K := by
  rw [← cancel_epi (α_ M.X N.X K.X).hom, Iso.hom_inv_id_assoc, ← tensorπ_associator_assoc,
    ← comp_val, Iso.hom_inv_id, id_val, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The left unitor of right modules is induced by the left action. -/
@[reassoc]
theorem tensorπ_leftUnitor (M : RightMod A) :
    tensorπ (𝟙_ (RightMod A)) M ≫ (λ_ M).hom.1 = (β_ A M.X).hom ≫ M.act := by
  let _ := LocalMod.bimodMonoidal (C := C)
  have h := congrArg Bimod.Hom.hom ((inducingData (A := A)).leftUnitor_eq M)
  simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, tensorHom_id] at h
  have h' : (λ_ M).hom.1 =
      (𝟙 _ ≫ (Bimod.whiskerRight (bimodUnitIso (A := A)).inv M.toBimod).hom) ≫
        Bimod.LeftUnitorBimod.hom M.toBimod := h
  have ha : tensorπ (𝟙_ (RightMod A)) M ≫
        (Bimod.whiskerRight (bimodUnitIso (A := A)).inv M.toBimod).hom =
      coequalizer.π ((Bimod.regular (Mon.mk A)).actRight ▷ M.toBimod.X)
        ((α_ _ _ _).hom ≫ (Bimod.regular (Mon.mk A)).X ◁ M.toBimod.actLeft) := by
    change coequalizer.π _ _ ≫ colimMap _ = _
    rw [ι_colimMap]
    exact (congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)
  have hb := bimod_π_leftUnitor_hom M.toBimod
  rw [h']
  simp only [Category.id_comp]
  rw [reassoc_of% ha]
  exact hb

set_option backward.isDefEq.respectTransparency false in
/-- The right unitor of right modules is induced by the action. -/
@[reassoc]
theorem tensorπ_rightUnitor (M : RightMod A) :
    tensorπ M (𝟙_ (RightMod A)) ≫ (ρ_ M).hom.1 = M.act := by
  let _ := LocalMod.bimodMonoidal (C := C)
  have h := congrArg Bimod.Hom.hom ((inducingData (A := A)).rightUnitor_eq M)
  simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, id_tensorHom] at h
  have h' : (ρ_ M).hom.1 =
      (𝟙 _ ≫ (Bimod.whiskerLeft M.toBimod (bimodUnitIso (A := A)).inv).hom) ≫
        Bimod.RightUnitorBimod.hom M.toBimod := h
  have ha : tensorπ M (𝟙_ (RightMod A)) ≫
        (Bimod.whiskerLeft M.toBimod (bimodUnitIso (A := A)).inv).hom =
      coequalizer.π (M.toBimod.actRight ▷ (Bimod.regular (Mon.mk A)).X)
        ((α_ _ _ _).hom ≫ M.toBimod.X ◁ (Bimod.regular (Mon.mk A)).actLeft) := by
    change coequalizer.π _ _ ≫ colimMap _ = _
    rw [ι_colimMap]
    exact (congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.id_comp _)
  have hb := bimod_π_rightUnitor_hom M.toBimod
  rw [h']
  simp only [Category.id_comp]
  rw [reassoc_of% ha, hb]

section Preadditive

variable [Preadditive C] [MonoidalPreadditive C]

/-- The tensor product over `A` of right modules is additive in each variable. -/
instance monoidalPreadditive : MonoidalPreadditive (RightMod A) where
  whiskerLeft_zero {M N₁ N₂} := hom_ext <| (cancel_epi (tensorπ M N₁)).1 <| by
    rw [tensorπ_whiskerLeft, zero_val, zero_val, MonoidalPreadditive.whiskerLeft_zero, zero_comp,
      comp_zero]
  zero_whiskerRight {N M₁ M₂} := hom_ext <| (cancel_epi (tensorπ M₁ N)).1 <| by
    rw [tensorπ_whiskerRight, zero_val, zero_val, MonoidalPreadditive.zero_whiskerRight,
      zero_comp, comp_zero]
  whiskerLeft_add {M N₁ N₂} f g := hom_ext <| (cancel_epi (tensorπ M N₁)).1 <| by
    rw [tensorπ_whiskerLeft, add_val, add_val, MonoidalPreadditive.whiskerLeft_add,
      Preadditive.add_comp, Preadditive.comp_add, tensorπ_whiskerLeft, tensorπ_whiskerLeft]
  add_whiskerRight {N M₁ M₂} f g := hom_ext <| (cancel_epi (tensorπ M₁ N)).1 <| by
    rw [tensorπ_whiskerRight, add_val, add_val, MonoidalPreadditive.add_whiskerRight,
      Preadditive.add_comp, Preadditive.comp_add, tensorπ_whiskerRight, tensorπ_whiskerRight]

variable (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C]

/-- The tensor product over `A` of right modules is `k`-linear in each variable. -/
instance monoidalLinear : MonoidalLinear k (RightMod A) where
  whiskerLeft_smul M {N₁ N₂} r f := hom_ext <| (cancel_epi (tensorπ M N₁)).1 <| by
    rw [tensorπ_whiskerLeft, smul_val, smul_val, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, Linear.comp_smul, tensorπ_whiskerLeft]
  smul_whiskerRight r {M₁ M₂} f N := hom_ext <| (cancel_epi (tensorπ M₁ N)).1 <| by
    rw [tensorπ_whiskerRight, smul_val, smul_val, MonoidalLinear.smul_whiskerRight,
      Linear.smul_comp, Linear.comp_smul, tensorπ_whiskerRight]

end Preadditive

end RightMod

end TensorCat
