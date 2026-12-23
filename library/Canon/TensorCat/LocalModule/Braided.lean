import Canon.Lemmas.TensorCat.LocalModule.Action
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# The braided monoidal category of local modules over a commutative algebra

Let `A` be a commutative algebra in a braided monoidal category `C` that has coequalizers
preserved by the tensor product in each variable.  The tensor product `M ⊗_A N` of two local
`A`-modules is the coequalizer of two maps `M ⊗ A ⊗ N ⟶ M ⊗ N`: in one `A` acts on `M`, in the
other it is braided across `N` (`A ⊗ N ⟶ N ⊗ A`) and acts on `N`.  With this tensor product
and the unit object `A` the local modules form a monoidal category, and the braiding
`M ⊗ N ⟶ N ⊗ M` of `C` induces isomorphisms `M ⊗_A N ≅ N ⊗_A M` that make it a braided
monoidal category.

The coherence laws are those of Mathlib's bicategory of algebras and bimodules
(`Bimod.monBicategory`): a local module is an `A`-`A`-bimodule through the left action above,
this embedding is full and faithful, and the associator and the unitors of local modules are
the ones of bimodules.

The monoidal structure `LocalMod.monoidal` and the braiding `LocalMod.braided` on it are
built first; the braided monoidal category is the pair `LocalMod.braidedMonoidal A` of the two,
and the instances `MonoidalCategory (LocalMod A)` and `BraidedCategory (LocalMod A)` are its
components.

## Main definitions

* `TensorCat.LocalMod.unit A`: the algebra `A` as a local module over itself.
* `TensorCat.LocalMod.tensor M N`: the tensor product `M ⊗_A N`.
* `TensorCat.LocalMod.tensorπ M N`: the projection `M ⊗ N ⟶ M ⊗_A N` of the underlying objects.
* `TensorCat.LocalMod.tensorDesc f h`: the morphism out of `M ⊗_A N` induced by a morphism
  `f` out of `M ⊗ N` that does not see which of `M` and `N` the algebra acts on.
* `TensorCat.LocalMod.braiding M N`: the isomorphism `M ⊗_A N ≅ N ⊗_A M` induced by the braiding
  of `C`.
* `TensorCat.LocalMod.braidedMonoidal A`: the braided monoidal category of local modules.
* `TensorCat.LocalMod.forgetLaxMonoidal`: the forgetful functor to `C` with the unit of `A` and
  the projections `M ⊗ N ⟶ M ⊗_A N` as comparison maps.
-/

universe v u

open CategoryTheory MonoidalCategory BraidedCategory Limits

namespace TensorCat

namespace LocalMod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A] [IsCommMonObj A]

/-- The `A`-`A`-bimodule underlying a local module: the right action is the given one, the left
action is the braiding `A ⊗ M ⟶ M ⊗ A` followed by the right action. -/
abbrev toBimod (M : LocalMod A) : Bimod (Mon.mk A) (Mon.mk A) where
  X := M.X
  actLeft := (β_ A M.X).hom ≫ M.act
  one_actLeft := lact_one M
  left_assoc := lact_mul M
  actRight := M.act
  actRight_one := M.act_one
  right_assoc := M.act_mul
  middle_assoc := lact_act M

set_option linter.unusedSimpArgs false in
/-- The left action of the bimodule of a local module is the braiding `A ⊗ M ⟶ M ⊗ A` followed
by the right action; on a local module the inverse braiding `M ⊗ A ⟶ A ⊗ M` gives the same
left action, and the proof allows for either. -/
theorem toBimod_actLeft (M : LocalMod A) : M.toBimod.actLeft = (β_ A M.X).hom ≫ M.act := by
  simp only [toBimod, ← lact_eq_inv]

/-- A morphism of local modules, as a morphism of the underlying bimodules. -/
abbrev toBimodHom {M N : LocalMod A} (f : M ⟶ N) : M.toBimod ⟶ N.toBimod where
  hom := f.1
  left_act_hom := by
    rw [toBimod_actLeft, toBimod_actLeft]
    exact hom_lact f
  right_act_hom := f.2

variable (A) in
/-- The functor from local modules to `A`-`A`-bimodules. -/
def bimodFunctor : LocalMod A ⥤ Bimod (Mon.mk A) (Mon.mk A) where
  obj M := M.toBimod
  map f := toBimodHom f

variable (A) in
/-- The functor from local modules to bimodules is full and faithful: a morphism of the
underlying bimodules is a morphism of right modules. -/
def bimodFullyFaithful : (bimodFunctor A).FullyFaithful where
  preimage f := ⟨f.hom, f.right_act_hom⟩

instance bimodFunctor_faithful : (bimodFunctor A).Faithful :=
  (bimodFullyFaithful A).faithful

open MonObj in
/-- A commutative algebra `A` as a local module over itself, the action being the
multiplication. -/
def unit (A : C) [MonObj A] [IsCommMonObj A] : LocalMod A where
  X := A
  act := μ[A]
  act_one := MonObj.mul_one A
  act_mul := by rw [MonObj.mul_assoc, Iso.inv_hom_id_assoc]
  act_local := by rw [IsCommMonObj.mul_comm, IsCommMonObj.mul_comm]

variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The projection onto the coequalizer underlying the tensor product of the bimodules of two
local modules. -/
noncomputable abbrev bimodπ (M N : LocalMod A) :
    M.X ⊗ N.X ⟶ Bimod.TensorBimod.X M.toBimod N.toBimod :=
  coequalizer.π (M.toBimod.actRight ▷ N.toBimod.X)
    ((α_ M.toBimod.X A N.toBimod.X).hom ≫ M.toBimod.X ◁ N.toBimod.actLeft)

omit [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
theorem bimodπ_condition (M N : LocalMod A) :
    M.act ▷ N.X ≫ bimodπ M N =
      (α_ M.X A N.X).hom ≫ M.X ◁ ((β_ A N.X).hom ≫ N.act) ≫ bimodπ M N := by
  rw [← toBimod_actLeft]
  exact (coequalizer.condition (M.toBimod.actRight ▷ N.toBimod.X)
    ((α_ M.toBimod.X A N.toBimod.X).hom ≫ M.toBimod.X ◁ N.toBimod.actLeft)).trans
      (Category.assoc _ _ _)

omit [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)] in
theorem bimodπ_act (M N : LocalMod A) :
    bimodπ M N ▷ A ≫ Bimod.TensorBimod.actRight M.toBimod N.toBimod =
      (α_ M.X N.X A).hom ≫ M.X ◁ N.act ≫ bimodπ M N :=
  Bimod.TensorBimod.π_tensor_id_actRight M.toBimod N.toBimod

omit [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
theorem bimodπ_actLeft (M N : LocalMod A) :
    A ◁ bimodπ M N ≫ Bimod.TensorBimod.actLeft M.toBimod N.toBimod =
      (α_ A M.X N.X).inv ≫ ((β_ A M.X).hom ≫ M.act) ▷ N.X ≫ bimodπ M N := by
  rw [← toBimod_actLeft]
  exact Bimod.TensorBimod.whiskerLeft_π_actLeft M.toBimod N.toBimod

/-- The left action of `A` on the tensor product of the bimodules of two local modules is the
braiding followed by the right action. -/
theorem tensor_actLeft (M N : LocalMod A) :
    Bimod.TensorBimod.actLeft M.toBimod N.toBimod =
      (β_ A (Bimod.TensorBimod.X M.toBimod N.toBimod)).hom ≫
        Bimod.TensorBimod.actRight M.toBimod N.toBimod := by
  have : Epi (A ◁ bimodπ M N) := inferInstanceAs (Epi ((tensorLeft A).map (coequalizer.π _ _)))
  rw [← cancel_epi (A ◁ bimodπ M N), bimodπ_actLeft, braiding_naturality_right_assoc,
    bimodπ_act, braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, comp_whiskerRight]
  rw [bimodπ_condition]
  simp

omit [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)] in
/-- The tensor product over `A` of two local modules is local. -/
theorem tensor_local (M N : LocalMod A) :
    (β_ (Bimod.TensorBimod.X M.toBimod N.toBimod) A).hom ≫
        (β_ A (Bimod.TensorBimod.X M.toBimod N.toBimod)).hom ≫
        Bimod.TensorBimod.actRight M.toBimod N.toBimod =
      Bimod.TensorBimod.actRight M.toBimod N.toBimod := by
  have : Epi (bimodπ M N ▷ A) := inferInstanceAs (Epi ((tensorRight A).map (coequalizer.π _ _)))
  rw [← cancel_epi (bimodπ M N ▷ A), braiding_naturality_left_assoc,
    braiding_naturality_right_assoc, bimodπ_act, braiding_tensor_left_hom,
    braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  have h1 := bimodπ_condition M N
  simp only [whiskerLeft_comp, Category.assoc] at h1
  rw [← h1, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc, M.act_local,
    h1]
  simp only [Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, Category.assoc, N.act_local]

/-- The tensor product `M ⊗_A N` of two local modules over a commutative algebra `A`.  Its
underlying object is the coequalizer of two morphisms `(M ⊗ A) ⊗ N ⟶ M ⊗ N`: the first lets
`A` act on `M`; the second reassociates to `M ⊗ (A ⊗ N)`, passes `A` across `N` by the braiding
`A ⊗ N ⟶ N ⊗ A`, and lets `A` act on `N`.  On the coequalizer `A` acts through `N`: the
action is the morphism induced by `(M ⊗ N) ⊗ A ⟶ M ⊗ (N ⊗ A) ⟶ M ⊗ N`.

By locality of `N` the inverse braiding `c_{N,A}⁻¹` gives the same left action on the second
factor. -/
noncomputable def tensor (M N : LocalMod A) : LocalMod A where
  X := coequalizer (M.act ▷ N.X) ((α_ M.X A N.X).hom ≫ M.X ◁ N.toBimod.actLeft)
  act := Bimod.TensorBimod.actRight M.toBimod N.toBimod
  act_one := Bimod.TensorBimod.actRight_one' M.toBimod N.toBimod
  act_mul := Bimod.TensorBimod.right_assoc' M.toBimod N.toBimod
  act_local := tensor_local M N

/-- The monoidal category of bimodules over a monoid object `R`: the endomorphisms of `R` in
Mathlib's bicategory of monoid objects and bimodules. -/
@[instance_reducible]
noncomputable def bimodMonoidal (R : Mon C) : MonoidalCategory (Bimod R R) :=
  letI : Bicategory (Mon C) := Bimod.monBicategory
  inferInstanceAs (MonoidalCategory (EndMonoidal R))

section Induced

attribute [local instance] bimodMonoidal

/-- The tensor product of the bimodules of two local modules is the bimodule of their tensor
product: the underlying objects and the right actions are the same, and the left actions agree
by `tensor_actLeft`. -/
noncomputable def bimodTensorIso (M N : LocalMod A) :
    M.toBimod ⊗ N.toBimod ≅ (tensor M N).toBimod :=
  Bimod.isoOfIso (Iso.refl _)
    (((Category.comp_id _).trans
        ((tensor_actLeft M N).trans (toBimod_actLeft (tensor M N)).symm)).trans
      ((congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.id_comp _)).symm)
    ((Category.comp_id _).trans
      ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)).symm)

/-- The unit bimodule is the bimodule of the unit local module: the left action of the latter
is the multiplication by commutativity. -/
noncomputable def bimodUnitIso : 𝟙_ (Bimod (Mon.mk A) (Mon.mk A)) ≅ (unit A).toBimod :=
  Bimod.isoOfIso (Iso.refl _)
    (((Category.comp_id _).trans
        ((IsCommMonObj.mul_comm A).symm.trans (toBimod_actLeft (unit A)).symm)).trans
      ((congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.id_comp _)).symm)
    ((Category.comp_id _).trans
      ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)).symm)

/-- The tensor product `M ⊗_A f` of a local module and a morphism of local modules: the
morphism induced by `M ⊗ f` on the coequalizers. -/
noncomputable def whiskerLeft (M : LocalMod A) {N₁ N₂ : LocalMod A} (f : N₁ ⟶ N₂) :
    tensor M N₁ ⟶ tensor M N₂ :=
  ⟨(Bimod.whiskerLeft M.toBimod (toBimodHom f)).hom,
    (Bimod.whiskerLeft M.toBimod (toBimodHom f)).right_act_hom⟩

/-- The tensor product `f ⊗_A N` of a morphism of local modules and a local module: the
morphism induced by `f ⊗ N` on the coequalizers. -/
noncomputable def whiskerRight {M₁ M₂ : LocalMod A} (f : M₁ ⟶ M₂) (N : LocalMod A) :
    tensor M₁ N ⟶ tensor M₂ N :=
  ⟨(Bimod.whiskerRight (toBimodHom f) N.toBimod).hom,
    (Bimod.whiskerRight (toBimodHom f) N.toBimod).right_act_hom⟩

/-- The associator `(M ⊗_A N) ⊗_A K ≅ M ⊗_A (N ⊗_A K)` of local modules: the associator of
the underlying bimodules.  It is induced by the associator of `C`, see `tensorπ_associator`. -/
noncomputable def associator (M N K : LocalMod A) :
    tensor (tensor M N) K ≅ tensor M (tensor N K) :=
  (bimodFullyFaithful A).preimageIso
    (((bimodTensorIso (tensor M N) K).symm ≪≫
        ((bimodTensorIso M N).symm ⊗ᵢ Iso.refl K.toBimod)) ≪≫
      α_ M.toBimod N.toBimod K.toBimod ≪≫
      ((Iso.refl M.toBimod ⊗ᵢ bimodTensorIso N K) ≪≫ bimodTensorIso M (tensor N K)))

/-- The left unitor `A ⊗_A M ≅ M` of local modules: the left unitor of the underlying
bimodules.  It is induced by the left action `A ⊗ M ⟶ M`, see `tensorπ_leftUnitor`. -/
noncomputable def leftUnitor (M : LocalMod A) : tensor (unit A) M ≅ M :=
  (bimodFullyFaithful A).preimageIso
    (((bimodTensorIso (unit A) M).symm ≪≫ (bimodUnitIso.symm ⊗ᵢ Iso.refl M.toBimod)) ≪≫
      λ_ M.toBimod)

/-- The right unitor `M ⊗_A A ≅ M` of local modules: the right unitor of the underlying
bimodules.  It is induced by the action `M ⊗ A ⟶ M`, see `tensorπ_rightUnitor`. -/
noncomputable def rightUnitor (M : LocalMod A) : tensor M (unit A) ≅ M :=
  (bimodFullyFaithful A).preimageIso
    (((bimodTensorIso M (unit A)).symm ≪≫ (Iso.refl M.toBimod ⊗ᵢ bimodUnitIso.symm)) ≪≫
      ρ_ M.toBimod)

/-- The tensor product `⊗_A`, the unit object `A`, the associator and the unitors of local
modules. -/
@[instance_reducible]
noncomputable def monoidalCategoryStruct : MonoidalCategoryStruct (LocalMod A) where
  tensorObj := tensor
  whiskerLeft := whiskerLeft
  whiskerRight := whiskerRight
  tensorUnit := unit A
  associator := associator
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor

attribute [local instance] monoidalCategoryStruct

/-- The functor to bimodules carries the tensor product, the unit, the associator and the
unitors of local modules to those of bimodules. -/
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


/-- The monoidal structure on local modules: the tensor product is `⊗_A` (`tensor`), the unit
object is `A` with its multiplication (`unit A`), and the associator and the unitors are those
of `A`-`A`-bimodules, a local module being a bimodule through the braiding. -/
@[instance_reducible]
noncomputable def monoidal : MonoidalCategory (LocalMod A) :=
  Monoidal.induced (bimodFunctor A) inducingData

end Induced

section Braiding

attribute [local instance] monoidal

/-- The projection `M ⊗ N ⟶ M ⊗_A N` from the tensor product in `C` of the underlying objects
of two local modules onto the underlying object of their tensor product over `A`. -/
noncomputable def tensorπ (M N : LocalMod A) : M.X ⊗ N.X ⟶ (M ⊗ N).X :=
  coequalizer.π (M.act ▷ N.X) ((α_ M.X A N.X).hom ≫ M.X ◁ N.toBimod.actLeft)

/-- The morphism out of `M ⊗_A N` induced by a morphism `f` out of `M ⊗ N` that gives the same
result whether `A` acts on `M` from the right or on `N` from the left. -/
noncomputable def tensorDesc {M N : LocalMod A} {Z : C} (f : M.X ⊗ N.X ⟶ Z)
    (h : M.act ▷ N.X ≫ f = (α_ M.X A N.X).hom ≫ M.X ◁ ((β_ A N.X).hom ≫ N.act) ≫ f) :
    (M ⊗ N).X ⟶ Z :=
  coequalizer.desc f (by
    rw [toBimod_actLeft, Category.assoc]
    exact h)

/-- The projection equalizes the right action on the first factor and the left action on the
second. -/
theorem tensorπ_condition (M N : LocalMod A) :
    M.act ▷ N.X ≫ tensorπ M N =
      (α_ M.X A N.X).hom ≫ M.X ◁ ((β_ A N.X).hom ≫ N.act) ≫ tensorπ M N := by
  rw [← toBimod_actLeft]
  exact (coequalizer.condition _ _).trans (Category.assoc _ _ _)

instance epi_tensorπ (M N : LocalMod A) : Epi (tensorπ M N) :=
  inferInstanceAs (Epi (coequalizer.π _ _))

instance epi_whiskerLeft_tensorπ (M N : LocalMod A) (Z : C) : Epi (Z ◁ tensorπ M N) :=
  inferInstanceAs (Epi ((tensorLeft Z).map (coequalizer.π _ _)))

instance epi_tensorπ_whiskerRight (M N : LocalMod A) (Z : C) : Epi (tensorπ M N ▷ Z) :=
  inferInstanceAs (Epi ((tensorRight Z).map (coequalizer.π _ _)))

/-- The morphism induced on the tensor product restricts to the given one. -/
@[reassoc (attr := simp)]
theorem tensorπ_desc {M N : LocalMod A} {Z : C} (f : M.X ⊗ N.X ⟶ Z)
    (h : M.act ▷ N.X ≫ f = (α_ M.X A N.X).hom ≫ M.X ◁ ((β_ A N.X).hom ≫ N.act) ≫ f) :
    tensorπ M N ≫ tensorDesc f h = f :=
  coequalizer.π_desc _ _

/-- The algebra acts on `M ⊗_A N` through the second factor. -/
@[reassoc]
theorem tensorπ_act (M N : LocalMod A) :
    tensorπ M N ▷ A ≫ (M ⊗ N).act = (α_ M.X N.X A).hom ≫ M.X ◁ N.act ≫ tensorπ M N :=
  Bimod.TensorBimod.π_tensor_id_actRight M.toBimod N.toBimod

/-- `M ⊗_A f` is induced by `M ⊗ f`. -/
@[reassoc]
theorem tensorπ_whiskerLeft (M : LocalMod A) {N₁ N₂ : LocalMod A} (f : N₁ ⟶ N₂) :
    tensorπ M N₁ ≫ (M ◁ f).1 = M.X ◁ f.1 ≫ tensorπ M N₂ :=
  (ι_colimMap _ _).trans rfl

/-- `f ⊗_A N` is induced by `f ⊗ N`. -/
@[reassoc]
theorem tensorπ_whiskerRight {M₁ M₂ : LocalMod A} (f : M₁ ⟶ M₂) (N : LocalMod A) :
    tensorπ M₁ N ≫ (f ▷ N).1 = f.1 ▷ N.X ≫ tensorπ M₂ N :=
  (ι_colimMap _ _).trans rfl

/-- `f ⊗_A g` is induced by `f ⊗ g`. -/
@[reassoc]
theorem tensorπ_tensorHom {M₁ M₂ N₁ N₂ : LocalMod A} (f : M₁ ⟶ M₂) (g : N₁ ⟶ N₂) :
    tensorπ M₁ N₁ ≫ (f ⊗ₘ g).1 = (f.1 ⊗ₘ g.1) ≫ tensorπ M₂ N₂ := by
  rw [MonoidalCategory.tensorHom_def, comp_val, tensorπ_whiskerRight_assoc, tensorπ_whiskerLeft,
    MonoidalCategory.tensorHom_def, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The associator of local modules is induced by the associator of the ambient category. -/
@[reassoc]
theorem tensorπ_associator (M N K : LocalMod A) :
    tensorπ M N ▷ K.X ≫ tensorπ (M ⊗ N) K ≫ (α_ M N K).hom.1 =
      (α_ M.X N.X K.X).hom ≫ M.X ◁ tensorπ N K ≫ tensorπ M (N ⊗ K) := by
  let _ := bimodMonoidal (C := C)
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

/-- The inverse associator of local modules is induced by the inverse associator of the
ambient category. -/
@[reassoc]
theorem tensorπ_associator_inv (M N K : LocalMod A) :
    M.X ◁ tensorπ N K ≫ tensorπ M (N ⊗ K) ≫ (α_ M N K).inv.1 =
      (α_ M.X N.X K.X).inv ≫ tensorπ M N ▷ K.X ≫ tensorπ (M ⊗ N) K := by
  rw [← cancel_epi (α_ M.X N.X K.X).hom, Iso.hom_inv_id_assoc, ← tensorπ_associator_assoc,
    ← comp_val, Iso.hom_inv_id, id_val, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The left unitor of local modules is induced by the left action. -/
@[reassoc]
theorem tensorπ_leftUnitor (M : LocalMod A) :
    tensorπ (𝟙_ (LocalMod A)) M ≫ (λ_ M).hom.1 = (β_ A M.X).hom ≫ M.act := by
  let _ := bimodMonoidal (C := C)
  have h := congrArg Bimod.Hom.hom ((inducingData (A := A)).leftUnitor_eq M)
  simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, tensorHom_id] at h
  have h' : (λ_ M).hom.1 =
      (𝟙 _ ≫ (Bimod.whiskerRight (bimodUnitIso (A := A)).inv M.toBimod).hom) ≫
        Bimod.LeftUnitorBimod.hom M.toBimod := h
  have ha : tensorπ (𝟙_ (LocalMod A)) M ≫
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
  exact hb.trans (toBimod_actLeft M)

set_option backward.isDefEq.respectTransparency false in
/-- The right unitor of local modules is induced by the action. -/
@[reassoc]
theorem tensorπ_rightUnitor (M : LocalMod A) :
    tensorπ M (𝟙_ (LocalMod A)) ≫ (ρ_ M).hom.1 = M.act := by
  let _ := bimodMonoidal (C := C)
  have h := congrArg Bimod.Hom.hom ((inducingData (A := A)).rightUnitor_eq M)
  simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, id_tensorHom] at h
  have h' : (ρ_ M).hom.1 =
      (𝟙 _ ≫ (Bimod.whiskerLeft M.toBimod (bimodUnitIso (A := A)).inv).hom) ≫
        Bimod.RightUnitorBimod.hom M.toBimod := h
  have ha : tensorπ M (𝟙_ (LocalMod A)) ≫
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

/-- The braiding followed by the projection does not see on which factor the algebra acts. -/
theorem braid_condition (M N : LocalMod A) :
    M.act ▷ N.X ≫ (β_ M.X N.X).hom ≫ tensorπ N M =
      (α_ M.X A N.X).hom ≫ M.X ◁ ((β_ A N.X).hom ≫ N.act) ≫
        (β_ M.X N.X).hom ≫ tensorπ N M := by
  have hM : N.X ◁ M.act ≫ tensorπ N M =
      N.X ◁ (β_ M.X A).hom ≫ (α_ N.X A M.X).inv ≫ N.act ▷ M.X ≫ tensorπ N M := by
    rw [tensorπ_condition N M, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, M.act_local]
  rw [braiding_naturality_left_assoc, hM, whiskerLeft_comp, Category.assoc,
    braiding_naturality_right_assoc, braiding_tensor_left_hom, braiding_tensor_right_hom]
  simp only [Category.assoc]

/-- The inverse braiding followed by the projection does not see on which factor the algebra
acts. -/
theorem braid_inv_condition (M N : LocalMod A) :
    N.act ▷ M.X ≫ (β_ M.X N.X).inv ≫ tensorπ M N =
      (α_ N.X A M.X).hom ≫ N.X ◁ ((β_ A M.X).hom ≫ M.act) ≫
        (β_ M.X N.X).inv ≫ tensorπ M N := by
  have hN : M.X ◁ N.act ≫ tensorπ M N =
      M.X ◁ (β_ A N.X).inv ≫ (α_ M.X A N.X).inv ≫ M.act ▷ N.X ≫ tensorπ M N := by
    rw [tensorπ_condition M N, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
      Iso.inv_hom_id_assoc]
  rw [braiding_inv_naturality_left_assoc, hN, lact_eq_inv M, whiskerLeft_comp, Category.assoc,
    braiding_inv_naturality_right_assoc, braiding_tensor_left_inv, braiding_tensor_right_inv]
  simp only [Category.assoc]

/-- A morphism `M ⊗_A N ⟶ N ⊗_A M` induced by the braiding commutes with the actions. -/
theorem braid_hom_act {M N : LocalMod A} (g : (M ⊗ N).X ⟶ (N ⊗ M).X)
    (hg : tensorπ M N ≫ g = (β_ M.X N.X).hom ≫ tensorπ N M) :
    (M ⊗ N).act ≫ g = g ▷ A ≫ (N ⊗ M).act := by
  rw [← cancel_epi (tensorπ M N ▷ A), tensorπ_act_assoc, hg, ← comp_whiskerRight_assoc, hg,
    comp_whiskerRight, Category.assoc, tensorπ_act, braiding_naturality_right_assoc,
    tensorπ_condition N M, braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
  rw [← whiskerLeft_comp_assoc, M.act_local]

/-- The morphisms induced by the braiding and by its inverse are inverse to each other. -/
theorem braid_hom_inv {M N : LocalMod A} (g : (M ⊗ N).X ⟶ (N ⊗ M).X)
    (g' : (N ⊗ M).X ⟶ (M ⊗ N).X)
    (hg : tensorπ M N ≫ g = (β_ M.X N.X).hom ≫ tensorπ N M)
    (hg' : tensorπ N M ≫ g' = (β_ M.X N.X).inv ≫ tensorπ M N) :
    g ≫ g' = 𝟙 _ ∧ g' ≫ g = 𝟙 _ := by
  constructor
  · rw [← cancel_epi (tensorπ M N), reassoc_of% hg, hg', Iso.hom_inv_id_assoc,
      Category.comp_id]
  · rw [← cancel_epi (tensorπ N M), reassoc_of% hg', hg, Iso.inv_hom_id_assoc,
      Category.comp_id]

section Family

variable (b : ∀ M N : LocalMod A, M ⊗ N ⟶ N ⊗ M)
variable (hb : ∀ M N : LocalMod A,
  tensorπ M N ≫ (b M N).1 = (β_ M.X N.X).hom ≫ tensorπ N M)

include hb

/-- Morphisms induced by the braiding are natural in the first variable. -/
theorem braid_naturality_left {M M' : LocalMod A} (f : M ⟶ M') (N : LocalMod A) :
    f ▷ N ≫ b M' N = b M N ≫ N ◁ f := by
  apply hom_ext
  rw [← cancel_epi (tensorπ M N), comp_val, comp_val, tensorπ_whiskerRight_assoc, hb,
    reassoc_of% hb, tensorπ_whiskerLeft, braiding_naturality_left_assoc]

/-- Morphisms induced by the braiding are natural in the second variable. -/
theorem braid_naturality_right (M : LocalMod A) {N N' : LocalMod A} (f : N ⟶ N') :
    M ◁ f ≫ b M N' = b M N ≫ f ▷ M := by
  apply hom_ext
  rw [← cancel_epi (tensorπ M N), comp_val, comp_val, tensorπ_whiskerLeft_assoc, hb,
    reassoc_of% hb, tensorπ_whiskerRight, braiding_naturality_right_assoc]

/-- Morphisms induced by the braiding satisfy the first hexagon identity. -/
theorem braid_hexagon_forward (M N K : LocalMod A) :
    (α_ M N K).hom ≫ b M (N ⊗ K) ≫ (α_ N K M).hom =
      b M N ▷ K ≫ (α_ N M K).hom ≫ N ◁ b M K := by
  apply hom_ext
  rw [← cancel_epi (tensorπ (M ⊗ N) K), ← cancel_epi (tensorπ M N ▷ K.X)]
  simp only [comp_val]
  rw [tensorπ_associator_assoc, reassoc_of% hb, braiding_naturality_right_assoc,
    tensorπ_associator, tensorπ_whiskerRight_assoc, ← comp_whiskerRight_assoc, hb,
    comp_whiskerRight, Category.assoc, tensorπ_associator_assoc, tensorπ_whiskerLeft,
    ← whiskerLeft_comp_assoc, hb, whiskerLeft_comp, Category.assoc,
    ← hexagon_forward_assoc]

/-- Morphisms induced by the braiding satisfy the second hexagon identity. -/
theorem braid_hexagon_reverse (M N K : LocalMod A) :
    (α_ M N K).inv ≫ b (M ⊗ N) K ≫ (α_ K M N).inv =
      M ◁ b N K ≫ (α_ M K N).inv ≫ b M K ▷ N := by
  apply hom_ext
  rw [← cancel_epi (tensorπ M (N ⊗ K)), ← cancel_epi (M.X ◁ tensorπ N K)]
  simp only [comp_val]
  rw [tensorπ_associator_inv_assoc, reassoc_of% hb, braiding_naturality_left_assoc,
    tensorπ_associator_inv, tensorπ_whiskerLeft_assoc, ← whiskerLeft_comp_assoc, hb,
    whiskerLeft_comp, Category.assoc, tensorπ_associator_inv_assoc, tensorπ_whiskerRight,
    ← comp_whiskerRight_assoc, hb, comp_whiskerRight, Category.assoc,
    ← hexagon_reverse_assoc]

end Family

/-- The isomorphism `M ⊗_A N ≅ N ⊗_A M` of the underlying objects induced by the braiding
`c_{M,N} : M ⊗ N ≅ N ⊗ M` of the ambient category; its inverse is induced by `c_{M,N}⁻¹`. -/
noncomputable def braidingX (M N : LocalMod A) : (M ⊗ N).X ≅ (N ⊗ M).X where
  hom := tensorDesc ((β_ M.X N.X).hom ≫ tensorπ N M) (braid_condition M N)
  inv := tensorDesc ((β_ M.X N.X).inv ≫ tensorπ M N) (braid_inv_condition M N)
  hom_inv_id := (braid_hom_inv _ _ (tensorπ_desc _ (braid_condition M N))
    (tensorπ_desc _ (braid_inv_condition M N))).1
  inv_hom_id := (braid_hom_inv _ _ (tensorπ_desc _ (braid_condition M N))
    (tensorπ_desc _ (braid_inv_condition M N))).2

/-- The braiding of local modules: the isomorphism `M ⊗_A N ≅ N ⊗_A M` induced on the
coequalizers by the braiding `c_{M,N} : M ⊗ N ≅ N ⊗ M` of the ambient category. -/
noncomputable def braiding (M N : LocalMod A) : M ⊗ N ≅ N ⊗ M :=
  isoMk (braidingX M N) (braid_hom_act _ (tensorπ_desc _ (braid_condition M N)))

/-- The braiding of local modules is induced by the braiding of the ambient category. -/
theorem tensorπ_braiding (M N : LocalMod A) :
    tensorπ M N ≫ (braiding M N).hom.1 = (β_ M.X N.X).hom ≫ tensorπ N M :=
  tensorπ_desc _ (braid_condition M N)

/-- The braiding on the monoidal structure of local modules: `M ⊗_A N ≅ N ⊗_A M` is the
isomorphism induced by the braiding `c_{M,N}` of the ambient category. -/
@[instance_reducible]
noncomputable def braided : BraidedCategory (LocalMod A) where
  braiding := braiding
  braiding_naturality_right M _ _ f :=
    braid_naturality_right (fun M N => (braiding M N).hom) tensorπ_braiding M f
  braiding_naturality_left f N :=
    braid_naturality_left (fun M N => (braiding M N).hom) tensorπ_braiding f N
  hexagon_forward M N K :=
    braid_hexagon_forward (fun M N => (braiding M N).hom) tensorπ_braiding M N K
  hexagon_reverse M N K :=
    braid_hexagon_reverse (fun M N => (braiding M N).hom) tensorπ_braiding M N K

end Braiding

variable (A) in
/-- The braided monoidal category of local modules over a commutative algebra `A` in a braided
monoidal category with coequalizers preserved by the tensor product: the pair of the monoidal
structure and of the braiding on it.  The tensor product is `M ⊗_A N`, the coequalizer of the
two morphisms `(M ⊗ A) ⊗ N ⟶ M ⊗ N` given by the action on `M` and by the braiding
`A ⊗ N ⟶ N ⊗ A` followed by the action on `N`, with `A` acting through `N`; the unit object is
`A` with its multiplication; the associator and the unitors are those of `A`-`A`-bimodules;
and the braiding `M ⊗_A N ≅ N ⊗_A M` is the one induced by the braiding `c_{M,N}` of the
ambient category.

See more: kirillov-ostrik-ade p.8
See more: lan-kong-wen-modular-extensions p.9
See more: egno-tensor-categories p.229
See more: egno-tensor-categories p.162
Convention: the left action on the second factor uses the braiding `c_{A,N}`; by locality of `N` the inverse braiding `c_{N,A}⁻¹` gives the same left action. -/
@[instance_reducible]
noncomputable def braidedMonoidal :
    (_ : MonoidalCategory (LocalMod A)) × BraidedCategory (LocalMod A) :=
  ⟨monoidal, braided⟩

namespace braidedMonoidal

/-- The monoidal category of local modules: the first component of `braidedMonoidal A`. -/
noncomputable instance instMonoidalCategory : MonoidalCategory (LocalMod A) :=
  (braidedMonoidal A).1

/-- The braiding of the monoidal category of local modules: the second component of
`braidedMonoidal A`. -/
noncomputable instance instBraidedCategory : BraidedCategory (LocalMod A) :=
  (braidedMonoidal A).2

end braidedMonoidal

/-- The forgetful functor from local modules to the ambient category is lax monoidal: the unit
comparison `𝟙 ⟶ A` is the unit of the algebra, and the tensor comparison `M ⊗ N ⟶ M ⊗_A N` is
the projection onto the coequalizer. -/
noncomputable instance forgetLaxMonoidal : (forget A).LaxMonoidal where
  ε := (MonObj.one : 𝟙_ C ⟶ A)
  μ M N := coequalizer.π (M.act ▷ N.X) ((α_ M.X A N.X).hom ≫ M.X ◁ N.toBimod.actLeft)
  μ_natural_left f N := (tensorπ_whiskerRight f N).symm
  μ_natural_right M f := (tensorπ_whiskerLeft M f).symm
  associativity M N K := tensorπ_associator M N K
  left_unitality M := ((congrArg (_ ≫ ·) (tensorπ_leftUnitor M)).trans (lact_one M)).symm
  right_unitality M := ((congrArg (_ ≫ ·) (tensorπ_rightUnitor M)).trans M.act_one).symm

end LocalMod

end TensorCat
