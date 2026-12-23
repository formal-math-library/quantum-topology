/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Algebra/Category/BialgCat/Monoidal.lean
  Copyright (c) 2024 Amelia Livingston. Authors: Amelia Livingston
-/
import Canon.CategoryTheory.Monoidal.Braided.Centered.ModuleCategory
import Canon.CategoryTheory.Monoidal.Braided.Centered.BraidedLift
import Canon.RingTheory.HopfAlgebra.Representation.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# The category of representations of a bialgebra

For an algebra `U` over a field `k`, `BialgebraRep k U` is the category `Rep(U)` of left
`U`-modules of any dimension. A comultiplication and a counit on `U` make it a monoidal category,
over the monoidal category of vector spaces; for a cocommutative `U` it is symmetric.

* `BialgebraRep`, `BialgebraRep.Hom`: representations and their morphisms.
* `BialgebraRep.forget`: the fibre functor to vector spaces.
* `BialgebraRep.restrict`: restriction along an algebra map, monoidal for a bialgebra map.
* `BialgebraRep.IsLocallyFinite`: the locally finite-dimensional representations, a monoidal full
  subcategory.
-/

universe u v

open CategoryTheory MonoidalCategory
open scoped TensorProduct

/-- A representation of a `k`-algebra `U`, that is, a left `U`-module of any dimension: a `k`-space
`V` on which `U` acts through an algebra map `U → End_k V`. These are the objects of `Rep(U)`.

The action is `ρ` and no instance of `Module U`: for a commutative `U` such an instance would let
Mathlib read a tensor product of two representations as one over `U`.

See more: egno-tensor-categories p.109 -/
structure BialgebraRep (k : Type u) (U : Type v) [Field k] [Ring U] [Algebra k U] where
  /-- The underlying vector space. -/
  carrier : Type u
  [instAddCommGroup : AddCommGroup carrier]
  [instModule : Module k carrier]
  /-- The action of `U`. -/
  ρ : U →ₐ[k] Module.End k carrier

namespace BialgebraRep

attribute [instance] instAddCommGroup instModule

section Algebra
variable {k : Type u} {U : Type v} [Field k] [Ring U] [Algebra k U]

/-- The underlying type of a representation. -/
instance coeSort : CoeSort (BialgebraRep k U) (Type u) := ⟨carrier⟩

/-- A morphism of `Rep(U)`: a `U`-linear map, that is, a `k`-linear map that commutes with the
actions.

See more: egno-tensor-categories p.109 -/
@[ext]
structure Hom (X Y : BialgebraRep k U) where
  /-- The underlying `k`-linear map. -/
  toLinearMap : X →ₗ[k] Y
  /-- `U`-linearity: `f (a • x) = a • f x`. -/
  comm (a : U) : toLinearMap ∘ₗ X.ρ a = Y.ρ a ∘ₗ toLinearMap

/-- `Rep(U)`: all representations of `U` and `U`-linear maps. -/
instance category : Category (BialgebraRep k U) where
  Hom := Hom
  id X := ⟨LinearMap.id, fun _ => by rw [LinearMap.id_comp, LinearMap.comp_id]⟩
  comp {X Y Z} (f : Hom X Y) (g : Hom Y Z) := ⟨g.toLinearMap ∘ₗ f.toLinearMap, fun _ => by
    rw [LinearMap.comp_assoc, f.comm, ← LinearMap.comp_assoc, g.comm, LinearMap.comp_assoc]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The intertwiners `X → Y`, as a `k`-subspace of `X →ₗ[k] Y`: the morphisms `X ⟶ Y`. -/
def intertwiners (X Y : BialgebraRep k U) : Submodule k (X →ₗ[k] Y) where
  carrier := {f | ∀ a, f ∘ₗ X.ρ a = Y.ρ a ∘ₗ f}
  add_mem' {f g} hf hg a := by rw [LinearMap.add_comp, LinearMap.comp_add, hf a, hg a]
  zero_mem' a := by rw [LinearMap.zero_comp, LinearMap.comp_zero]
  smul_mem' c f hf a := by rw [LinearMap.smul_comp, LinearMap.comp_smul, hf a]

/-- Morphisms add and subtract as intertwiners: `(f + g) x = f x + g x`. -/
instance preadditive : Preadditive (BialgebraRep k U) where
  homGroup X Y := Equiv.addCommGroup (β := intertwiners X Y)
    ⟨fun f => ⟨f.toLinearMap, f.comm⟩, fun f => ⟨f.1, f.2⟩, fun _ => rfl, fun _ => rfl⟩
  add_comp _ _ _ _ _ _ := Hom.ext (LinearMap.comp_add _ _ _)
  comp_add _ _ _ _ _ _ := Hom.ext (LinearMap.add_comp _ _ _)

/-- `Rep(U)` is `k`-linear: `c • f` is the intertwiner `x ↦ c • f x`. -/
instance linear : Linear k (BialgebraRep k U) where
  homModule X Y := Equiv.module k (α := X ⟶ Y) (β := intertwiners X Y)
    ⟨fun f => ⟨f.toLinearMap, f.comm⟩, fun f => ⟨f.1, f.2⟩, fun _ => rfl, fun _ => rfl⟩
  smul_comp _ _ _ _ _ _ := Hom.ext (LinearMap.comp_smul _ _ _)
  comp_smul _ _ _ _ _ _ := Hom.ext (LinearMap.smul_comp _ _ _)

/-- The isomorphism of representations given by a `k`-linear equivalence that commutes with the
actions. -/
def isoMk {X Y : BialgebraRep k U} (e : X ≃ₗ[k] Y)
    (h : ∀ a, e.toLinearMap ∘ₗ X.ρ a = Y.ρ a ∘ₗ e.toLinearMap) : X ≅ Y where
  hom := ⟨e.toLinearMap, fun _ => h _⟩
  inv := ⟨e.symm.toLinearMap, fun _ => by rw [LinearEquiv.toLinearMap_symm_comp_eq,
    ← LinearMap.comp_assoc, LinearEquiv.eq_comp_toLinearMap_symm, h]⟩
  hom_inv_id := Hom.ext (LinearMap.ext e.symm_apply_apply)
  inv_hom_id := Hom.ext (LinearMap.ext e.apply_symm_apply)

variable (k U) in
/-- The forgetful functor `Forget : Rep(U) → Vec` to `k`-vector spaces. -/
@[simps] def forget : BialgebraRep k U ⥤ ModuleCat.{u} k where
  obj X := ModuleCat.of k X
  map f := ModuleCat.ofHom f.toLinearMap

/-- The forgetful functor is faithful. -/
instance forget_faithful : (forget k U).Faithful :=
  ⟨fun h => Hom.ext (congrArg ModuleCat.Hom.hom h)⟩

end Algebra

section Bialgebra
variable {k : Type u} {U : Type v} [Field k] [Ring U] [Bialgebra k U]

variable (U) in
/-- The trivial representation on a `k`-space `V`: `a` acts by the scalar `ε(a)`; at `V = k` it
is the unit object of `Rep(U)`. -/
noncomputable def trivial (V : Type u) [AddCommGroup V] [Module k V] : BialgebraRep k U where
  carrier := V
  ρ := (Algebra.ofId k (Module.End k V)).comp (Bialgebra.counitAlgHom k U)

/-- The tensor product `X ⊗ Y` over `k`, with `ρ_{X ⊗ Y}(a) = (ρ_X ⊗ ρ_Y)(Δ a)`. -/
noncomputable def tensor (X Y : BialgebraRep k U) : BialgebraRep k U where
  carrier := TensorProduct k X Y
  ρ := (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
    ((Algebra.TensorProduct.map X.ρ Y.ρ).comp (Bialgebra.comulAlgHom k U))

/-- The tensor product of two `U`-linear maps is `U`-linear. -/
theorem map_comp_tensor_ρ {X X' Y Y' : BialgebraRep k U} (f : X ⟶ X') (g : Y ⟶ Y') (a : U) :
    TensorProduct.map f.toLinearMap g.toLinearMap ∘ₗ (X.tensor Y).ρ a =
      (X'.tensor Y').ρ a ∘ₗ TensorProduct.map f.toLinearMap g.toLinearMap := by
  have key (t : TensorProduct k U U) : TensorProduct.map f.toLinearMap g.toLinearMap ∘ₗ
      Module.endTensorEndAlgHom (S := k) (Algebra.TensorProduct.map X.ρ Y.ρ t) =
      Module.endTensorEndAlgHom (S := k) (Algebra.TensorProduct.map X'.ρ Y'.ρ t) ∘ₗ
        TensorProduct.map f.toLinearMap g.toLinearMap := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
    | tmul b c =>
      refine TensorProduct.ext' (R := k) fun (x : X) (y : Y) => ?_
      have hf := LinearMap.congr_fun (f.comm b) x
      have hg := LinearMap.congr_fun (g.comm c) y
      simp only [LinearMap.comp_apply] at hf hg
      simp only [Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply,
        LinearMap.coe_comp, Function.comp_apply, TensorProduct.AlgebraTensorModule.map_tmul,
        TensorProduct.map_tmul, hf, hg]
    | add s t hs ht => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]
  exact key _

/-- The tensor product `f ⊗ g` of two morphisms of representations. -/
noncomputable def tensorHom {X X' Y Y' : BialgebraRep k U} (f : X ⟶ X') (g : Y ⟶ Y') :
    X.tensor Y ⟶ X'.tensor Y' :=
  Hom.mk (TensorProduct.map f.toLinearMap g.toLinearMap) (map_comp_tensor_ρ f g)

section Coherence

open Coalgebra
open Module (endTensorEndAlgHom endTensorEndAlgHom_apply)
open Algebra.TensorProduct (map)

/-- The associator of vector spaces is `U`-linear, by coassociativity. -/
theorem assoc_comp_tensor_ρ (X Y Z : BialgebraRep k U) (a : U) :
    (TensorProduct.assoc k X Y Z).toLinearMap ∘ₗ ((X.tensor Y).tensor Z).ρ a =
      (X.tensor (Y.tensor Z)).ρ a ∘ₗ (TensorProduct.assoc k X Y Z).toLinearMap := by
  let e := (TensorProduct.assoc k X Y Z).toLinearMap
  let A₂ (X Y : BialgebraRep k U) := (endTensorEndAlgHom (S := k)).comp (map X.ρ Y.ρ)
  let Φ := (endTensorEndAlgHom (S := k)).comp (map X.ρ (A₂ Y Z))
  have key (s : U ⊗[k] U) (c : U) : e ∘ₗ endTensorEndAlgHom (S := k) (A₂ X Y s ⊗ₜ Z.ρ c) =
      Φ (TensorProduct.assoc k U U U (s ⊗ₜ c)) ∘ₗ e := by
    induction s using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.zero_tmul, LinearMap.comp_zero,
        LinearMap.zero_comp]
    | add s t hs ht => simp only [map_add, TensorProduct.add_tmul, LinearMap.comp_add,
        LinearMap.add_comp, hs, ht]
    | tmul b b' => exact TensorProduct.ext_threefold fun x y z => rfl
  have hL (t : U ⊗[k] U) : e ∘ₗ endTensorEndAlgHom (S := k)
      (map ((A₂ X Y).comp (Bialgebra.comulAlgHom k U)) Z.ρ t) =
      Φ (TensorProduct.assoc k U U U (comul.rTensor U t)) ∘ₗ e := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
    | add s t hs ht => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]
    | tmul b c => exact key (comul b) c
  have hR (t : U ⊗[k] U) : endTensorEndAlgHom (S := k)
      (map X.ρ ((A₂ Y Z).comp (Bialgebra.comulAlgHom k U)) t) =
      Φ (comul.lTensor U t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul b c => rfl
  have := hL (comul a)
  rw [coassoc_apply, ← hR] at this
  exact this

/-- The left unitor of vector spaces is `U`-linear, by the counit law. -/
theorem lid_comp_tensor_ρ (X : BialgebraRep k U) (a : U) :
    (TensorProduct.lid k X).toLinearMap ∘ₗ ((trivial U k).tensor X).ρ a =
      X.ρ a ∘ₗ (TensorProduct.lid k X).toLinearMap := by
  have key (t : U ⊗[k] U) : (TensorProduct.lid k X).toLinearMap ∘ₗ endTensorEndAlgHom (S := k)
      (map ((Algebra.ofId k (Module.End k k)).comp (Bialgebra.counitAlgHom k U)) X.ρ t) = X.ρ
      (TensorProduct.lid k U (counit.rTensor U t)) ∘ₗ (TensorProduct.lid k X).toLinearMap := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
    | add s t hs ht => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]
    | tmul b c =>
      refine TensorProduct.ext' fun c' x => ?_
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_comp, Function.comp_apply,
        Bialgebra.counitAlgHom_apply, Algebra.ofId_apply, endTensorEndAlgHom_apply,
        LinearMap.coe_comp, LinearEquiv.coe_coe, TensorProduct.AlgebraTensorModule.map_tmul,
        Module.algebraMap_end_apply, smul_eq_mul, TensorProduct.lid_tmul,
        LinearMap.rTensor_tmul, map_smul, LinearMap.coe_smul, Pi.smul_apply, smul_smul]
  have := key (comul a)
  rwa [rTensor_counit_comul, TensorProduct.lid_tmul, one_smul] at this

/-- The right unitor of vector spaces is `U`-linear, by the counit law. -/
theorem rid_comp_tensor_ρ (X : BialgebraRep k U) (a : U) :
    (TensorProduct.rid k X).toLinearMap ∘ₗ (X.tensor (trivial U k)).ρ a =
      X.ρ a ∘ₗ (TensorProduct.rid k X).toLinearMap := by
  have key (t : U ⊗[k] U) : (TensorProduct.rid k X).toLinearMap ∘ₗ endTensorEndAlgHom (S := k)
      (map X.ρ ((Algebra.ofId k (Module.End k k)).comp (Bialgebra.counitAlgHom k U)) t) = X.ρ
      (TensorProduct.rid k U (counit.lTensor U t)) ∘ₗ (TensorProduct.rid k X).toLinearMap := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
    | add s t hs ht => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]
    | tmul b c =>
      refine TensorProduct.ext' fun x c' => ?_
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_comp, Function.comp_apply,
        Bialgebra.counitAlgHom_apply, Algebra.ofId_apply, endTensorEndAlgHom_apply,
        LinearMap.coe_comp, LinearEquiv.coe_coe, TensorProduct.AlgebraTensorModule.map_tmul,
        Module.algebraMap_end_apply, smul_eq_mul, TensorProduct.rid_tmul,
        LinearMap.lTensor_tmul, map_smul, LinearMap.coe_smul, Pi.smul_apply, smul_smul]
  have := key (comul a)
  rwa [lTensor_counit_comul, TensorProduct.rid_tmul, one_smul] at this

end Coherence

/-- The data of the monoidal structure: `tensor`, `trivial U k`, and the associator and unitors of
vector spaces, which are `U`-linear by coassociativity of `Δ` and the counit laws. -/
noncomputable instance monoidalCategoryStruct : MonoidalCategoryStruct (BialgebraRep k U) where
  tensorObj := tensor
  whiskerLeft X _ _ g := tensorHom (𝟙 X) g
  whiskerRight f Y := tensorHom f (𝟙 Y)
  tensorHom := tensorHom
  tensorUnit := trivial U k
  associator X Y Z := isoMk (X := (X.tensor Y).tensor Z) (Y := X.tensor (Y.tensor Z))
    (TensorProduct.assoc k X Y Z) (assoc_comp_tensor_ρ X Y Z)
  leftUnitor X := isoMk (X := (trivial U k).tensor X) (Y := X) (TensorProduct.lid k X)
    (lid_comp_tensor_ρ X)
  rightUnitor X := isoMk (X := X.tensor (trivial U k)) (Y := X) (TensorProduct.rid k X)
    (rid_comp_tensor_ρ X)

variable (k U) in
/-- The forgetful functor sends `⊗`, `𝟙_`, `▷`, `◁`, `α`, `λ`, `ρ` of `Rep(U)` to those of
`ModuleCat k` on the nose: the data from which the monoidal laws of `Rep(U)` are pulled back. -/
noncomputable def forgetInducingData : Monoidal.InducingFunctorData (forget k U) where
  μIso _ _ := Iso.refl _
  whiskerLeft_eq _ _ _ _ := by ext; rfl
  whiskerRight_eq _ _ := by ext; rfl
  tensorHom_eq _ _ := by ext; rfl
  εIso := Iso.refl _
  associator_eq _ _ _ := ModuleCat.hom_ext <| TensorProduct.ext_threefold fun _ _ _ => rfl
  leftUnitor_eq _ := ModuleCat.hom_ext <| TensorProduct.ext' fun _ _ => rfl
  rightUnitor_eq _ := ModuleCat.hom_ext <| TensorProduct.ext' fun _ _ => rfl

/-- The monoidal category `Rep(U)` of a bialgebra `U`. -/
noncomputable instance monoidalCategory : MonoidalCategory (BialgebraRep k U) :=
  Monoidal.induced (forget k U) (forgetInducingData k U)

/-- The forgetful functor `Forget : Rep(U) → Vec` is monoidal (strictly: `μ` and `ε` are
identities): it is the fibre functor of `Rep(U)`. -/
noncomputable instance forgetMonoidal : (forget k U).Monoidal :=
  Monoidal.fromInducedMonoidal (forget k U) (forgetInducingData k U)

/-- `⊗` is additive in each variable. -/
instance monoidalPreadditive : MonoidalPreadditive (BialgebraRep k U) where
  whiskerLeft_zero := Hom.ext (TensorProduct.map_zero_right _)
  zero_whiskerRight := Hom.ext (TensorProduct.map_zero_left _)
  whiskerLeft_add _ _ := Hom.ext (TensorProduct.map_add_right _ _ _)
  add_whiskerRight _ _ := Hom.ext (TensorProduct.map_add_left _ _ _)

/-- `⊗` is `k`-linear in each variable. -/
instance monoidalLinear : MonoidalLinear k (BialgebraRep k U) where
  whiskerLeft_smul _ _ _ c _ := Hom.ext (TensorProduct.map_smul_right c _ _)
  smul_whiskerRight c _ _ _ _ := Hom.ext (TensorProduct.map_smul_left c _ _)

/-- On `X ⊗ Y`, `a` acts by `(ρ_X ⊗ ρ_Y)(Δ a)`. -/
theorem tensorObj_ρ (X Y : BialgebraRep k U) (a : U) :
    (X ⊗ Y).ρ a = Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
      (Algebra.TensorProduct.map X.ρ Y.ρ (Coalgebra.comul a)) := rfl

/-- On the unit object `k`, `a` acts by the scalar `ε(a)`. -/
theorem tensorUnit_ρ_apply (a : U) (c : 𝟙_ (BialgebraRep k U)) :
    (𝟙_ (BialgebraRep k U)).ρ a c = Coalgebra.counit (R := k) a • c := rfl

/-- The associator of `Rep(U)` is that of vector spaces: `(x ⊗ y) ⊗ z ↦ x ⊗ (y ⊗ z)`. -/
theorem associator_hom_tmul (X Y Z : BialgebraRep k U) (x : X) (y : Y) (z : Z) :
    (α_ X Y Z).hom.toLinearMap ((x ⊗ₜ[k] y) ⊗ₜ[k] z) = x ⊗ₜ[k] (y ⊗ₜ[k] z) := rfl

section Cocomm
variable [Coalgebra.IsCocomm k U]

/-- Over a cocommutative bialgebra `U` (`τ ∘ Δ = Δ`) the flip `x ⊗ y ↦ y ⊗ x` is `U`-linear. -/
theorem comm_comp_tensor_ρ (X Y : BialgebraRep k U) (a : U) :
    (TensorProduct.comm k X Y).toLinearMap ∘ₗ (X.tensor Y).ρ a =
      (Y.tensor X).ρ a ∘ₗ (TensorProduct.comm k X Y).toLinearMap := by
  have key (t : U ⊗[k] U) : (TensorProduct.comm k X Y).toLinearMap ∘ₗ
      Module.endTensorEndAlgHom (S := k) (Algebra.TensorProduct.map X.ρ Y.ρ t) =
      Module.endTensorEndAlgHom (S := k)
        (Algebra.TensorProduct.map Y.ρ X.ρ (TensorProduct.comm k U U t)) ∘ₗ
        (TensorProduct.comm k X Y).toLinearMap := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
    | add s t hs ht => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]
    | tmul b c => exact TensorProduct.ext' fun x y => rfl
  have := key (Coalgebra.comul a)
  rw [Coalgebra.comm_comul] at this
  exact this

/-- For a cocommutative bialgebra `U`, the flip `x ⊗ y ↦ y ⊗ x` is an isomorphism of representations
`X ⊗ Y ≅ Y ⊗ X`. -/
noncomputable def flipIso (X Y : BialgebraRep k U) : X ⊗ Y ≅ Y ⊗ X :=
  isoMk (X := X.tensor Y) (Y := Y.tensor X) (TensorProduct.comm k X Y) (comm_comp_tensor_ρ X Y)

/-- For a cocommutative bialgebra `U`, `Rep(U)` is braided by the flip of factors (the braiding
of `Rep(G)`, `U = U(g)`): the laws are pulled back along the faithful monoidal forgetful functor,
which sends the flip to the braiding of `ModuleCat k`. A bialgebra with a quasitriangular
structure other than `1 ⊗ 1` needs another braiding, on a type synonym. -/
noncomputable instance braidedCategory : BraidedCategory (BialgebraRep k U) :=
  .ofFaithful (forget k U) flipIso fun _ _ =>
    ModuleCat.hom_ext <| TensorProduct.ext' fun _ _ => rfl

/-- For a cocommutative bialgebra `U`, the braiding of `Rep(U)` is the flip `x ⊗ y ↦ y ⊗ x`. -/
theorem braiding_hom_tmul (X Y : BialgebraRep k U) (x : X) (y : Y) :
    (β_ X Y).hom.toLinearMap (x ⊗ₜ[k] y) = y ⊗ₜ[k] x := rfl

/-- For a cocommutative bialgebra `U`, the flip braiding of `Rep(U)` is symmetric:
`β_{Y,X} ∘ β_{X,Y} = 𝟙`. -/
noncomputable instance symmetricCategory : SymmetricCategory (BialgebraRep k U) where
  symmetry _ _ := Hom.ext <| TensorProduct.ext' fun _ _ => rfl

/-- For a cocommutative bialgebra `U`, the fibre functor `Rep(U) → Vec` is braided: it sends the
flip braiding of `Rep(U)` to that of `ModuleCat k`. -/
noncomputable instance forgetBraided : (forget k U).Braided where
  braided _ _ := ModuleCat.hom_ext <| TensorProduct.ext' fun _ _ => rfl

end Cocomm

section Restrict
variable {U' : Type*} [Ring U'] [Bialgebra k U']

/-- A `U'`-linear map is `U`-linear for the actions through `f : U → U'`. -/
theorem comp_restrict_ρ (f : U →ₐ[k] U') {X Y : BialgebraRep k U'} (g : X ⟶ Y) (a : U) :
    g.toLinearMap ∘ₗ X.ρ.comp f a = Y.ρ.comp f a ∘ₗ g.toLinearMap :=
  g.comm (f a)

/-- Restriction along an algebra map `f : U → U'`: a representation of `U'` becomes one of `U`,
`a` acting by `ρ(f a)`, on the same space; morphisms are kept. For the quantum Frobenius
`Fr : U_q^L → U(g)` this is the pull-back `Fr^* : Rep(G) → Rep_q(G)` on the ambient categories. -/
@[simps] def restrict (f : U →ₐ[k] U') : BialgebraRep k U' ⥤ BialgebraRep k U where
  obj X := ⟨X.carrier, X.ρ.comp f⟩
  map g := ⟨g.toLinearMap, comp_restrict_ρ f g⟩

/-- Restriction does not change the underlying space: `restrict f ⋙ Forget = Forget`. -/
theorem restrict_comp_forget (f : U →ₐ[k] U') : restrict f ⋙ forget k U = forget k U' := rfl

/-- For a bialgebra map `f`, `a` acts on the unit as `f a` does, because `ε' ∘ f = ε`. -/
theorem trivial_ρ_eq (f : U →ₐc[k] U') (V : Type u) [AddCommGroup V] [Module k V] (a : U) :
    (trivial (k := k) U V).ρ a = (trivial (k := k) U' V).ρ (f a) := by
  change Algebra.ofId k (Module.End k V) (Bialgebra.counitAlgHom k U a) =
    Algebra.ofId k (Module.End k V) (Bialgebra.counitAlgHom k U' (f a))
  rw [Bialgebra.counitAlgHom_apply, Bialgebra.counitAlgHom_apply, CoalgHomClass.counit_comp_apply]

/-- For a bialgebra map `f`, `a` acts on the tensor product of two restrictions as `f a` does on the
tensor product, because `Δ' ∘ f = (f ⊗ f) ∘ Δ`. -/
theorem tensor_restrict_ρ (f : U →ₐc[k] U') (X Y : BialgebraRep k U') (a : U) :
    (((restrict (f : U →ₐ[k] U')).obj X).tensor ((restrict (f : U →ₐ[k] U')).obj Y)).ρ a =
      (X.tensor Y).ρ (f a) := by
  have h : Algebra.TensorProduct.map (f : U →ₐ[k] U') (f : U →ₐ[k] U')
      (Coalgebra.comul a) = Coalgebra.comul (R := k) (f a) :=
    CoalgHomClass.map_comp_comul_apply f a
  change Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
      (Algebra.TensorProduct.map (X.ρ.comp (f : U →ₐ[k] U')) (Y.ρ.comp (f : U →ₐ[k] U'))
        (Bialgebra.comulAlgHom k U a)) =
    Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
      (Algebra.TensorProduct.map X.ρ Y.ρ (Bialgebra.comulAlgHom k U' (f a)))
  rw [Bialgebra.comulAlgHom_apply, Bialgebra.comulAlgHom_apply, Algebra.TensorProduct.map_comp,
    AlgHom.comp_apply, h]

/-- For a bialgebra map `f : U → U'`, restriction along `f` is a monoidal functor whose `μ` and `ε`
are identities of the underlying spaces. So the pull-back along the quantum Frobenius is a tensor
functor. -/
noncomputable def restrictCoreMonoidal (f : U →ₐc[k] U') :
    (restrict (f : U →ₐ[k] U')).CoreMonoidal where
  εIso := isoMk (X := 𝟙_ (BialgebraRep k U)) (Y := (restrict (f : U →ₐ[k] U')).obj (𝟙_ _))
    (LinearEquiv.refl k k) (trivial_ρ_eq f k)
  μIso X Y := isoMk (X := (restrict (f : U →ₐ[k] U')).obj X ⊗ (restrict (f : U →ₐ[k] U')).obj Y)
    (Y := (restrict (f : U →ₐ[k] U')).obj (X ⊗ Y)) (LinearEquiv.refl k _) (tensor_restrict_ρ f X Y)
  μIso_hom_natural_left _ _ := Hom.ext <| TensorProduct.ext' fun _ _ => rfl
  μIso_hom_natural_right _ _ := Hom.ext <| TensorProduct.ext' fun _ _ => rfl
  associativity X Y Z := by
    apply Hom.ext
    apply TensorProduct.ext_threefold
    intro x y z
    change (TensorProduct.assoc k X Y Z) (TensorProduct.map LinearMap.id LinearMap.id
        ((x ⊗ₜ[k] y) ⊗ₜ[k] z)) =
      TensorProduct.map LinearMap.id LinearMap.id
        ((TensorProduct.assoc k X Y Z) ((x ⊗ₜ[k] y) ⊗ₜ[k] z))
    rfl
  left_unitality _ := Hom.ext <| TensorProduct.ext' fun _ _ => rfl
  right_unitality _ := Hom.ext <| TensorProduct.ext' fun _ _ => rfl

/-- For a bialgebra map `f`, restriction along `f` is a monoidal functor `Rep(U') → Rep(U)`. -/
noncomputable instance restrictMonoidal (f : U →ₐc[k] U') :
    (restrict (f : U →ₐ[k] U')).Monoidal :=
  (restrictCoreMonoidal f).toMonoidal

end Restrict

section LocallyFinite

/-- A representation is *locally finite-dimensional* when every vector lies in a
finite-dimensional subspace stable under `U`. -/
def IsLocallyFinite : ObjectProperty (BialgebraRep k U) := fun X =>
  ∀ x : X, ∃ W : Submodule k X, FiniteDimensional k W ∧ x ∈ W ∧ ∀ a, ∀ w ∈ W, X.ρ a w ∈ W

/-- The sum of two `U`-stable subspaces is `U`-stable. -/
theorem stable_sup {X : BialgebraRep k U} {W₁ W₂ : Submodule k X}
    (h₁ : ∀ a, ∀ w ∈ W₁, X.ρ a w ∈ W₁) (h₂ : ∀ a, ∀ w ∈ W₂, X.ρ a w ∈ W₂) :
    ∀ a, ∀ w ∈ W₁ ⊔ W₂, X.ρ a w ∈ W₁ ⊔ W₂ := by
  intro a w hw
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hw
  rw [map_add]
  exact Submodule.add_mem_sup (h₁ a y hy) (h₂ a z hz)

/-- The image of `W₁ ⊗ V₁` in `X ⊗ Y` grows with `W₁` and `V₁`. -/
theorem range_map_subtype_mono {X Y : BialgebraRep k U} {W₁ W₂ : Submodule k X}
    {V₁ V₂ : Submodule k Y} (hW : W₁ ≤ W₂) (hV : V₁ ≤ V₂) :
    LinearMap.range (TensorProduct.map W₁.subtype V₁.subtype) ≤
      LinearMap.range (TensorProduct.map W₂.subtype V₂.subtype) := by
  have : TensorProduct.map W₁.subtype V₁.subtype =
      TensorProduct.map W₂.subtype V₂.subtype ∘ₗ
        TensorProduct.map (Submodule.inclusion hW) (Submodule.inclusion hV) := by
    rw [← TensorProduct.map_comp]; rfl
  rw [this]
  exact LinearMap.range_comp_le_range _ _

/-- For locally finite `X`, `Y`, every `t ∈ X ⊗ Y` lies in the image of `W ⊗ V` for some
finite-dimensional `U`-stable `W ⊆ X`, `V ⊆ Y`. -/
theorem exists_mem_range_map_subtype {X Y : BialgebraRep k U} (hX : IsLocallyFinite X)
    (hY : IsLocallyFinite Y) (t : X.carrier ⊗[k] Y.carrier) :
    ∃ W : Submodule k X, ∃ V : Submodule k Y, FiniteDimensional k W ∧ FiniteDimensional k V ∧
      (∀ a, ∀ w ∈ W, X.ρ a w ∈ W) ∧ (∀ a, ∀ w ∈ V, Y.ρ a w ∈ V) ∧
      t ∈ LinearMap.range (TensorProduct.map W.subtype V.subtype) := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨⊥, ⊥, inferInstance, inferInstance, fun a w hw => by
      rw [Submodule.mem_bot] at hw ⊢; rw [hw, map_zero], fun a w hw => by
      rw [Submodule.mem_bot] at hw ⊢; rw [hw, map_zero], Submodule.zero_mem _⟩
  | tmul x y =>
    obtain ⟨W, hW, hx, hWs⟩ := hX x
    obtain ⟨V, hV, hy, hVs⟩ := hY y
    exact ⟨W, V, hW, hV, hWs, hVs, ⟨⟨x, hx⟩ ⊗ₜ ⟨y, hy⟩, rfl⟩⟩
  | add s t hs ht =>
    obtain ⟨W₁, V₁, hW₁, hV₁, hW₁s, hV₁s, hs⟩ := hs
    obtain ⟨W₂, V₂, hW₂, hV₂, hW₂s, hV₂s, ht⟩ := ht
    refine ⟨W₁ ⊔ W₂, V₁ ⊔ V₂, inferInstance, inferInstance, stable_sup hW₁s hW₂s,
      stable_sup hV₁s hV₂s, Submodule.add_mem _ ?_ ?_⟩
    · exact range_map_subtype_mono le_sup_left le_sup_left hs
    · exact range_map_subtype_mono le_sup_right le_sup_right ht

/-- For `U`-stable `W ⊆ X`, `V ⊆ Y`, the image of `W ⊗ V` in `X ⊗ Y` is stable under every
`(ρ_X ⊗ ρ_Y)(s)`, `s ∈ U ⊗ U`, hence under the action of `U` through `Δ`. -/
theorem range_map_subtype_stable (X Y : BialgebraRep k U) (W : Submodule k X)
    (V : Submodule k Y) (hW : ∀ a, ∀ w ∈ W, X.ρ a w ∈ W) (hV : ∀ a, ∀ w ∈ V, Y.ρ a w ∈ V)
    (s : U ⊗[k] U) : ∀ r ∈ LinearMap.range (TensorProduct.map W.subtype V.subtype),
      Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (Algebra.TensorProduct.map X.ρ Y.ρ s) r ∈
        LinearMap.range (TensorProduct.map W.subtype V.subtype) := by
  induction s using TensorProduct.induction_on with
  | zero => intro r _; rw [map_zero, map_zero]; exact Submodule.zero_mem _
  | add s t hs ht =>
    intro r hr
    rw [map_add, map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ (hs r hr) (ht r hr)
  | tmul b c =>
    rintro r ⟨u, rfl⟩
    refine ⟨TensorProduct.map ((X.ρ b).restrict (hW b)) ((Y.ρ c).restrict (hV c)) u, ?_⟩
    rw [Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply,
      ← LinearMap.comp_apply, ← TensorProduct.map_comp]
    change _ = (TensorProduct.AlgebraTensorModule.map (X.ρ b) (Y.ρ c) ∘ₗ
      TensorProduct.map W.subtype V.subtype) u
    congr 1
    exact TensorProduct.ext' fun _ _ => rfl

/-- The tensor product of two locally finite-dimensional representations is locally
finite-dimensional. -/
theorem IsLocallyFinite.tensor {X Y : BialgebraRep k U} (hX : IsLocallyFinite X)
    (hY : IsLocallyFinite Y) : IsLocallyFinite (X ⊗ Y) := by
  intro t
  obtain ⟨W, V, hW, hV, hWs, hVs, ht⟩ := exists_mem_range_map_subtype hX hY t
  exact ⟨LinearMap.range (TensorProduct.map W.subtype V.subtype),
    LinearMap.finiteDimensional_range _, ht,
    fun a r hr => range_map_subtype_stable X Y W V hWs hVs (Coalgebra.comul a) r hr⟩

/-- The unit object `k` is locally finite-dimensional (it is finite-dimensional). -/
theorem isLocallyFinite_tensorUnit : IsLocallyFinite (𝟙_ (BialgebraRep k U)) := by
  intro x
  have : FiniteDimensional k (𝟙_ (BialgebraRep k U)).carrier :=
    inferInstanceAs (FiniteDimensional k k)
  exact ⟨⊤, inferInstance, Submodule.mem_top, fun _ _ _ => Submodule.mem_top⟩

/-- The locally finite-dimensional representations form a monoidal full subcategory of `Rep(U)`:
they are closed under `⊗` and contain the unit. -/
instance isLocallyFinite_isMonoidal :
    ObjectProperty.IsMonoidal (IsLocallyFinite (k := k) (U := U)) where
  prop_unit := isLocallyFinite_tensorUnit
  prop_tensor _ _ hX hY := hX.tensor hY

end LocallyFinite

end Bialgebra

end BialgebraRep
