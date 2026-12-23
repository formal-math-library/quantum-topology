/-
Finite semisimple module categories over a braided finite tensor category, and their products.
-/
import Canon.TensorCat.Picard.InducedBimodule
import Canon.TensorCat.TC.Composite

/-!
# Semisimple module categories over a braided category and their relative products

A finite semisimple left module category over a braided finite tensor category `C` is a finite
`C`–`C`-bimodule category through the braiding, so that module categories can be multiplied by
the relative Deligne tensor product over `C`. Module functors are the bimodule functors between
the induced bimodule categories whose two lineators agree.

* `TensorCat.SemisimpleModuleCat k C`: finite semisimple module categories.
* `TensorCat.SemisimpleModuleCat.toBimod M`: the induced bimodule category.
* `TensorCat.SemisimpleModuleCat.IsModuleFunctor F`: a bimodule functor between induced
  bimodule categories is a module functor.
* `TensorCat.SemisimpleModuleCat.IsEquivalent M N`: equivalent module categories.
* `TensorCat.SemisimpleModuleCat.Product M N P`: a presentation of `P` as `M ⊠_C N`.
* `TensorCat.SemisimpleModuleCat.IsInvertible M`: invertible module categories.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

set_option linter.checkUnivs false in
/-- A finite semisimple left module category over a finite tensor category `C`: a `k`-linear
abelian category that is finite and semisimple, with a left action of `C` that is linear and
right exact in each variable.

See more: standard textbooks
Convention: right exactness in each variable is part of the action, as in `TensorCat.FinBimodCat`. -/
structure SemisimpleModuleCat (k : Type w) [Field k] (C : FinTensorCat.{w, v, u} k) where
  /-- The type of objects. -/
  carrier : Type u
  [category : Category.{v} carrier]
  [preadditive : Preadditive carrier]
  [linear : Linear k carrier]
  [leftAction : MonoidalLeftAction C.carrier carrier]
  /-- The underlying linear category is abelian and finite. -/
  isFiniteAbelian : IsFiniteAbelian k carrier
  /-- Every object is a finite direct sum of simple objects. -/
  isSemisimple : IsSemisimple carrier
  /-- The action is right exact and linear in each variable. -/
  leftAction_bilinear :
    IsRightExactBilinear k (MonoidalLeftAction.curriedAction C.carrier carrier)

namespace SemisimpleModuleCat

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k}

instance instCategory (M : SemisimpleModuleCat k C) : Category.{v} M.carrier := M.category

instance instPreadditive (M : SemisimpleModuleCat k C) : Preadditive M.carrier := M.preadditive

instance instLinear (M : SemisimpleModuleCat k C) : Linear k M.carrier := M.linear

instance instAction (M : SemisimpleModuleCat k C) :
    MonoidalLeftAction C.carrier M.carrier :=
  M.leftAction

instance instIsSemisimple (M : SemisimpleModuleCat k C) : IsSemisimple M.carrier :=
  M.isSemisimple

variable [BraidedCategory C.carrier]

/-- The bimodule category induced by a module category over a braided category: the right action
is `m ⊙ᵣ x = x ⊙ₗ m` and the middle associator is given by the braiding.

Convention: the right associator uses the braiding and the middle one its inverse; the reversed braiding gives the same module categories, functors and equivalences and exchanges the factors of products; over a fusion category in characteristic zero it has the same invertible ones.

See more: egno-tensor-categories p.281 -/
def toBimod (M : SemisimpleModuleCat k C) : FinBimodCat k C C where
  carrier := M.carrier
  rightAction := braidedRightAction C.carrier M.carrier
  bimodule := braidedBimoduleCategory C.carrier M.carrier
  isFiniteAbelian := M.isFiniteAbelian
  leftAction_bilinear := M.leftAction_bilinear
  rightAction_bilinear := M.leftAction_bilinear

/-- The category `C`, semisimple, as a module category over itself. -/
@[reducible]
def self (C : FinTensorCat.{w, v, u} k) [IsSemisimple C.carrier] : SemisimpleModuleCat k C where
  carrier := C.carrier
  isFiniteAbelian := C.isFiniteAbelian
  isSemisimple := inferInstance
  leftAction_bilinear := C.tensor_bilinear

variable {M N P : SemisimpleModuleCat k C}

/-- In the braided setting, a bimodule functor between induced bimodule categories is a module
functor when its right lineator at `(m, x)` is its left lineator at `(x, m)`, so that it is
determined by the left linear structure.

See more: standard textbooks
Convention: module functors over any monoidal category are Mathlib's `Functor.LeftLinear`; this predicate, for semisimple module categories over a braided category, picks out the bimodule functors `moduleFunctor F` of the right exact linear ones. -/
def IsModuleFunctor (F : M.toBimod ⟶ N.toBimod) : Prop :=
  ∀ (m : M.carrier) (x : C.carrier), δᵣ F.toFunctor m x = δₗ F.toFunctor x m

/-- A module functor commutes with the exchange of two acting objects by the braiding. -/
theorem map_braidedMiddle (F : M.carrier ⥤ N.carrier) [F.LeftLinear C.carrier] (c d : C.carrier)
    (m : M.carrier) :
    F.map ((αₗ d c m).inv ≫ (β_ c d).inv ⊵ₗ m ≫ (αₗ c d m).hom) ≫
        δₗ F c (d ⊙ₗ m) ≫ c ⊴ₗ δₗ F d m =
      δₗ F d (c ⊙ₗ m) ≫ d ⊴ₗ δₗ F c m ≫
        ((αₗ d c (F.obj m)).inv ≫ (β_ c d).inv ⊵ₗ F.obj m ≫ (αₗ c d (F.obj m)).hom) := by
  simp only [Functor.map_comp, Category.assoc, ← δₗ_associativity, δₗ_naturality_left_assoc,
    δₗ_associativity_inv_assoc]

/-- The bimodule functor of a right exact linear module functor: the right lineator is the left
one. -/
def moduleFunctor (F : M.carrier ⥤ N.carrier) [F.LeftLinear C.carrier]
    (hF : IsRightExactLinear k F) : M.toBimod ⟶ N.toBimod where
  toFunctor := F
  leftLinear := ‹F.LeftLinear C.carrier›
  rightLinear :=
    letI := braidedRightAction C.carrier M.carrier
    letI := braidedRightAction C.carrier N.carrier
    rightLinearOfLineator F (fun m x => (Functor.LeftLinear.μₗIso F x m).symm)
    (fun m _ _ f => δₗ_naturality_left F f m)
    (fun f c => δₗ_naturality_right F c f)
    (fun m c c' => by
      change δₗ F (c ⊗ c') m ≫ (β_ c c').hom ⊵ₗ F.obj m ≫ (αₗ c' c (F.obj m)).hom =
        F.map ((β_ c c').hom ⊵ₗ m ≫ (αₗ c' c m).hom) ≫ δₗ F c' (c ⊙ₗ m) ≫ c' ⊴ₗ δₗ F c m
      rw [Functor.map_comp, Category.assoc, ← δₗ_associativity, δₗ_naturality_left_assoc])
    fun m => δₗ_unitality_hom F m
  isRightExactLinear := hF
  middle c m d := map_braidedMiddle F c d m

/-- The bimodule functor of a module functor is a module functor. -/
theorem isModuleFunctor_moduleFunctor (F : M.carrier ⥤ N.carrier) [F.LeftLinear C.carrier]
    (hF : IsRightExactLinear k F) : IsModuleFunctor (moduleFunctor F hF) :=
  fun _ _ => rfl

/-- Two semisimple module categories over a braided category are equivalent when some module
functor between them, seen as a functor of the induced bimodule categories, is an equivalence of
categories.

See more: egno-tensor-categories p.151 -/
def IsEquivalent (M N : SemisimpleModuleCat k C) : Prop :=
  ∃ F : M.toBimod ⟶ N.toBimod, IsModuleFunctor F ∧ F.toFunctor.IsEquivalence

/-- A composite of induced bimodule categories is a product of module categories when the right
lineator of `(m, n) ↦ m ⊠ n` is the one that the left lineator and the balancing give, as
`n ⊙ᵣ x = x ⊙ₗ n` and `m ⊙ᵣ x = x ⊙ₗ m`. -/
def IsModuleComposite (c : FinBimodCat.Composite M.toBimod N.toBimod P.toBimod) : Prop :=
  ∀ (m : M.toBimod.carrier) (x : C.carrier) (n : N.toBimod.carrier),
    δᵣ (c.functor.functor.obj m) n x =
      (c.functor.balancing m x n).inv ≫ δₗ (c.functor.functor.flip.obj n) x m

/-- A presentation of the module category `P` as the relative Deligne tensor product `M ⊠_C N`
of two module categories over the braided category `C`, taken as bimodule categories through the
braiding: a universal balanced functor that commutes with the actions.

See more: egno-tensor-categories p.281
See more: dsps-dualizable-tensor-categories p.41
Convention: `M ⊠_C N` is presented by its universal property; its left action is the one coming from `M`, and the right lineator is asked to be the one this action induces, so that `P` is the product as a module category. -/
def Product (M N P : SemisimpleModuleCat k C) :=
  { c : FinBimodCat.Composite M.toBimod N.toBimod P.toBimod // IsModuleComposite c }

/-- A module category `M` over a semisimple braided category `C` is invertible when
`M ⊠_C N ≃ C` for some module category `N`.

See more: egno-tensor-categories p.281
See more: bbcw-symmetry-fractionalization-defects p.164
Convention: one product is asked to be `C`; over a fusion category in characteristic zero this one-sided inverse is two-sided. That is the setting; over any other `C` this condition is a default. Only semisimple `C` and `M` are in scope, the fusion case, where invertible module categories are semisimple. `self C` induces the bimodule category `C` up to equivalence. -/
def IsInvertible [IsSemisimple C.carrier] (M : SemisimpleModuleCat k C) : Prop :=
  ∃ N : SemisimpleModuleCat k C, Nonempty (Product M N (self C))

end SemisimpleModuleCat

end TensorCat
