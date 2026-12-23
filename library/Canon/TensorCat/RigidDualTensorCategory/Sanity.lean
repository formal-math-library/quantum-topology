/-
Tests for the dual tensor category with adjoints as duals.
-/
import Canon.TensorCat.RigidDualTensorCategory
import Canon.TensorCat.DualCategory
import Canon.TensorCat.DualTensorCategory.Sanity
import Canon.Lemmas.TensorCat.ExactModuleEndRigid
import Canon.Lemmas.TensorCat.ModuleEndRegular
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecGDual
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tests for the rigid dual tensor category `C*_M`

* The category: the module endofunctors with composition, `F ⊗ G = F ∘ G`, and identity unit;
  every right exact linear functor with a module structure underlies an object.
* Duals: `Fᘁ` is left adjoint and `ᘁF` right adjoint to `F`, with coevaluations as units and
  evaluations as counits; every adjoint and every other dual is isomorphic to the chosen one,
  and the module structures of the duals are the only ones the adjunctions allow.
* The setting of the source: a finite exact module category over a multitensor category with
  enough projectives has the adjoints the definition asks for.
* The semisimple case gives back `TensorCat.dualCategory`.
* Examples: a rigid category acting on itself, with `- ⊗ Y` as dual of `- ⊗ X`; complex vector
  spaces; vector spaces graded by the symmetric group on three letters, where the order of
  composition shows.
* Non-examples: the identity functor is not a dual of `- ⊗ ℂ²`; over the dual numbers, which
  are not an exact module category over themselves, a module endofunctor has no left adjoint.
-/

namespace TensorCat.RigidDualTensorCatSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

open rigidDualTensorCat (toModuleEnd)

universe w v₁ u₁ v u

section Structure

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] (M : Type u) [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M] [RigidCategory C]
  [∀ F : ModuleEnd k C M, F.toFunctor.IsRightAdjoint]
  [∀ F : ModuleEnd k C M, F.toFunctor.IsLeftAdjoint]
  [∀ F : ModuleEnd k C M, PreservesFiniteColimits F.toFunctor.rightAdjoint]

/-- The first component is the linear monoidal category `Fun_C(M, M)`. -/
theorem fst_rigidDualTensorCat : (rigidDualTensorCat k C M).1 = dualTensorCat k C M :=
  rfl

/-- Reading `C*_M` as the category of module endofunctors is bijective on objects and on
morphisms. -/
theorem bijective_toModuleEnd :
    Function.Bijective (toModuleEnd k C M).obj ∧
      ∀ F G : (rigidDualTensorCat k C M).1, Function.Bijective
        ((toModuleEnd k C M).map : (F ⟶ G) → ((toModuleEnd k C M).obj F ⟶ _)) :=
  ⟨Function.bijective_id, fun _ _ => Function.bijective_id⟩

/-- The tensor product is composition: `F ⊗ G` applies `G` first and then `F`. -/
theorem toFunctor_tensorObj (F G : (rigidDualTensorCat k C M).1) :
    ((toModuleEnd k C M).obj (F ⊗ G)).toFunctor =
      ((toModuleEnd k C M).obj G).toFunctor ⋙ ((toModuleEnd k C M).obj F).toFunctor :=
  rfl

/-- The unit object is the identity functor. -/
theorem toFunctor_tensorUnit :
    ((toModuleEnd k C M).obj (𝟙_ (rigidDualTensorCat k C M).1)).toFunctor = 𝟭 M :=
  rfl

/-- Every additive linear right exact functor with a module structure underlies an object with
that module structure. -/
theorem exists_toFunctor_eq (F : M ⥤ M) [F.Additive] [F.Linear k] [hc : PreservesFiniteColimits F]
    [hl : F.LeftLinear C] :
    ∃ G : (rigidDualTensorCat k C M).1, ((toModuleEnd k C M).obj G).toFunctor = F ∧
      HEq ((toModuleEnd k C M).obj G).leftLinear hl :=
  ⟨⟨F, inferInstance, inferInstance, hc, hl⟩, rfl, HEq.rfl⟩

/-- The functor under `Fᘁ` is left adjoint to the functor under `F`, with the coevaluation as
unit and the evaluation as counit. -/
theorem exists_adjunction_rightDual (F : (rigidDualTensorCat k C M).1) :
    ∃ adj : ((toModuleEnd k C M).obj Fᘁ).toFunctor ⊣ ((toModuleEnd k C M).obj F).toFunctor,
      ModuleEnd.natTrans ((toModuleEnd k C M).map (η_ F Fᘁ)) = adj.unit ∧
        ModuleEnd.natTrans ((toModuleEnd k C M).map (ε_ F Fᘁ)) = adj.counit :=
  ⟨Adjunction.ofIsRightAdjoint ((toModuleEnd k C M).obj F).toFunctor, rfl, rfl⟩

/-- The functor under `ᘁF` is right adjoint to the functor under `F`, with the coevaluation as
unit and the evaluation as counit. -/
theorem exists_adjunction_leftDual (F : (rigidDualTensorCat k C M).1) :
    ∃ adj : ((toModuleEnd k C M).obj F).toFunctor ⊣ ((toModuleEnd k C M).obj (ᘁF)).toFunctor,
      ModuleEnd.natTrans ((toModuleEnd k C M).map (η_ (ᘁF) F)) = adj.unit ∧
        ModuleEnd.natTrans ((toModuleEnd k C M).map (ε_ (ᘁF) F)) = adj.counit :=
  ⟨Adjunction.ofIsLeftAdjoint ((toModuleEnd k C M).obj F).toFunctor, rfl, rfl⟩

/-- Every dual of an object is isomorphic to the chosen one. -/
theorem nonempty_iso_dual_of_exactPairing (F G : (rigidDualTensorCat k C M).1) :
    (ExactPairing F G → Nonempty (G ≅ Fᘁ)) ∧ (ExactPairing G F → Nonempty (G ≅ ᘁF)) :=
  ⟨fun p => ⟨@rightDualIso _ _ _ F G Fᘁ p inferInstance⟩,
    fun p => ⟨@leftDualIso _ _ _ G (ᘁF) F p inferInstance⟩⟩

/-- The choice of the left adjoint is harmless: every left adjoint of the functor under `F`
underlies an object isomorphic to `Fᘁ`. -/
theorem exists_iso_rightDual_of_adjunction (F : (rigidDualTensorCat k C M).1)
    (L : M ⥤ M) (adj : L ⊣ ((toModuleEnd k C M).obj F).toFunctor) :
    ∃ L' : (rigidDualTensorCat k C M).1,
      ((toModuleEnd k C M).obj L').toFunctor = L ∧ Nonempty (L' ≅ Fᘁ) :=
  ⟨ModuleEnd.leftAdjoint ((toModuleEnd k C M).obj F) adj, rfl,
    ⟨@rightDualIso _ _ _ F _ Fᘁ
      (ModuleEnd.exactPairingLeftAdjoint ((toModuleEnd k C M).obj F) adj) inferInstance⟩⟩

/-- The choice of the right adjoint is harmless: every right adjoint of the functor under `F`
underlies an object isomorphic to `ᘁF`. -/
theorem exists_iso_leftDual_of_adjunction (F : (rigidDualTensorCat k C M).1)
    (G : M ⥤ M) (adj : ((toModuleEnd k C M).obj F).toFunctor ⊣ G) :
    ∃ G' : (rigidDualTensorCat k C M).1,
      ((toModuleEnd k C M).obj G').toFunctor = G ∧ Nonempty (G' ≅ ᘁF) :=
  haveI := preservesFiniteColimits_of_natIso
    ((Adjunction.ofIsLeftAdjoint ((toModuleEnd k C M).obj F).toFunctor).rightAdjointUniq adj)
  ⟨ModuleEnd.rightAdjoint ((toModuleEnd k C M).obj F) adj, rfl,
    ⟨@leftDualIso _ _ _ _ (ᘁF) F
      (ModuleEnd.exactPairingRightAdjoint ((toModuleEnd k C M).obj F) adj) inferInstance⟩⟩

/-- Rigidity is a property: the duals of any rigid structure on `Fun_C(M, M)` are isomorphic
to the chosen adjoints. -/
theorem nonempty_iso_of_rigidCategory (F G H : (rigidDualTensorCat k C M).1)
    (hG : G = Fᘁ) (hH : H = ᘁF) (r : RigidCategory (rigidDualTensorCat k C M).1) :
    Nonempty ((r.rightDual F).rightDual ≅ G) ∧ Nonempty ((r.leftDual F).leftDual ≅ H) := by
  subst hG hH
  exact ⟨(nonempty_iso_dual_of_exactPairing k C M F _).1 (r.rightDual F).exact,
    (nonempty_iso_dual_of_exactPairing k C M F _).2 (r.leftDual F).exact⟩

/-- An isomorphism of objects gives isomorphisms of the values of their functors. -/
theorem nonempty_toFunctor_obj_iso {F G : (rigidDualTensorCat k C M).1} (e : F ≅ G) (m : M) :
    Nonempty (((toModuleEnd k C M).obj F).toFunctor.obj m ≅
      ((toModuleEnd k C M).obj G).toFunctor.obj m) := by
  have key : ∀ {A B : ModuleEnd k C M} (f : A ≅ B), A.toFunctor.obj m ≅ B.toFunctor.obj m :=
    fun f =>
    { hom := (ModuleEnd.natTrans f.hom).app m
      inv := (ModuleEnd.natTrans f.inv).app m
      hom_inv_id := by
        rw [← NatTrans.comp_app, ← ModuleEnd.natTrans_comp, f.hom_inv_id]; rfl
      inv_hom_id := by
        rw [← NatTrans.comp_app, ← ModuleEnd.natTrans_comp, f.inv_hom_id]; rfl }
  exact ⟨key ((toModuleEnd k C M).mapIso e)⟩

end Structure

section Exact

/-- The setting of the source. For a finite exact module category over a multitensor category
with enough projective objects every module endofunctor has a left adjoint and a right exact
right adjoint. -/
theorem isRightAdjoint_and_isLeftAdjoint_of_isExact (k : Type v) [Field k] (C : Type u₁)
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [IsMultitensor k C]
    [EnoughProjectives C] (M : Type u) [Category.{v} M] [Preadditive M] [Linear k M]
    [MonoidalLeftAction C M] [IsExactModuleCategory k C M] [IsFiniteAbelian k M]
    (F : ModuleEnd k C M) :
    F.toFunctor.IsRightAdjoint ∧
      ∃ _ : F.toFunctor.IsLeftAdjoint, PreservesFiniteColimits F.toFunctor.rightAdjoint := by
  obtain ⟨G, ⟨adj⟩, hG⟩ := ModuleEnd.exists_rightAdjoint k F
  have := ModuleEnd.preservesFiniteLimits_toFunctor k F
  obtain ⟨L, ⟨adj'⟩, -⟩ := IsFiniteAbelian.exists_leftAdjoint_of_preservesFiniteLimits (k := k)
    (F := F.toFunctor) ⟨F.additive, F.linear, F.preservesFiniteColimits⟩
  have hl : F.toFunctor.IsLeftAdjoint := adj.isLeftAdjoint
  exact ⟨adj'.isRightAdjoint, hl, preservesFiniteColimits_of_natIso
    (adj.rightAdjointUniq (Adjunction.ofIsLeftAdjoint F.toFunctor))⟩

end Exact

section Semisimple

variable (k : Type v) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] (M : Type u) [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M] [RigidCategory C] [IsFiniteAbelian k M]
  [IsSemisimple M] [∀ F : ModuleEnd k C M, F.toFunctor.IsRightAdjoint]
  [∀ F : ModuleEnd k C M, F.toFunctor.IsLeftAdjoint]
  [∀ F : ModuleEnd k C M, PreservesFiniteColimits F.toFunctor.rightAdjoint]

/-- For a finite semisimple module category this is the dual category `dualCategory k C M`,
with the same duals. -/
theorem rigidDualTensorCat_eq_dualCategory :
    rigidDualTensorCat k C M = dualCategory k C M :=
  rfl

end Semisimple

section Regular

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]

omit [RigidCategory C] in
/-- A module endofunctor of a rigid category acting on itself is, as a functor, tensoring on
the right with an object. -/
theorem exists_toFunctor_iso_tensorRight (F : ModuleEnd k C C) :
    ∃ X : C, Nonempty (F.toFunctor ≅ tensorRight X) := by
  let e := (rightMulObjIso k C F).symm
  have e' : F.toFunctor ≅ (rightMul k C (F.toFunctor.obj (𝟙_ C))).toFunctor :=
    { hom := ModuleEnd.natTrans e.hom
      inv := ModuleEnd.natTrans e.inv
      hom_inv_id := by rw [← ModuleEnd.natTrans_comp, e.hom_inv_id]; rfl
      inv_hom_id := by rw [← ModuleEnd.natTrans_comp, e.inv_hom_id]; rfl }
  exact ⟨_, ⟨e'⟩⟩

/-- Example: for every rigid category acting on itself, semisimple or not, the module
endofunctors have left adjoints and right exact right adjoints. -/
theorem isRightAdjoint_and_isLeftAdjoint_regular (F : ModuleEnd k C C) :
    F.toFunctor.IsRightAdjoint ∧
      ∃ _ : F.toFunctor.IsLeftAdjoint, PreservesFiniteColimits F.toFunctor.rightAdjoint := by
  obtain ⟨X, ⟨e⟩⟩ := exists_toFunctor_iso_tensorRight k C F
  have adjr := (tensorRightAdjunction X Xᘁ).ofNatIsoLeft e.symm
  have adjl := (tensorRightAdjunction (ᘁX) X).ofNatIsoRight e.symm
  have hl : F.toFunctor.IsLeftAdjoint := adjr.isLeftAdjoint
  exact ⟨adjl.isRightAdjoint, hl, preservesFiniteColimits_of_natIso
    (adjr.rightAdjointUniq (Adjunction.ofIsLeftAdjoint F.toFunctor))⟩

/-- Example: for a rigid category acting on itself the duals of `- ⊗ X` are `- ⊗ Y` for the
duals `Y` of `X`, on the other side. -/
theorem nonempty_iso_dual_of_eq_rightMul [∀ F : ModuleEnd k C C, F.toFunctor.IsRightAdjoint]
    [∀ F : ModuleEnd k C C, F.toFunctor.IsLeftAdjoint]
    [∀ F : ModuleEnd k C C, PreservesFiniteColimits F.toFunctor.rightAdjoint]
    (X Y : C) [ExactPairing X Y] (F G : (rigidDualTensorCat k C C).1)
    (hF : (toModuleEnd k C C).obj F = rightMul k C X)
    (hG : (toModuleEnd k C C).obj G = rightMul k C Y) :
    Nonempty (F ≅ Gᘁ) ∧ Nonempty (G ≅ ᘁF) := by
  have hF' : F = (rightMul k C X : ModuleEnd k C C) := hF
  have hG' : G = (rightMul k C Y : ModuleEnd k C C) := hG
  obtain ⟨p⟩ := ModuleEndSanity.nonempty_exactPairing_rightMul k C X Y
  rw [← hF', ← hG'] at p
  exact ⟨(nonempty_iso_dual_of_exactPairing k C C G F).1 p,
    (nonempty_iso_dual_of_exactPairing k C C F G).2 p⟩

end Regular

section Examples

attribute [local instance] fgModuleCat_isFiniteAbelian fgModuleCat_isSemisimple
  preservesFiniteColimits_tensorRight ModuleEnd.isRightAdjoint_toFunctor
  ModuleEnd.isLeftAdjoint_toFunctor

/-- Linear duals as duals of the finite-dimensional complex vector spaces. -/
@[instance_reducible]
noncomputable def rigidCategoryFGModuleCatComplex : RigidCategory (FGModuleCat.{0} ℂ) :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

attribute [local instance] rigidCategoryFGModuleCatComplex

/-- The right adjoints of the module endofunctors of finite-dimensional complex vector spaces
are right exact. -/
theorem preservesFiniteColimits_rightAdjoint_fgModuleCat_complex
    (F : ModuleEnd ℂ (FGModuleCat.{0} ℂ) (FGModuleCat.{0} ℂ)) :
    PreservesFiniteColimits F.toFunctor.rightAdjoint :=
  ModuleEnd.preservesFiniteColimits_of_adjunction F (Adjunction.ofIsLeftAdjoint F.toFunctor)

attribute [local instance] preservesFiniteColimits_rightAdjoint_fgModuleCat_complex

/-- Example in the setting of the source: complex vector spaces acting on themselves. The
functors `- ⊗ V` and `- ⊗ V*` are objects, the first the right dual of the second and the
second the left dual of the first. -/
theorem exists_iso_dual_fgModuleCat_complex (V : FGModuleCat.{0} ℂ) :
    ∃ F G : (rigidDualTensorCat ℂ (FGModuleCat.{0} ℂ) (FGModuleCat.{0} ℂ)).1,
      ((toModuleEnd ℂ (FGModuleCat.{0} ℂ) (FGModuleCat.{0} ℂ)).obj F).toFunctor =
          tensorRight V ∧
        ((toModuleEnd ℂ (FGModuleCat.{0} ℂ) (FGModuleCat.{0} ℂ)).obj G).toFunctor =
          tensorRight (FGModuleCat.FGModuleCatDual ℂ V) ∧
        Nonempty (F ≅ Gᘁ) ∧ Nonempty (G ≅ ᘁF) :=
  ⟨rightMul ℂ _ V, rightMul ℂ _ (FGModuleCat.FGModuleCatDual ℂ V), rfl, rfl,
    nonempty_iso_dual_of_eq_rightMul ℂ (FGModuleCat.{0} ℂ) V (FGModuleCat.FGModuleCatDual ℂ V)
      _ _ rfl rfl⟩

/-- Non-example: an object with functor `- ⊗ ℂ²` is not a dual of the unit object. -/
theorem exists_toFunctor_eq_and_not_nonempty_rightDual_tensorUnit_iso :
    (∃ G : (rigidDualTensorCat ℂ (FGModuleCat.{0} ℂ) (FGModuleCat.{0} ℂ)).1,
      ((toModuleEnd ℂ (FGModuleCat.{0} ℂ) (FGModuleCat.{0} ℂ)).obj G).toFunctor =
        tensorRight (FGModuleCat.of ℂ (Fin 2 → ℂ))) ∧
      ∀ G : (rigidDualTensorCat ℂ (FGModuleCat.{0} ℂ) (FGModuleCat.{0} ℂ)).1,
        ((toModuleEnd ℂ (FGModuleCat.{0} ℂ) (FGModuleCat.{0} ℂ)).obj G).toFunctor =
          tensorRight (FGModuleCat.of ℂ (Fin 2 → ℂ)) →
        ¬ Nonempty
          ((𝟙_ (rigidDualTensorCat ℂ (FGModuleCat.{0} ℂ) (FGModuleCat.{0} ℂ)).1)ᘁ ≅ G) := by
  refine ⟨⟨rightMul ℂ _ (FGModuleCat.of ℂ (Fin 2 → ℂ)), rfl⟩, ?_⟩
  rintro G hG ⟨e⟩
  have e₁ : 𝟙_ (rigidDualTensorCat ℂ (FGModuleCat.{0} ℂ) (FGModuleCat.{0} ℂ)).1 ≅ G :=
    (@rightDualIso _ _ _
      (𝟙_ (rigidDualTensorCat ℂ (FGModuleCat.{0} ℂ) (FGModuleCat.{0} ℂ)).1)
      (𝟙_ (rigidDualTensorCat ℂ (FGModuleCat.{0} ℂ) (FGModuleCat.{0} ℂ)).1) _
      inferInstance inferInstance) ≪≫ e
  obtain ⟨e₂⟩ := nonempty_toFunctor_obj_iso ℂ (FGModuleCat.{0} ℂ) (FGModuleCat.{0} ℂ) e₁
    (𝟙_ (FGModuleCat.{0} ℂ))
  rw [hG] at e₂
  have e₃ : 𝟙_ (FGModuleCat.{0} ℂ) ≅ FGModuleCat.of ℂ (Fin 2 → ℂ) := e₂ ≪≫ λ_ _
  have h := (FGModuleCat.isoToLinearEquiv e₃).finrank_eq
  have h1 : Module.finrank ℂ (𝟙_ (FGModuleCat.{0} ℂ) : FGModuleCat.{0} ℂ) = 1 :=
    Module.finrank_self ℂ
  have h2 : Module.finrank ℂ (FGModuleCat.of ℂ (Fin 2 → ℂ)) = 2 := by simp
  omega

end Examples

section Graded

attribute [local instance] preservesFiniteColimits_tensorRight

/-- Duals of the rational vector spaces graded by the symmetric group on three letters. -/
@[instance_reducible]
noncomputable def rigidCategoryVecGPermThree :
    RigidCategory (VecG ℚ (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℚˣ)) :=
  (IsMultitensor.rigid (k := ℚ)).some

attribute [local instance] rigidCategoryVecGPermThree

/-- Module endofunctors of the graded vector spaces have left adjoints. -/
theorem isRightAdjoint_vecG
    (F : ModuleEnd ℚ (VecG ℚ (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℚˣ))
      (VecG ℚ (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℚˣ))) :
    F.toFunctor.IsRightAdjoint :=
  (isRightAdjoint_and_isLeftAdjoint_regular ℚ _ F).1

/-- Module endofunctors of the graded vector spaces have right adjoints. -/
theorem isLeftAdjoint_vecG
    (F : ModuleEnd ℚ (VecG ℚ (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℚˣ))
      (VecG ℚ (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℚˣ))) :
    F.toFunctor.IsLeftAdjoint :=
  (isRightAdjoint_and_isLeftAdjoint_regular ℚ _ F).2.1

attribute [local instance] isRightAdjoint_vecG isLeftAdjoint_vecG

/-- These right adjoints are right exact. -/
theorem preservesFiniteColimits_rightAdjoint_vecG
    (F : ModuleEnd ℚ (VecG ℚ (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℚˣ))
      (VecG ℚ (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℚˣ))) :
    PreservesFiniteColimits F.toFunctor.rightAdjoint :=
  (isRightAdjoint_and_isLeftAdjoint_regular ℚ _ F).2.2

attribute [local instance] preservesFiniteColimits_rightAdjoint_vecG

/-- Example with a tensor product that is not commutative: the objects that tensor with the
lines of degrees `(0 1)` and `(1 2)` do not commute. -/
theorem exists_not_nonempty_tensorObj_iso_vecG :
    ∃ F G : (rigidDualTensorCat ℚ
        (VecG ℚ (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℚˣ))
        (VecG ℚ (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℚˣ))).1,
      ((toModuleEnd ℚ _ _).obj F).toFunctor =
          tensorRight (VecG.single ℚ 1 (Equiv.swap (0 : Fin 3) 1)) ∧
        ((toModuleEnd ℚ _ _).obj G).toFunctor =
          tensorRight (VecG.single ℚ 1 (Equiv.swap (1 : Fin 3) 2)) ∧
        ¬ Nonempty (F ⊗ G ≅ G ⊗ F) := by
  refine ⟨rightMul ℚ _ (VecG.single ℚ 1 (Equiv.swap (0 : Fin 3) 1)),
    rightMul ℚ _ (VecG.single ℚ 1 (Equiv.swap (1 : Fin 3) 2)), rfl, rfl, ?_⟩
  rintro ⟨e⟩
  obtain ⟨e'⟩ := nonempty_toFunctor_obj_iso ℚ _ _ e
    (𝟙_ (VecG ℚ (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℚˣ)))
  obtain ⟨i, hi⟩ := VecG.exists_deg_eq_of_iso e' ((PUnit.unit, PUnit.unit), PUnit.unit)
  have h3 : (1 * Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 : Equiv.Perm (Fin 3)) =
      1 * Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 := hi
  have h4 := congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) h3
  revert h4
  decide

end Graded

section DualNumber

/-- Non-example: for the finitely generated modules over the dual numbers acting on
themselves, which are not exact, a module endofunctor has no left adjoint, and there is no
rigid structure on `Fun_C(M, M)`. -/
theorem not_isRightAdjoint_and_isEmpty_rigid_dualNumber (k : Type u) [Field k] :
    (¬ ∀ F : ModuleEnd k (FGModuleCat.{u} (DualNumber k)) (FGModuleCat.{u} (DualNumber k)),
        F.toFunctor.IsRightAdjoint) ∧
      ¬ ∃ A : (Σ A : LinearMonoidalCat k, RigidCategory A), A.1 =
        dualTensorCat k (FGModuleCat.{u} (DualNumber k)) (FGModuleCat.{u} (DualNumber k)) := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨F, hF⟩ := DualTensorCatSanity.exists_toFunctor_eq_tensorRight_epsObj k
    have := h F
    have h1 := Functor.preservesMonomorphisms_of_adjunction
      (Adjunction.ofIsRightAdjoint (F : ModuleEnd k (FGModuleCat.{u} (DualNumber k))
        (FGModuleCat.{u} (DualNumber k))).toFunctor)
    have h2 : (F : ModuleEnd k (FGModuleCat.{u} (DualNumber k))
        (FGModuleCat.{u} (DualNumber k))).toFunctor = tensorRight (epsObj k) := hF
    rw [h2] at h1
    have := mono_epsIncl k
    exact not_mono_epsIncl_whiskerRight k
      (inferInstanceAs (Mono ((tensorRight (epsObj k)).map (epsIncl k))))
  · rintro ⟨⟨A, r⟩, hA⟩
    exact (DualTensorCatSanity.not_isExactModuleCategory_and_isEmpty_rigidCategory_dualNumber
      k).2.false (hA ▸ r)

end DualNumber

end TensorCat.RigidDualTensorCatSanity
