/-
Tests for the dual category of a finite semisimple module category.
-/
import Canon.TensorCat.DualCategory
import Canon.TensorCat.DualTensorCategory.Sanity
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.FiberDual
import Canon.Lemmas.TensorCat.VecGDual
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tests for the dual category `C*_M`

* The category. The first component is the dual tensor category: the objects are the
  module endofunctors, the morphisms the natural transformations that commute with the module
  structures, the functor under `F ⊗ G` is the composite `F ∘ G`, and the unit object is the
  identity functor. On a finite semisimple category every linear functor with a module
  structure underlies an object.
* Duals. The functor under the right dual `Fᘁ` is left adjoint to the functor under `F`, with
  the coevaluation as unit and the evaluation as counit; the functor under the left dual `ᘁF`
  is right adjoint, likewise; and the same holds for every exact pairing in the dual category.
  The choice of the adjoints is harmless: every left adjoint of the functor under `F` is the
  functor under an object isomorphic to `Fᘁ`, every right adjoint the functor under an object
  isomorphic to `ᘁF`, and every dual of `F` is isomorphic to the chosen one. The module
  structures of the duals are determined by the adjunctions: they are the only ones with
  which the coevaluation of `Fᘁ` and the evaluation of `ᘁF` commute.
* Examples. For a finite semisimple rigid category acting on itself every object is isomorphic
  to `- ⊗ X` for an object `X`, the duals of `- ⊗ X` are `- ⊗ Y` for the duals `Y` of `X`, and
  the dual category is, with the opposite tensor product, tensor equivalent to the category.
  The finite-dimensional complex vector spaces acting on themselves are an example in the
  setting of the source. For the vector spaces graded by the symmetric group on three letters
  acting on themselves the tensor product of the dual category is not commutative.
* The fibre functors of a finite group `G`. The vector spaces are a module category over the
  `G`-graded vector spaces, with the representations of `G` as dual category, and over the
  representations of `G`, with the `G`-graded vector spaces as dual category; both with the
  opposite tensor product.
* Rigidity is a property. Any rigid structure on the dual tensor category has duals isomorphic
  to those of the dual category.
* Non-examples. For the complex vector spaces acting on themselves, `- ⊗ ℂ²` is an object that
  is not a dual of the identity functor. For the finitely generated modules over the dual
  numbers acting on themselves, which are not semisimple, the dual tensor category has no
  rigid structure.
-/

namespace TensorCat.DualCategorySanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

open dualCategory (toModuleEnd)

universe v₁ u₁ v u

section Structure

variable (k : Type v) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] (M : Type u) [Category.{v} M] [Preadditive M]
  [Linear k M] [MonoidalLeftAction C M] [ActionLinear k C M] [IsFiniteAbelian k M]
  [IsSemisimple M]

/-- The first component of the dual category is the dual tensor category. -/
theorem fst_dualCategory : (dualCategory k C M).1 = dualTensorCat k C M :=
  rfl

/-- Reading the dual category as the category of module endofunctors loses nothing: it is
bijective on objects and on the morphisms between two objects. -/
theorem bijective_toModuleEnd :
    Function.Bijective (toModuleEnd k C M).obj ∧
      ∀ F G : (dualCategory k C M).1, Function.Bijective
        ((toModuleEnd k C M).map : (F ⟶ G) → ((toModuleEnd k C M).obj F ⟶ _)) :=
  ⟨Function.bijective_id, fun _ _ => Function.bijective_id⟩

/-- The tensor product is composition of functors: the functor under `F ⊗ G` applies `G` first
and then `F`. -/
theorem toFunctor_tensorObj (F G : (dualCategory k C M).1) :
    ((toModuleEnd k C M).obj (F ⊗ G)).toFunctor =
      ((toModuleEnd k C M).obj G).toFunctor ⋙ ((toModuleEnd k C M).obj F).toFunctor :=
  rfl

/-- The unit object is the identity functor. -/
theorem toFunctor_tensorUnit :
    ((toModuleEnd k C M).obj (𝟙_ (dualCategory k C M).1)).toFunctor = 𝟭 M :=
  rfl

/-- On a finite semisimple category every additive linear functor with a module structure
underlies an object of the dual category with that module structure: such a functor is right
exact. -/
theorem exists_toFunctor_eq (F : M ⥤ M) [F.Additive] [F.Linear k] [hl : F.LeftLinear C] :
    ∃ G : (dualCategory k C M).1, ((toModuleEnd k C M).obj G).toFunctor = F ∧
      HEq ((toModuleEnd k C M).obj G).leftLinear hl := by
  have hc : PreservesFiniteColimits F := by
    obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := M)
    subst ha
    exact preservesFiniteColimits_of_isSemisimple k F
  exact ⟨⟨F, inferInstance, inferInstance, hc, hl⟩, rfl, HEq.rfl⟩

/-- The morphisms are the natural transformations that commute with the module structures: a
natural transformation between the functors under two objects is under a morphism, and then
under exactly one, exactly when it commutes with the module structures. -/
theorem existsUnique_natTrans_eq_iff (F G : (dualCategory k C M).1)
    (ν : ((toModuleEnd k C M).obj F).toFunctor ⟶ ((toModuleEnd k C M).obj G).toFunctor) :
    (∃! f : F ⟶ G, ModuleEnd.natTrans ((toModuleEnd k C M).map f) = ν) ↔
      ∀ (c : C) (m : M), δₗ ((toModuleEnd k C M).obj F).toFunctor c m ≫ c ⊴ₗ ν.app m =
        ν.app (c ⊙ₗ m) ≫ δₗ ((toModuleEnd k C M).obj G).toFunctor c m :=
  ⟨by rintro ⟨f, rfl, -⟩; exact ModuleEnd.δₗ_natTrans f,
    fun h => ⟨⟨ν, h⟩, rfl, fun _ hg => ModuleEnd.natTrans_injective _ _ hg⟩⟩

/-- An isomorphism of objects of the dual category gives an isomorphism of the values of their
functors at every object of `M`. -/
theorem nonempty_toFunctor_obj_iso {F G : (dualCategory k C M).1} (e : F ≅ G) (m : M) :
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

section Duals

variable (k : Type v) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] (M : Type u) [Category.{v} M] [Preadditive M]
  [Linear k M] [MonoidalLeftAction C M] [ActionLinear k C M] [IsFiniteAbelian k M]
  [IsSemisimple M]

/-- The left adjoint is the left dual of the source, Mathlib's right dual `Fᘁ`: the functor
under `Fᘁ` is left adjoint to the functor under `F`, the coevaluation `𝟙 ⟶ F ⊗ Fᘁ` is the unit
of the adjunction and the evaluation `Fᘁ ⊗ F ⟶ 𝟙` is its counit. -/
theorem exists_adjunction_rightDual (F : (dualCategory k C M).1) :
    ∃ adj : ((toModuleEnd k C M).obj Fᘁ).toFunctor ⊣ ((toModuleEnd k C M).obj F).toFunctor,
      ModuleEnd.natTrans ((toModuleEnd k C M).map (η_ F Fᘁ)) = adj.unit ∧
        ModuleEnd.natTrans ((toModuleEnd k C M).map (ε_ F Fᘁ)) = adj.counit :=
  haveI := ModuleEnd.isRightAdjoint_toFunctor ((toModuleEnd k C M).obj F)
  ⟨Adjunction.ofIsRightAdjoint ((toModuleEnd k C M).obj F).toFunctor, rfl, rfl⟩

/-- The right adjoint is the right dual of the source, Mathlib's left dual `ᘁF`: the functor
under `ᘁF` is right adjoint to the functor under `F`, the coevaluation `𝟙 ⟶ ᘁF ⊗ F` is the unit
of the adjunction and the evaluation `F ⊗ ᘁF ⟶ 𝟙` is its counit. -/
theorem exists_adjunction_leftDual (F : (dualCategory k C M).1) :
    ∃ adj : ((toModuleEnd k C M).obj F).toFunctor ⊣ ((toModuleEnd k C M).obj (ᘁF)).toFunctor,
      ModuleEnd.natTrans ((toModuleEnd k C M).map (η_ (ᘁF) F)) = adj.unit ∧
        ModuleEnd.natTrans ((toModuleEnd k C M).map (ε_ (ᘁF) F)) = adj.counit :=
  haveI := ModuleEnd.isLeftAdjoint_toFunctor ((toModuleEnd k C M).obj F)
  ⟨Adjunction.ofIsLeftAdjoint ((toModuleEnd k C M).obj F).toFunctor, rfl, rfl⟩

/-- Duals are adjoints for every exact pairing, not only for the chosen one. If `F` and `G`
are an exact pairing in the dual category, with coevaluation `𝟙 ⟶ F ⊗ G` and evaluation
`G ⊗ F ⟶ 𝟙`, then the functor under `G` is left adjoint to the functor under `F`, the unit of
the adjunction is the coevaluation and its counit is the evaluation. -/
theorem exists_adjunction_of_exactPairing (F G : (dualCategory k C M).1)
    [p : ExactPairing F G] :
    ∃ adj : ((toModuleEnd k C M).obj G).toFunctor ⊣ ((toModuleEnd k C M).obj F).toFunctor,
      adj.unit = ModuleEnd.natTrans ((toModuleEnd k C M).map (η_ F G)) ∧
        adj.counit = ModuleEnd.natTrans ((toModuleEnd k C M).map (ε_ F G)) := by
  obtain ⟨adj, h1, h2⟩ :=
    @DualTensorCatSanity.exists_adjunction_of_exactPairing k _ C _ _ _ _ M _ _ _ _ _ F G p
  exact ⟨adj, h1, h2⟩

/-- Every dual of an object is isomorphic to the chosen one. -/
theorem nonempty_iso_dual_of_exactPairing (F G : (dualCategory k C M).1) :
    (ExactPairing F G → Nonempty (G ≅ Fᘁ)) ∧ (ExactPairing G F → Nonempty (G ≅ ᘁF)) :=
  ⟨fun p => ⟨@rightDualIso _ _ _ F G Fᘁ p inferInstance⟩,
    fun p => ⟨@leftDualIso _ _ _ G (ᘁF) F p inferInstance⟩⟩

/-- The choice of the left adjoint is harmless: every left adjoint of the functor under `F` is
the functor under an object isomorphic to the right dual `Fᘁ`, with the module structure that
the adjunction gives it. -/
theorem exists_iso_rightDual_of_adjunction (F : (dualCategory k C M).1)
    (L : M ⥤ M) (adj : L ⊣ ((toModuleEnd k C M).obj F).toFunctor) :
    ∃ L' : (dualCategory k C M).1,
      ((toModuleEnd k C M).obj L').toFunctor = L ∧ Nonempty (L' ≅ Fᘁ) :=
  ⟨ModuleEnd.leftAdjoint ((toModuleEnd k C M).obj F) adj, rfl,
    ⟨@rightDualIso _ _ _ F _ Fᘁ
      (ModuleEnd.exactPairingLeftAdjoint ((toModuleEnd k C M).obj F) adj) inferInstance⟩⟩

/-- The choice of the right adjoint is harmless: every right adjoint of the functor under `F`
is the functor under an object isomorphic to the left dual `ᘁF`, with the module structure
that the adjunction gives it. -/
theorem exists_iso_leftDual_of_adjunction (F : (dualCategory k C M).1)
    (G : M ⥤ M) (adj : ((toModuleEnd k C M).obj F).toFunctor ⊣ G) :
    ∃ G' : (dualCategory k C M).1,
      ((toModuleEnd k C M).obj G').toFunctor = G ∧ Nonempty (G' ≅ ᘁF) :=
  haveI := ModuleEnd.preservesFiniteColimits_of_adjunction ((toModuleEnd k C M).obj F) adj
  ⟨ModuleEnd.rightAdjoint ((toModuleEnd k C M).obj F) adj, rfl,
    ⟨@leftDualIso _ _ _ _ (ᘁF) F
      (ModuleEnd.exactPairingRightAdjoint ((toModuleEnd k C M).obj F) adj) inferInstance⟩⟩

/-- The module structure of the right dual is determined by the adjunction: it is the only
family of morphisms `Fᘁ (c ⊙ m) ⟶ c ⊙ Fᘁ m` for which the coevaluation, the unit of the
adjunction, commutes with the module structures. -/
theorem eq_δₗ_rightDual (F : (dualCategory k C M).1) (c : C) (m : M)
    (d : ((toModuleEnd k C M).obj Fᘁ).toFunctor.obj (c ⊙ₗ m) ⟶
      c ⊙ₗ ((toModuleEnd k C M).obj Fᘁ).toFunctor.obj m)
    (hd : c ⊴ₗ (ModuleEnd.natTrans ((toModuleEnd k C M).map (η_ F Fᘁ))).app m =
      (ModuleEnd.natTrans ((toModuleEnd k C M).map (η_ F Fᘁ))).app (c ⊙ₗ m) ≫
        ((toModuleEnd k C M).obj F).toFunctor.map d ≫
          δₗ ((toModuleEnd k C M).obj F).toFunctor c
            (((toModuleEnd k C M).obj Fᘁ).toFunctor.obj m)) :
    d = δₗ ((toModuleEnd k C M).obj Fᘁ).toFunctor c m := by
  obtain ⟨adj, hu, -⟩ := exists_adjunction_rightDual k C M F
  exact eq_δₗ_of_unit adj _ hu c m ((Category.id_comp _).symm.trans
    (ModuleEnd.δₗ_natTrans ((toModuleEnd k C M).map (η_ F Fᘁ)) c m)) d hd

/-- The module structure of the left dual is determined by the adjunction: its inverse is the
only family of morphisms `d : c ⊙ ᘁF m ⟶ ᘁF (c ⊙ m)` with `F d ≫ ε = δₗ F ≫ c ⊴ₗ ε` for the
evaluation `ε`, the counit of the adjunction. -/
theorem eq_μₗ_leftDual (F : (dualCategory k C M).1) (c : C) (m : M)
    (d : c ⊙ₗ ((toModuleEnd k C M).obj (ᘁF)).toFunctor.obj m ⟶
      ((toModuleEnd k C M).obj (ᘁF)).toFunctor.obj (c ⊙ₗ m))
    (hd : ((toModuleEnd k C M).obj F).toFunctor.map d ≫
        (ModuleEnd.natTrans ((toModuleEnd k C M).map (ε_ (ᘁF) F))).app (c ⊙ₗ m) =
      δₗ ((toModuleEnd k C M).obj F).toFunctor c
          (((toModuleEnd k C M).obj (ᘁF)).toFunctor.obj m) ≫
        c ⊴ₗ (ModuleEnd.natTrans ((toModuleEnd k C M).map (ε_ (ᘁF) F))).app m) :
    d = μₗ ((toModuleEnd k C M).obj (ᘁF)).toFunctor c m := by
  obtain ⟨adj, -, hc⟩ := exists_adjunction_leftDual k C M F
  exact eq_μₗ_of_counit adj _ hc c m (((Category.assoc _ _ _).symm.trans
    (ModuleEnd.δₗ_natTrans ((toModuleEnd k C M).map (ε_ (ᘁF : (dualCategory k C M).1) F))
      c m)).trans
      (Category.comp_id _)) d hd

/-- Rigidity is a property: whatever rigid structure the dual tensor category is given, its
duals are isomorphic to the adjoints chosen by the dual category. -/
theorem nonempty_iso_of_rigidCategory (F G H : (dualCategory k C M).1)
    (hG : G = Fᘁ) (hH : H = ᘁF) (r : RigidCategory (dualCategory k C M).1) :
    Nonempty ((r.rightDual F).rightDual ≅ G) ∧ Nonempty ((r.leftDual F).leftDual ≅ H) := by
  subst hG hH
  exact ⟨(nonempty_iso_dual_of_exactPairing k C M F _).1 (r.rightDual F).exact,
    (nonempty_iso_dual_of_exactPairing k C M F _).2 (r.leftDual F).exact⟩

end Duals

section Regular

variable (k : Type v) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFiniteAbelian k C] [IsSemisimple C]

attribute [local instance] preservesFiniteColimits_tensorRight

/-- Example. For a finite semisimple rigid category acting on itself, tensoring on the right
with an object `X` is an object of the dual category, with the associativity constraint as
module structure, and every object of the dual category is isomorphic to one of these. -/
theorem exists_eq_rightMul_and_exists_iso_rightMul :
    (∀ X : C, ∃ F : (dualCategory k C C).1, (toModuleEnd k C C).obj F = rightMul k C X) ∧
      (∀ X c m : C, (rightMul k C X).toFunctor = tensorRight X ∧
        δₗ (rightMul k C X).toFunctor c m = (α_ c m X).hom) ∧
      ∀ F : (dualCategory k C C).1, ∃ X : C,
        Nonempty ((toModuleEnd k C C).obj F ≅ rightMul k C X) :=
  ⟨fun X => ⟨rightMul k C X, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩, fun F =>
    ⟨_, ⟨(rightMulObjIso k C ((toModuleEnd k C C).obj F)).symm⟩⟩⟩

/-- Example. For a finite semisimple rigid category acting on itself, the duals of `- ⊗ X` are
`- ⊗ Y` for the duals `Y` of `X`, on the other side. If `Y` is a right dual of `X`, so that
`- ⊗ X` is left adjoint to `- ⊗ Y`, then `- ⊗ X` is the right dual of `- ⊗ Y` and `- ⊗ Y` is
the left dual of `- ⊗ X`. -/
theorem nonempty_iso_dual_of_eq_rightMul (X Y : C) [ExactPairing X Y]
    (F G : (dualCategory k C C).1)
    (hF : (toModuleEnd k C C).obj F = rightMul k C X)
    (hG : (toModuleEnd k C C).obj G = rightMul k C Y) :
    Nonempty (F ≅ Gᘁ) ∧ Nonempty (G ≅ ᘁF) := by
  have hF' : F = (rightMul k C X : ModuleEnd k C C) := hF
  have hG' : G = (rightMul k C Y : ModuleEnd k C C) := hG
  obtain ⟨p⟩ := ModuleEndSanity.nonempty_exactPairing_rightMul k C X Y
  rw [← hF', ← hG'] at p
  exact ⟨(nonempty_iso_dual_of_exactPairing k C C G F).1 p,
    (nonempty_iso_dual_of_exactPairing k C C F G).2 p⟩

/-- The monoidal opposite of the dual category, the same category with the tensor product
`G ∘ F` of `F` and `G`, is preadditive with the sums of the dual category. -/
@[instance_reducible]
def mopPreadditive : Preadditive ((dualCategory k C C).1)ᴹᵒᵖ :=
  ModuleEnd.mopPreadditive

attribute [local instance] mopPreadditive

/-- The monoidal opposite of the dual category is `k`-linear with the scalar multiples of the
dual category. -/
@[instance_reducible]
def mopLinear : Linear k ((dualCategory k C C).1)ᴹᵒᵖ :=
  ModuleEnd.mopLinear

attribute [local instance] mopLinear

/-- Example. For a finite semisimple rigid category acting on itself the dual category is, with
the opposite tensor product, tensor equivalent to the category, by `X ↦ - ⊗ X`. -/
theorem isTensorEquivalent_mop_regular : IsTensorEquivalent k C ((dualCategory k C C).1)ᴹᵒᵖ :=
  isTensorEquivalent_mop_moduleEnd_self C

end Regular

section Examples

attribute [local instance] fgModuleCat_isFiniteAbelian fgModuleCat_isSemisimple
  preservesFiniteColimits_tensorRight mopPreadditive mopLinear

/-- The duals of the finite-dimensional complex vector spaces: the linear duals, Mathlib's
right duals, and the left duals that the symmetric braiding makes of them. -/
@[instance_reducible]
noncomputable def rigidCategoryFGModuleCatComplex : RigidCategory (FGModuleCat.{0} ℂ) :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

attribute [local instance] rigidCategoryFGModuleCatComplex

/-- Example in the setting of the source. The complex numbers are an algebraically closed
field. The finite-dimensional complex vector spaces are a tensor category and a finite abelian
category. Acting on themselves they are a finite semisimple module category; it is nonzero and
indecomposable, having exactly one simple object up to isomorphism. -/
theorem isTensor_and_isFiniteAbelian_and_isSemisimple_fgModuleCat_complex :
    IsAlgClosed ℂ ∧ IsTensor ℂ (FGModuleCat.{0} ℂ) ∧ IsFiniteAbelian ℂ (FGModuleCat.{0} ℂ) ∧
      IsSemisimple (FGModuleCat.{0} ℂ) ∧ (∃ V : FGModuleCat.{0} ℂ, Simple V) ∧
        ∀ V W : FGModuleCat.{0} ℂ, Simple V → Simple W → Nonempty (V ≅ W) := by
  refine ⟨inferInstance, fgModuleCat_isTensor, fgModuleCat_isFiniteAbelian,
    fgModuleCat_isSemisimple, ⟨_, fgModuleCat_simple_field⟩, fun V W _ _ => ?_⟩
  obtain ⟨e⟩ := fgModuleCat_simple_iso V
  obtain ⟨e'⟩ := fgModuleCat_simple_iso W
  exact ⟨e ≪≫ e'.symm⟩

/-- Example in the setting of the source. The dual category of the finite-dimensional complex
vector spaces acting on themselves is, with the opposite tensor product, tensor equivalent to
the category of finite-dimensional complex vector spaces. -/
theorem isTensorEquivalent_mop_fgModuleCat_complex :
    IsTensorEquivalent ℂ (FGModuleCat.{0} ℂ)
      ((dualCategory ℂ (FGModuleCat.{0} ℂ) (FGModuleCat.{0} ℂ)).1)ᴹᵒᵖ :=
  isTensorEquivalent_mop_regular ℂ (FGModuleCat.{0} ℂ)

/-- Example in the setting of the source. Let `V` be a finite-dimensional complex vector space
and `V*` its linear dual. In the dual category of the finite-dimensional complex vector spaces
acting on themselves there are objects `F` and `G` with the functors `- ⊗ V` and `- ⊗ V*`, and
for these `F` is the right dual of `G` and `G` is the left dual of `F`. -/
theorem exists_iso_dual_fgModuleCat_complex (V : FGModuleCat.{0} ℂ) :
    ∃ F G : (dualCategory ℂ (FGModuleCat.{0} ℂ) (FGModuleCat.{0} ℂ)).1,
      ((toModuleEnd ℂ (FGModuleCat.{0} ℂ) (FGModuleCat.{0} ℂ)).obj F).toFunctor =
          tensorRight V ∧
        ((toModuleEnd ℂ (FGModuleCat.{0} ℂ) (FGModuleCat.{0} ℂ)).obj G).toFunctor =
          tensorRight (FGModuleCat.FGModuleCatDual ℂ V) ∧
        Nonempty (F ≅ Gᘁ) ∧ Nonempty (G ≅ ᘁF) :=
  ⟨rightMul ℂ _ V, rightMul ℂ _ (FGModuleCat.FGModuleCatDual ℂ V), rfl, rfl,
    nonempty_iso_dual_of_eq_rightMul ℂ (FGModuleCat.{0} ℂ) V (FGModuleCat.FGModuleCatDual ℂ V)
      _ _ rfl rfl⟩

/-- Non-example. In the dual category of the finite-dimensional complex vector spaces acting on
themselves there is an object whose functor is `- ⊗ ℂ²`, and no such object is a right dual of
the unit object, the identity functor: the left adjoint of the identity functor is the
identity functor. -/
theorem exists_toFunctor_eq_and_not_nonempty_rightDual_tensorUnit_iso :
    (∃ G : (dualCategory ℂ (FGModuleCat.{0} ℂ) (FGModuleCat.{0} ℂ)).1,
      ((toModuleEnd ℂ (FGModuleCat.{0} ℂ) (FGModuleCat.{0} ℂ)).obj G).toFunctor =
        tensorRight (FGModuleCat.of ℂ (Fin 2 → ℂ))) ∧
      ∀ G : (dualCategory ℂ (FGModuleCat.{0} ℂ) (FGModuleCat.{0} ℂ)).1,
        ((toModuleEnd ℂ (FGModuleCat.{0} ℂ) (FGModuleCat.{0} ℂ)).obj G).toFunctor =
          tensorRight (FGModuleCat.of ℂ (Fin 2 → ℂ)) →
        ¬ Nonempty ((𝟙_ (dualCategory ℂ (FGModuleCat.{0} ℂ) (FGModuleCat.{0} ℂ)).1)ᘁ ≅ G) := by
  refine ⟨⟨rightMul ℂ _ (FGModuleCat.of ℂ (Fin 2 → ℂ)), rfl⟩, ?_⟩
  rintro G hG ⟨e⟩
  have e₁ : 𝟙_ (dualCategory ℂ (FGModuleCat.{0} ℂ) (FGModuleCat.{0} ℂ)).1 ≅ G :=
    (@rightDualIso _ _ _
      (𝟙_ (dualCategory ℂ (FGModuleCat.{0} ℂ) (FGModuleCat.{0} ℂ)).1)
      (𝟙_ (dualCategory ℂ (FGModuleCat.{0} ℂ) (FGModuleCat.{0} ℂ)).1) _
      inferInstance inferInstance) ≪≫ e
  obtain ⟨e₂⟩ := nonempty_toFunctor_obj_iso ℂ (FGModuleCat.{0} ℂ) (FGModuleCat.{0} ℂ) e₁
    (𝟙_ (FGModuleCat.{0} ℂ))
  rw [hG] at e₂
  have e₃ : 𝟙_ (FGModuleCat.{0} ℂ) ≅ FGModuleCat.of ℂ (Fin 2 → ℂ) := e₂ ≪≫ λ_ _
  have h := (FGModuleCat.isoToLinearEquiv e₃).finrank_eq
  have h1 : Module.finrank ℂ (𝟙_ (FGModuleCat.{0} ℂ) : FGModuleCat.{0} ℂ) = 1 :=
    Module.finrank_self ℂ
  have h2 : Module.finrank ℂ (FGModuleCat.of ℂ (Fin 2 → ℂ)) = 2 := by
    simp
  omega

end Examples

section Graded

attribute [local instance] preservesFiniteColimits_tensorRight

/-- Duals of the rational vector spaces graded by the symmetric group on three letters, a
fusion category. -/
@[instance_reducible]
noncomputable def rigidCategoryVecGPermThree :
    RigidCategory (VecG ℚ (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℚˣ)) :=
  (IsMultitensor.rigid (k := ℚ)).some

attribute [local instance] rigidCategoryVecGPermThree

/-- Example with a tensor product that is not commutative. Let the rational vector spaces
graded by the symmetric group on three letters act on themselves. In the dual category the
objects `F` and `G` that tensor on the right with the lines of degrees `(0 1)` and `(1 2)`
have `F ⊗ G` not isomorphic to `G ⊗ F`: on the unit object the two composites give lines of
the degrees `(1 2)(0 1)` and `(0 1)(1 2)`. -/
theorem exists_not_nonempty_tensorObj_iso_vecG :
    ∃ F G : (dualCategory ℚ (VecG ℚ (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℚˣ))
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

section Group

attribute [local instance] fgModuleCat_isFiniteAbelian fgModuleCat_isSemisimple

/-- Example: the fibre functor on graded spaces. For a finite group `G` the finite-dimensional
complex vector spaces are a module category over the `G`-graded ones, through the functor that
forgets the degrees; its dual category is, with the opposite tensor product, the category of
finite-dimensional representations of `G`. -/
theorem isTensorEquivalent_rep_dualCategory_forgetAction (G : Type) [Group G] [Finite G]
    [RigidCategory (VecG ℂ (1 : groupCohomology.mulCocycles₃ G ℂˣ))] :
    letI := VecG.forgetAction (k := ℂ) (G := G)
    letI := VecG.actionLinear_forgetAction ℂ G
    letI A := (dualCategory ℂ (VecG ℂ (1 : groupCohomology.mulCocycles₃ G ℂˣ))
      (FGModuleCat.{0} ℂ)).1
    letI : Preadditive Aᴹᵒᵖ := ModuleEnd.mopPreadditive
    letI : Linear ℂ Aᴹᵒᵖ := ModuleEnd.mopLinear
    IsTensorEquivalent ℂ (Action (FGModuleCat.{0} ℂ) G) Aᴹᵒᵖ :=
  VecG.isTensorEquivalent_rep_mop_moduleEnd ℂ G

/-- The category of the preceding example is rigid, so that the example is not empty. -/
theorem nonempty_rigidCategory_vecG (G : Type) [Group G] [Finite G] :
    Nonempty (RigidCategory (VecG ℂ (1 : groupCohomology.mulCocycles₃ G ℂˣ))) :=
  IsMultitensor.rigid (k := ℂ)

attribute [local instance] fiberAction actionLinear_fiber

/-- Example: the fibre functor on representations, the source's example for the Hopf algebra
`ℂ[G]`. The dual category of the representations of a finite group `G`, acting on vector spaces
through the fibre functor, is, with the opposite tensor product, the category of `G`-graded
vector spaces. -/
theorem isTensorEquivalent_vecG_dualCategory_fiber (G : Type) [Group G] [Finite G]
    [RigidCategory (FDRep ℂ G)] :
    letI A := (dualCategory ℂ (FDRep ℂ G) (FGModuleCat.{0} ℂ)).1
    letI : Preadditive Aᴹᵒᵖ := ModuleEnd.mopPreadditive
    letI : Linear ℂ Aᴹᵒᵖ := ModuleEnd.mopLinear
    IsTensorEquivalent ℂ (VecG ℂ (1 : groupCohomology.mulCocycles₃ G ℂˣ)) Aᴹᵒᵖ :=
  isTensorEquivalent_vecG_mop_moduleEnd_fdRep ℂ G

end Group

section DualNumber

/-- Non-example outside the setting of the source. For the finitely generated modules over the
dual numbers acting on themselves, which are not semisimple, no pair of a linear monoidal
category and a rigid structure on it has the dual tensor category as its first component:
tensoring with the module `(ε)` is an object of it without a right dual. -/
theorem not_exists_fst_eq_dualNumber (k : Type u) [Field k] :
    ¬ ∃ A : (Σ A : LinearMonoidalCat k, RigidCategory A), A.1 =
      dualTensorCat k (FGModuleCat.{u} (DualNumber k)) (FGModuleCat.{u} (DualNumber k)) := by
  rintro ⟨⟨A, r⟩, hA⟩
  exact (DualTensorCatSanity.not_isExactModuleCategory_and_isEmpty_rigidCategory_dualNumber
    k).2.false (hA ▸ r)

end DualNumber

end TensorCat.DualCategorySanity
