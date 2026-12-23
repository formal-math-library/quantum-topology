/-
Tests for the dual tensor category of a module category.
-/
import Canon.TensorCat.DualTensorCategory
import Canon.TensorCat.DualTensorCategory.Widening.DualNumberOp
import Canon.TensorCat.OppositeDualCategory
import Canon.TensorCat.ModuleEnd.Sanity
import Canon.Lemmas.TensorCat.ExactModuleEndRigid
import Canon.Lemmas.TensorCat.ModuleCategoryNonExact
import Canon.Lemmas.TensorCat.ModuleEndRigid
import Canon.Lemmas.TensorCat.Vec
import Canon.Lemmas.TensorCat.VecG.CarryNotSelfDual
import Canon.Lemmas.TensorCat.VecG.Fusion

/-!
# Tests for the dual tensor category `C*_M`

* The category. Its objects and morphisms are the module endofunctors of
  `TensorCat.ModuleEnd` and their morphisms; the functor under the tensor product `F ⊗ G` is
  the composite `F ∘ G`, first `G` and then `F`; the unit object is the identity functor; the
  tensor product of morphisms is the horizontal composite. Every right exact functor with a
  module structure underlies an object, and the morphisms are the natural transformations that
  commute with the module structures.
* Duals. An exact pairing is an adjunction of the functors, with the coevaluation as unit and
  the evaluation as counit. When the objects of `C` have duals, a right exact right adjoint `G`
  of the functor under an object `F`, with the module structure that the adjunction gives it,
  is a dual of `F` with the counit `F G ⟶ 𝟭` as evaluation and the unit `𝟭 ⟶ G F` as
  coevaluation; likewise a left adjoint is a dual on the other side. For a finite exact
  module category over a multitensor category with enough projectives these adjoints exist and
  the dual tensor category is rigid; so it is also for a rigid category acting on a finite
  semisimple category.
* Examples. For a rigid category acting on itself the objects are the functors `- ⊗ X`, their
  tensor product is `(- ⊗ X) ⊗ (- ⊗ Y) ≅ - ⊗ (Y ⊗ X)`, and the dual tensor category is rigid.
  The finite-dimensional rational vector spaces acting on themselves are an exact module
  category over a multitensor category with enough projectives. The vector spaces graded by
  a finite group act on vector spaces, an exact module category, and the dual tensor category
  is the category of representations of the group with the opposite tensor product.
* The order of composition matters: for the carry cocycle of the group with three elements
  `Vec_G^ω` is the dual of its regular module category with the opposite composition and not
  with this one.
* Non-examples. A constant functor underlies no object. The finitely generated modules over
  the dual numbers acting on themselves are not an exact module category, and their dual
  tensor category is not rigid: tensoring with `(ε)` is an object with no right dual. In the
  opposite of that category, acting on itself, tensoring with `(ε)` is an additive, linear and
  left exact module functor that is not right exact, and it underlies no object.
-/

namespace TensorCat.DualTensorCatSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

open dualTensorCat (toModuleEnd)

universe w v₁ u₁ v₂ u₂ v u

section Structure

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M]

/-- The objects of the dual tensor category are the right exact module endofunctors. -/
theorem carrier_dualTensorCat : (dualTensorCat k C M : Type _) = ModuleEnd k C M :=
  rfl

/-- Reading the dual tensor category as the category of module endofunctors loses nothing: it
is bijective on objects and on the morphisms between two objects. -/
theorem bijective_toModuleEnd :
    Function.Bijective (toModuleEnd k C M).obj ∧
      ∀ F G : dualTensorCat k C M, Function.Bijective
        ((toModuleEnd k C M).map : (F ⟶ G) → ((toModuleEnd k C M).obj F ⟶ _)) :=
  ⟨Function.bijective_id, fun _ _ => Function.bijective_id⟩

/-- The tensor product is composition of functors: the functor under `F ⊗ G` applies `G` first
and then `F`. -/
theorem toFunctor_tensorObj (F G : dualTensorCat k C M) :
    ((toModuleEnd k C M).obj (F ⊗ G)).toFunctor =
      ((toModuleEnd k C M).obj G).toFunctor ⋙ ((toModuleEnd k C M).obj F).toFunctor :=
  rfl

/-- The unit object is the identity functor. -/
theorem toFunctor_tensorUnit :
    ((toModuleEnd k C M).obj (𝟙_ (dualTensorCat k C M))).toFunctor = 𝟭 M :=
  rfl

/-- The module structure of a tensor product is the composite of the two module structures,
and that of the unit object is the identity. -/
theorem δₗ_tensorObj_and_tensorUnit (F G : dualTensorCat k C M) (c : C) (m : M) :
    δₗ ((toModuleEnd k C M).obj (F ⊗ G)).toFunctor c m =
        ((toModuleEnd k C M).obj F).toFunctor.map
            (δₗ ((toModuleEnd k C M).obj G).toFunctor c m) ≫
          δₗ ((toModuleEnd k C M).obj F).toFunctor c
            (((toModuleEnd k C M).obj G).toFunctor.obj m) ∧
      δₗ ((toModuleEnd k C M).obj (𝟙_ (dualTensorCat k C M))).toFunctor c m = 𝟙 (c ⊙ₗ m) :=
  ⟨rfl, rfl⟩

/-- The tensor product of two morphisms is the horizontal composite of the natural
transformations under them. -/
theorem natTrans_tensorHom_app {F F' G G' : dualTensorCat k C M} (ν : F ⟶ F') (ξ : G ⟶ G')
    (m : M) :
    (ModuleEnd.natTrans ((toModuleEnd k C M).map (ν ⊗ₘ ξ))).app m =
      (ModuleEnd.natTrans ((toModuleEnd k C M).map ν)).app
          (((toModuleEnd k C M).obj G).toFunctor.obj m) ≫
        ((toModuleEnd k C M).obj F').toFunctor.map
          ((ModuleEnd.natTrans ((toModuleEnd k C M).map ξ)).app m) :=
  rfl

/-- Every right exact functor with a module structure underlies an object of the dual tensor
category with that module structure, when `M` has finite direct sums. -/
theorem exists_toFunctor_eq [HasZeroObject M] [HasBinaryBiproducts M] (F : M ⥤ M)
    [PreservesFiniteColimits F] [hl : F.LeftLinear C] :
    ∃ G : dualTensorCat k C M, ((toModuleEnd k C M).obj G).toFunctor = F ∧
      HEq ((toModuleEnd k C M).obj G).leftLinear hl :=
  ModuleEndSanity.exists_moduleEnd_of_preservesFiniteColimits (k := k) F

/-- The morphisms are the natural transformations that commute with the module structures: a
natural transformation between the functors under two objects is under a morphism, and then
under exactly one, exactly when it commutes with the module structures. -/
theorem existsUnique_natTrans_eq_iff (F G : dualTensorCat k C M)
    (ν : ((toModuleEnd k C M).obj F).toFunctor ⟶ ((toModuleEnd k C M).obj G).toFunctor) :
    (∃! f : F ⟶ G, ModuleEnd.natTrans ((toModuleEnd k C M).map f) = ν) ↔
      ∀ (c : C) (m : M), δₗ ((toModuleEnd k C M).obj F).toFunctor c m ≫ c ⊴ₗ ν.app m =
        ν.app (c ⊙ₗ m) ≫ δₗ ((toModuleEnd k C M).obj G).toFunctor c m :=
  ⟨by rintro ⟨f, rfl, -⟩; exact ModuleEnd.δₗ_natTrans f,
    fun h => ⟨⟨ν, h⟩, rfl, fun _ hg => ModuleEnd.natTrans_injective _ _ hg⟩⟩

end Structure

section Duals

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M]

/-- Dual objects are adjoint functors. If `F` and `G` are an exact pairing, with coevaluation
`𝟙 ⟶ F ⊗ G` and evaluation `G ⊗ F ⟶ 𝟙`, then the functor under `G` is left adjoint to the
functor under `F`; the unit of the adjunction is the coevaluation and its counit is the
evaluation. -/
theorem exists_adjunction_of_exactPairing (F G : dualTensorCat k C M) [ExactPairing F G] :
    ∃ adj : ((toModuleEnd k C M).obj G).toFunctor ⊣ ((toModuleEnd k C M).obj F).toFunctor,
      adj.unit = ModuleEnd.natTrans ((toModuleEnd k C M).map (η_ F G)) ∧
        adj.counit = ModuleEnd.natTrans ((toModuleEnd k C M).map (ε_ F G)) := by
  obtain ⟨adj, h1, h2⟩ := @ModuleEndSanity.exists_adjunction_of_exactPairing k _ C _ _ M _ _ _ _
    ((toModuleEnd k C M).obj F) ((toModuleEnd k C M).obj G) ‹ExactPairing F G›
  exact ⟨adj, h1, h2⟩

/-- The right adjoint is the right dual of the source. Let the objects of `C` have right
duals, and let `G` be a right exact right adjoint of the functor under an object `F`. Then `G`
is the functor under an object `G'` that is paired with `F`: the coevaluation `𝟙 ⟶ G' ⊗ F` is
the unit `𝟭 ⟶ G F` of the adjunction and the evaluation `F ⊗ G' ⟶ 𝟙` is its counit
`F G ⟶ 𝟭`. -/
theorem exists_exactPairing_of_rightAdjoint [RightRigidCategory C] (F : dualTensorCat k C M)
    (G : M ⥤ M) [PreservesFiniteColimits G] (adj : ((toModuleEnd k C M).obj F).toFunctor ⊣ G) :
    ∃ (G' : dualTensorCat k C M) (p : ExactPairing G' F),
      ((toModuleEnd k C M).obj G').toFunctor = G ∧
        HEq (ModuleEnd.natTrans ((toModuleEnd k C M).map p.coevaluation')) adj.unit ∧
          HEq (ModuleEnd.natTrans ((toModuleEnd k C M).map p.evaluation')) adj.counit :=
  ⟨ModuleEnd.rightAdjoint ((toModuleEnd k C M).obj F) adj,
    ModuleEnd.exactPairingRightAdjoint ((toModuleEnd k C M).obj F) adj, rfl, HEq.rfl, HEq.rfl⟩

/-- The left adjoint is the left dual of the source. Let the objects of `C` have left duals,
and let `L` be a left adjoint of the functor under an object `F`. Then `L` is the functor under
an object `L'` that is paired with `F`: the coevaluation `𝟙 ⟶ F ⊗ L'` is the unit `𝟭 ⟶ F L` of
the adjunction and the evaluation `L' ⊗ F ⟶ 𝟙` is its counit `L F ⟶ 𝟭`. -/
theorem exists_exactPairing_of_leftAdjoint [LeftRigidCategory C] (F : dualTensorCat k C M)
    (L : M ⥤ M) (adj : L ⊣ ((toModuleEnd k C M).obj F).toFunctor) :
    ∃ (L' : dualTensorCat k C M) (p : ExactPairing F L'),
      ((toModuleEnd k C M).obj L').toFunctor = L ∧
        HEq (ModuleEnd.natTrans ((toModuleEnd k C M).map p.coevaluation')) adj.unit ∧
          HEq (ModuleEnd.natTrans ((toModuleEnd k C M).map p.evaluation')) adj.counit :=
  ⟨ModuleEnd.leftAdjoint ((toModuleEnd k C M).obj F) adj,
    ModuleEnd.exactPairingLeftAdjoint ((toModuleEnd k C M).obj F) adj, rfl, HEq.rfl, HEq.rfl⟩

end Duals

section Rigidity

/-- The theorem of the source. Let `M` be a finite exact module category over a multitensor
category `C` with enough projective objects. Then the dual tensor category is rigid: every
right exact module endofunctor is exact and has both adjoints, which are its duals. -/
theorem nonempty_rigidCategory_dualTensorCat_of_isExact (k : Type v) [Field k]
    (C : Type u₁) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [IsMultitensor k C] [EnoughProjectives C] (M : Type u) [Category.{v} M] [Preadditive M]
    [Linear k M] [MonoidalLeftAction C M] [IsExactModuleCategory k C M] [IsFiniteAbelian k M] :
    Nonempty (RigidCategory (dualTensorCat k C M)) :=
  ModuleEnd.nonempty_rigidCategory_of_isExact k

/-- The theorem of the source for semisimple module categories. Let `C` be a rigid linear
monoidal category acting bilinearly on a finite semisimple linear abelian category `M`. Then
the dual tensor category is rigid: every right exact module endofunctor has a right exact right
adjoint and a left adjoint, and these are its duals. -/
theorem nonempty_rigidCategory_dualTensorCat_of_isSemisimple (k : Type v) [Field k]
    (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [RigidCategory C] (M : Type u) [Category.{v} M] [Preadditive M] [Linear k M]
    [MonoidalLeftAction C M] [ActionLinear k C M] [IsFiniteAbelian k M] [IsSemisimple M] :
    Nonempty (RigidCategory (dualTensorCat k C M)) :=
  ModuleEnd.nonempty_rigidCategory_of_isSemisimple k C M

end Rigidity

section Regular

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]

/-- Example. In the dual tensor category of a category acting on itself, tensoring on the
right with an object `X` is an object, with the associativity constraint as module structure,
and every object is isomorphic to one of these. -/
theorem exists_eq_rightMul_and_exists_iso_rightMul :
    (∀ X : C, ∃ F : dualTensorCat k C C, (toModuleEnd k C C).obj F = rightMul k C X) ∧
      (∀ X c m : C, (rightMul k C X).toFunctor = tensorRight X ∧
        δₗ (rightMul k C X).toFunctor c m = (α_ c m X).hom) ∧
      ∀ F : dualTensorCat k C C, ∃ X : C,
        Nonempty ((toModuleEnd k C C).obj F ≅ rightMul k C X) :=
  ⟨fun X => ⟨rightMul k C X, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩, fun F =>
    ⟨_, ⟨(rightMulObjIso k C ((toModuleEnd k C C).obj F)).symm⟩⟩⟩

/-- Example. The tensor product of the dual tensor category of a category acting on itself
reverses the tensor product: if the objects `F`, `G` and `H` are tensoring on the right with
`X`, with `Y` and with `Y ⊗ X`, then `F ⊗ G` is isomorphic to `H`. -/
theorem nonempty_tensorObj_iso_of_eq_rightMul (X Y : C) (F G H : dualTensorCat k C C)
    (hF : (toModuleEnd k C C).obj F = rightMul k C X)
    (hG : (toModuleEnd k C C).obj G = rightMul k C Y)
    (hH : (toModuleEnd k C C).obj H = rightMul k C (Y ⊗ X)) : Nonempty (F ⊗ G ≅ H) := by
  have hF' : F = (rightMul k C X : dualTensorCat k C C) := hF
  have hG' : G = (rightMul k C Y : dualTensorCat k C C) := hG
  have hH' : H = (rightMul k C (Y ⊗ X) : dualTensorCat k C C) := hH
  subst hF' hG' hH'
  exact ⟨rightMulTensorIso k C Y X⟩

/-- Example. For a rigid category acting on itself the dual tensor category is rigid. -/
theorem nonempty_rigidCategory_dualTensorCat_regular [RigidCategory C] :
    Nonempty (RigidCategory (dualTensorCat k C C)) :=
  ModuleEndSanity.nonempty_rigidCategory_moduleEnd_regular k C

end Regular

section Examples

/-- Example of the source's kind. The finite-dimensional rational vector spaces are a
multitensor category with enough projective objects, they are an exact module category over
themselves, and their dual tensor category is rigid. -/
theorem isExactModuleCategory_and_rigid_fgModuleCat_rat :
    IsMultitensor ℚ (FGModuleCat.{0} ℚ) ∧ EnoughProjectives (FGModuleCat.{0} ℚ) ∧
      IsExactModuleCategory ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) ∧
        Nonempty (RigidCategory (dualTensorCat ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ))) := by
  have hf := fgModuleCat_isFusion (k := ℚ)
  refine ⟨hf.toIsMultifusion.toIsMultitensor,
    ⟨fun X => ⟨{ p := X, projective := fgModuleCat_projective X, f := 𝟙 X }⟩⟩,
    isExactModuleCategory_self ℚ _, ?_⟩
  exact ModuleEndSanity.nonempty_rigidCategory_moduleEnd_fgModuleCat_rat

/-- Non-example. The constant functor at the unit object of the finite-dimensional rational
vector spaces underlies no object of the dual tensor category of their regular module
category. -/
theorem not_exists_toFunctor_eq_const_unit_rat :
    ¬ ∃ F : dualTensorCat ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ),
      ((toModuleEnd ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)).obj F).toFunctor =
        (Functor.const (FGModuleCat.{0} ℚ)).obj (𝟙_ (FGModuleCat.{0} ℚ)) :=
  ModuleEndSanity.not_exists_moduleEnd_const_unit_rat

end Examples

section Graded

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M]

/-- The monoidal opposite of the dual tensor category, the same category with the tensor
product `G ∘ F` of `F` and `G`, is preadditive with the sums of the dual tensor category. -/
instance mopPreadditive : Preadditive (dualTensorCat k C M)ᴹᵒᵖ :=
  ModuleEnd.mopPreadditive

/-- The monoidal opposite of the dual tensor category is `k`-linear with the scalar multiples
of the dual tensor category. -/
instance mopLinear : Linear k (dualTensorCat k C M)ᴹᵒᵖ :=
  ModuleEnd.mopLinear

/-- Example of the source, a dual tensor category that is not the acting category. The
finite-dimensional vector spaces carry an action of the `G`-graded ones for which they are an
exact module category and for which the dual tensor category is, with the opposite tensor
product, the category of finite-dimensional representations of `G`. -/
theorem exists_isExactModuleCategory_vecG_isTensorEquivalent_rep (k : Type u) [Field k]
    (G : Type v) [Group G] [Finite G] :
    ∃ (_ : MonoidalLeftAction (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))
        (FGModuleCat.{u} k))
      (_ : IsExactModuleCategory k (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))
        (FGModuleCat.{u} k)),
      IsTensorEquivalent k (Action (FGModuleCat.{u} k) G)
        (dualTensorCat k (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))
          (FGModuleCat.{u} k))ᴹᵒᵖ :=
  ModuleEndSanity.exists_isExactModuleCategory_vecG_isTensorEquivalent_rep k G

end Graded

section DualNumber

variable (k : Type u) [Field k]

/-- The tensor product of finitely generated modules over the dual numbers is `k`-bilinear on
morphisms. -/
instance monoidalLinear_dualNumber : MonoidalLinear k (FGModuleCat.{u} (DualNumber k)) :=
  fgModuleCat_monoidalLinear_of_commRing k (DualNumber k)

/-- Example outside the source's setting. Tensoring with the module `(ε)` is an object of the
dual tensor category of the finitely generated modules over the dual numbers acting on
themselves: it is right exact. It is not left exact, as the next test uses. -/
theorem exists_toFunctor_eq_tensorRight_epsObj :
    ∃ F : dualTensorCat k (FGModuleCat.{u} (DualNumber k)) (FGModuleCat.{u} (DualNumber k)),
      ((toModuleEnd k (FGModuleCat.{u} (DualNumber k)) (FGModuleCat.{u} (DualNumber k))).obj
        F).toFunctor = tensorRight (epsObj k) := by
  have := isNoetherianRing_dualNumber k
  exact ⟨⟨tensorRight _, inferInstance, inferInstance,
    preservesFiniteColimits_tensorRight_fgModuleCat _, tensorRightLeftLinear _⟩, rfl⟩

/-- Non-example. An object of the dual tensor category of the modules over the dual numbers
whose functor is tensoring with `(ε)` has no right dual: the functor under a right dual would
be left adjoint to it, and tensoring with `(ε)` does not preserve the monomorphism
`(ε) ⟶ k[ε]`. -/
theorem isEmpty_hasRightDual_of_toFunctor_eq_tensorRight_epsObj
    (F : dualTensorCat k (FGModuleCat.{u} (DualNumber k)) (FGModuleCat.{u} (DualNumber k)))
    (hF : ((toModuleEnd k (FGModuleCat.{u} (DualNumber k))
      (FGModuleCat.{u} (DualNumber k))).obj F).toFunctor = tensorRight (epsObj k)) :
    IsEmpty (HasRightDual F) := by
  refine ⟨fun _ => ?_⟩
  obtain ⟨adj, -, -⟩ := exists_adjunction_of_exactPairing k _ _ F (Fᘁ)
  have h1 := Functor.preservesMonomorphisms_of_adjunction adj
  rw [hF] at h1
  have := mono_epsIncl k
  exact not_mono_epsIncl_whiskerRight k
    (inferInstanceAs (Mono ((tensorRight (epsObj k)).map (epsIncl k))))

/-- Non-example. The finitely generated modules over the dual numbers acting on themselves are
not an exact module category, and their dual tensor category is not rigid. -/
theorem not_isExactModuleCategory_and_isEmpty_rigidCategory_dualNumber :
    ¬ IsExactModuleCategory k (FGModuleCat.{u} (DualNumber k))
        (FGModuleCat.{u} (DualNumber k)) ∧
      IsEmpty (RigidCategory (dualTensorCat k (FGModuleCat.{u} (DualNumber k))
        (FGModuleCat.{u} (DualNumber k)))) := by
  refine ⟨not_isExactModuleCategory_dualNumber k, ⟨fun _ => ?_⟩⟩
  obtain ⟨F, hF⟩ := exists_toFunctor_eq_tensorRight_epsObj k
  exact (isEmpty_hasRightDual_of_toFunctor_eq_tensorRight_epsObj k F hF).false inferInstance

/-- Non-example: right exactness is a condition on the objects. The opposite of the category of
finitely generated modules over the dual numbers acts on itself by the tensor product of
modules. There, tensoring with `(ε)` is additive and `k`-linear, it has a module structure, the
associativity constraint, and it preserves finite limits; it does not preserve finite colimits,
and it is the functor under no object of the dual tensor category. -/
theorem not_exists_toFunctor_eq_tensorRight_eps_dualNumberOp :
    (tensorRight (DualNumberOp.eps k)).Additive ∧ (tensorRight (DualNumberOp.eps k)).Linear k ∧
      Nonempty ((tensorRight (DualNumberOp.eps k)).LeftLinear (DualNumberOp k)) ∧
        PreservesFiniteLimits (tensorRight (DualNumberOp.eps k)) ∧
          ¬ PreservesFiniteColimits (tensorRight (DualNumberOp.eps k)) ∧
            ¬ ∃ F : dualTensorCat k (DualNumberOp k) (DualNumberOp k),
              ((toModuleEnd k (DualNumberOp k) (DualNumberOp k)).obj F).toFunctor =
                tensorRight (DualNumberOp.eps k) := by
  refine ⟨inferInstance, inferInstance, ⟨tensorRightLeftLinear _⟩,
    DualNumberOp.preservesFiniteLimits_tensorRight_eps k,
    DualNumberOp.not_preservesFiniteColimits_tensorRight_eps k, ?_⟩
  rintro ⟨F, hF⟩
  have h := ((toModuleEnd k (DualNumberOp k) (DualNumberOp k)).obj F).preservesFiniteColimits
  rw [hF] at h
  exact DualNumberOp.not_preservesFiniteColimits_tensorRight_eps k h

end DualNumber

section Order

open groupCohomology

/-- The order of composition matters. For the carry cocycle on the group with three elements,
`Vec_G^ω` is tensor equivalent to the dual of its regular module category with the opposite
composition, `TensorCat.oppositeDualCat`, and not to the dual tensor category itself. -/
theorem carryCocycle_not_isTensorEquivalent_dualTensorCat :
    let C := VecG ℂ (mulCocycles₃.ofCircle carryCocycleB isMulCocycle₃_carryCocycle)
    IsTensorEquivalent ℂ C (oppositeDualCat ℂ C C) ∧
      ¬ IsTensorEquivalent ℂ C (dualTensorCat ℂ C C) := by
  intro C
  obtain ⟨_⟩ := IsMultitensor.rigid (k := ℂ) (C := C)
  have : ∀ X : C, PreservesFiniteColimits (tensorRight X) := preservesFiniteColimits_tensorRight
  have : IsExactModuleCategory ℂ C C := isExactModuleCategory_self ℂ C
  exact ⟨isTensorEquivalent_mop_moduleEnd_self C,
    VecG.not_isTensorEquivalent_moduleEnd_carryCocycle⟩

end Order

end TensorCat.DualTensorCatSanity
