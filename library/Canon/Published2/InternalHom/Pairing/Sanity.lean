/-
Tests for the internal Hom of a bimodule category as a balanced functor.
-/
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.InternalHom.Sanity
import Canon.Lemmas.Links2.InternalHom.Semisimple
import Canon.Lemmas.TensorCat.ModuleCategory
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Published2.InternalHom.Pairing
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Tests for the internal Hom pairing

* Morphisms from the unit object to the pairing of `m` and `op p` are morphisms from `p` to `m`.
* The balancing is the evaluation of the duality, read through the evaluations of the internal Homs.
* Finite-dimensional vector spaces: the pairing exists, and its dimensions.
-/

namespace Published2.InternalHom.PairingSanity

open CategoryTheory MonoidalCategory MonoidalCategory.MonoidalLeftAction Opposite TensorCat

open scoped MonoidalRightAction

universe w v u

attribute [local instance] Linear.opLinear DualBimodule.leftAction

section General

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] (D : Type u) [Category.{v} D] [MonoidalCategory D] [LeftRigidCategory D]
  (M : Type u) [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [MonoidalRightAction D M] [BimoduleCategory C D M] [HasInternalHom C M]
  (h : IsRightExactBilinear k (internalHomBifunctor C M).flip)

/-- Morphisms from the unit object to the pairing of `m` and `op p` are the morphisms from `p` to
`m`. -/
theorem nonempty_unit_hom_equiv (m p : M) :
    Nonempty ((𝟙_ C ⟶ ((pairing k C D M h).functor.obj m).obj (op p)) ≃ (p ⟶ m)) :=
  ⟨((internalHomAdjunction C p).homEquiv (𝟙_ C) m).symm.trans ((λₗ p).homFromEquiv)⟩

/-- The balancing followed by the evaluation at `p ⊙ᵣ ᘁd` is the evaluation at `p` followed by the
evaluation of `d` on its left dual. -/
theorem balancing_ev (m : M) (d : D) (p : M) :
    ((pairing k C D M h).balancing m d (op p)).hom ⊵ₗ (p ⊙ᵣ (ᘁd : D)) ≫
        internalHomEv C (p ⊙ᵣ (ᘁd : D)) m =
      (BimoduleCategory.middleAssocIso _ p (ᘁd : D)).inv ≫
        (internalHomEv C p (m ⊙ᵣ d)) ⊵ᵣ (ᘁd : D) ≫
          (αᵣ m d (ᘁd : D)).inv ≫ m ⊴ᵣ ε_ (ᘁd : D) d ≫ (ρᵣ m).hom :=
  balancing_hom_ev C (ᘁd : D) d p m

end General

/-- The regular bimodule category of finite-dimensional vector spaces has the pairing, and the
pairing of `m` and `op p` has the dimension of the space of linear maps from `p` to `m`. -/
theorem finrank_pairing (m p : FGModuleCat.{0} ℚ) :
    letI : LeftRigidCategory (FGModuleCat.{0} ℚ) :=
      BraidedCategory.leftRigidCategoryOfRightRigidCategory
    letI := vecHasInternalHom_prepWitness
    ∃ h, Module.finrank ℚ (((pairing ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)
      h).functor.obj m).obj (op p)) = Module.finrank ℚ m * Module.finrank ℚ p := by
  let _ : LeftRigidCategory (FGModuleCat.{0} ℚ) :=
    BraidedCategory.leftRigidCategoryOfRightRigidCategory
  let _ := vecHasInternalHom_prepWitness
  have : IsLocallyFinite ℚ (FGModuleCat.{0} ℚ) := fgModuleCat_isLocallyFinite
  have : IsSemisimple (FGModuleCat.{0} ℚ) := fgModuleCat_isSemisimple
  obtain ⟨i⟩ := nonempty_internalHomFunctor_regular_iso p
  refine ⟨isRightExactBilinear ℚ _ _, (FGModuleCat.isoToLinearEquiv (i.app m)).finrank_eq.trans ?_⟩
  exact (Module.finrank_tensorProduct (S := ℚ) (M := m) (M' := Module.Dual ℚ p)).trans
    (by rw [Subspace.dual_finrank_eq])

end Published2.InternalHom.PairingSanity
