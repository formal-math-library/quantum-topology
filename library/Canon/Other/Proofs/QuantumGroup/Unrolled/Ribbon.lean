import Canon.Other.Proofs.Category.Ribbon
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Ribbon
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# The ribbon category of weight modules of the unrolled quantum group of `sl₂`

The flip after Ohtsuki's R-matrix is a braiding of the category of weight modules, and the inverse
of Ohtsuki's operator is a twist for it.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.UnrolledWeightModule

open UnrolledQuantumGroup

variable {r : ℕ} [r.AtLeastTwo]

/-- The braided category of weight modules: the braiding is the flip after the R-matrix
`q^(H ⊗ H / 2) ∑ {1}^(2n) / {n}! q^(n (n - 1) / 2) Eⁿ ⊗ Fⁿ`.


-/
instance braidedCategory : BraidedCategory (UnrolledWeightModule r) :=
  rMatrixBraidedCategory

/-- The category of weight modules is rigid: left duals come from right duals by the braiding. -/
instance rigidCategory : RigidCategory (UnrolledWeightModule r) :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

/-- The twist of a weight module: the inverse of Ohtsuki's operator `θ`. -/
def twistIso (X : UnrolledWeightModule r) : X ≅ X :=
  ObjectProperty.isoMk _ <| FinDimModule.isoMk
    (LinearEquiv.ofBijective (twistOperator X.obj)
      (bijective_twistOperator X)).symm.toFGModuleCatIso
    fun u => LinearMap.ext fun x =>
      ((symm_twistOperator_apply X _).trans (balancing_action X u x)).trans
        (congrArg (X.obj.action u) (symm_twistOperator_apply X x).symm)

lemma twistIso_eq_balancing (X : UnrolledWeightModule r) : twistIso X = balancing X :=
  Iso.ext <| ObjectProperty.hom_ext _ <| FinDimModule.hom_ext <| FGModuleCat.hom_ext <|
    LinearMap.ext fun x => symm_twistOperator_apply X x

lemma twistIso_naturality {X Y : UnrolledWeightModule r} (f : X ⟶ Y) :
    f ≫ (twistIso Y).hom = (twistIso X).hom ≫ f := by
  rw [twistIso_eq_balancing, twistIso_eq_balancing]
  let := pivotal (r := r)
  exact pivotalBalancing_naturality f

lemma twistIso_tensor (X Y : UnrolledWeightModule r) : (twistIso (X ⊗ Y)).hom =
    (β_ X Y).hom ≫ (β_ Y X).hom ≫ ((twistIso X).hom ⊗ₘ (twistIso Y).hom) := by
  rw [twistIso_eq_balancing, twistIso_eq_balancing, twistIso_eq_balancing]
  let := pivotal (r := r)
  exact pivotalBalancing_tensor X Y

lemma twistIso_rightDual (X : UnrolledWeightModule r) :
    (twistIso Xᘁ).hom = (twistIso X).homᘁ := by
  rw [twistIso_eq_balancing, twistIso_eq_balancing]
  exact (isDualCompatible_iff X).1 (isDualCompatible X)

/-- The ribbon category of weight modules of the restricted unrolled quantum group of `sl₂`: the
twist of a module is the action of the inverse of Ohtsuki's operator
`θ = K^(r-1) ∑ {1}^(2n) / {n}! q^(n (n - 1) / 2) S(Fⁿ) q^(-H² / 2) Eⁿ`.


-/
instance ribbonCategory : RibbonCategory (UnrolledWeightModule r) where
  twist := twistIso
  twist_naturality := twistIso_naturality
  twist_tensor := twistIso_tensor
  twist_rightDual := twistIso_rightDual

end Canon.UnrolledWeightModule
