/-
Tests for the centralizer of the modules of a Hopf algebra.
-/
import Canon.Published.HopfMonad.DoubleCentralizer
import Canon.TensorCat.DualCoend
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for the centralizer of the modules of a Hopf algebra

* The coend of `X` has dimension `dim H · dim X`, and at the unit object it is the coend of
  `Y ⊗ Y∨`.
* The transformation at the unit object is the unit of the monad `D(H) ⊗_H -`, and the transposed
  transformation followed by the unit is the R-matrix of the double.
-/

noncomputable section

namespace Published.HopfMonad.DoubleCentralizerSanity

universe u

open CategoryTheory MonoidalCategory MonoidalOpposite TensorProduct
open Hopf Hopf.FDRep Hopf.DrinfeldDouble

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

attribute [local instance] FDRep.rigidCategory MonoidalOpposite.rightRigidCategory

/-- Value. The members of the universal dinatural transformation. -/
theorem doubleCentralizer_ι (X Y : FDRep k H) (y : Y.V) (x : X.V) (f : Module.Dual k Y.V) :
    underlyingMap ((doubleCentralizer k H).ι (mop X) (mop Y)).unmop (y ⊗ₜ[k] (x ⊗ₜ[k] f)) =
      inducedMk (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) X
        (dualInclusion k H (matrixCoeff Y.ρ (y ⊗ₜ[k] f))) x :=
  rfl

/-- Value. At the unit object the transformation is the unit of the monad `D(H) ⊗_H -`. -/
theorem doubleCentralizer_ι_unit (X : FDRep k H) (x : X.V) :
    underlyingMap ((doubleCentralizer k H).ι (mop X) (mop (𝟙_ (FDRep k H)))).unmop
        ((1 : k) ⊗ₜ[k] (x ⊗ₜ[k] (LinearMap.id : k →ₗ[k] k))) =
      underlyingMap ((doubleMonad k H).η.app X) x := by
  refine congrArg (fun b => inducedMk (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) X b x) ?_
  refine (congrArg (dualInclusion k H) coendLeg_unit_one_tmul_id).trans ?_
  exact (congrArg (inl k H) (by ext; rfl)).trans (inl_one k H)

/-- Property. At the unit object `D(H) ⊗_H k` is the coend of the category, that is, of `Y ⊗ Y∨`. -/
theorem isDualCoend_unit :
    TensorCat.IsDualCoend (𝟭 (FDRep k H))
      ((doubleCentralizer k H).cowedge (mop (𝟙_ (FDRep k H)))).pt.unmop fun Y =>
        Y ◁ (λ_ (ᘁY : FDRep k H)).inv ≫
          ((doubleCentralizer k H).ι (mop (𝟙_ (FDRep k H))) (mop Y)).unmop := by
  refine ⟨fun Y Z f => ?_, fun W g hg => ?_⟩
  · have h := doubleLeg_dinatural (𝟙_ (FDRep k H)) f
    change f ▷ (ᘁZ : FDRep k H) ≫ Z ◁ (λ_ (ᘁZ : FDRep k H)).inv ≫ doubleLeg (𝟙_ (FDRep k H)) Z =
      Y ◁ (ᘁf) ≫ Y ◁ (λ_ (ᘁY : FDRep k H)).inv ≫ doubleLeg (𝟙_ (FDRep k H)) Y
    rw [← whisker_exchange_assoc, h, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, leftUnitor_inv_naturality]
  · have hw ⦃Y Z : FDRep k H⦄ (f : Y ⟶ Z) :
        f ▷ (𝟙_ (FDRep k H) ⊗ (ᘁZ : FDRep k H)) ≫ Z ◁ (λ_ (ᘁZ : FDRep k H)).hom ≫ g Z =
          Y ◁ 𝟙_ (FDRep k H) ◁ (ᘁf) ≫ Y ◁ (λ_ (ᘁY : FDRep k H)).hom ≫ g Y := by
      have h : f ▷ (ᘁZ : FDRep k H) ≫ g Z = Y ◁ (ᘁf) ≫ g Y := hg f
      rw [← whisker_exchange_assoc, h, ← MonoidalCategory.whiskerLeft_comp_assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc, leftUnitor_naturality]
    obtain ⟨h, hh, hu⟩ := existsUnique_doubleLeg_comp _ hw
    refine ⟨h, fun Y => ?_, fun (h' : (doubleMonad k H).obj (𝟙_ (FDRep k H)) ⟶ W) hh' =>
      hu h' fun Y => ?_⟩
    · exact (Category.assoc _ _ _).trans ((congrArg _ (hh Y)).trans (by simp))
    · have e : Y ◁ (λ_ (ᘁY : FDRep k H)).inv ≫ doubleLeg (𝟙_ (FDRep k H)) Y ≫ h' = g Y :=
        (Category.assoc _ _ _).symm.trans (hh' Y)
      rw [← e, whiskerLeft_hom_inv_assoc]

/-- Value. The transposed transformation `Y ⊗ X ⟶ (D(H) ⊗_H X) ⊗ Y` sends `y ⊗ x` to
`∑ (eⁱ ⊗ x) ⊗ eᵢ y`. -/
theorem transpose_doubleLeg_tmul (X Y : FDRep k H) (y : Y.V) (x : X.V) :
    (𝟙 (Y ⊗ X) ⊗≫ (Y ⊗ X) ◁ η_ (ᘁY : FDRep k H) Y ⊗≫ doubleLeg X Y ▷ Y).1 (y ⊗ₜ[k] x) =
      ∑ i, inducedMk (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) X
        (dualInclusion k H ((Module.finBasis k H).coord i)) x ⊗ₜ[k]
          Y.ρ (Module.finBasis k H i) y := by
  let M := (induce (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H)).obj X
  let g : X ⟶ DoubleCenter.restrictObj M := (doubleMonad k H).η.app X
  have e : doubleLeg X Y = moduleLeg M g Y := hom_ext (eq_moduleLeg_of_tmul fun _ _ _ => rfl)
  have h : (𝟙 (Y ⊗ X) ⊗≫ (Y ⊗ X) ◁ η_ (ᘁY : FDRep k H) Y ⊗≫ moduleLeg M g Y ▷ Y).1 (y ⊗ₜ[k] x) =
      ∑ i, M.ρ (dualInclusion k H ((Module.finBasis k H).coord i)) (g.1 x) ⊗ₜ[k]
        Y.ρ (Module.finBasis k H i) y := by
    rw [transpose_moduleLeg]
    exact halfMap_tmul (DoubleCenter.formRep M) Y.ρ y (g.1 x)
  rw [e]
  refine h.trans (Finset.sum_congr rfl fun i _ =>
    congrArg (· ⊗ₜ[k] Y.ρ (Module.finBasis k H i) y) ?_)
  exact congrArg (fun b => inducedMk (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) X b x)
    (mul_one _)

/-- Property. The transposed transformation followed by the unit of the monad is the R-matrix of the
double. -/
theorem transpose_doubleLeg_unit (X Y : FDRep k H) :
    (𝟙 (Y ⊗ X) ⊗≫ (Y ⊗ X) ◁ η_ (ᘁY : FDRep k H) Y ⊗≫ doubleLeg X Y ▷ Y) ≫
      (doubleMonad k H).obj X ◁ (doubleMonad k H).η.app Y = doubleMonadRMatrix k H Y X := by
  refine hom_ext (TensorProduct.ext' fun y x => ?_)
  let φ : H →ₐ[k] DrinfeldDouble k H := inrBialgHom k H
  have h : (doubleMonadRMatrix k H Y X).1 (y ⊗ₜ[k] x) = (TensorProduct.comm k _ _).toLinearMap
      (tensorAction (inducedObj φ Y) (inducedObj φ X) (rMatrix k H)
        (inducedMk φ Y 1 y ⊗ₜ[k] inducedMk φ X 1 x)) := rfl
  rw [rMatrix_eq_sum k H (Module.finBasis k H), map_sum, LinearMap.sum_apply, map_sum] at h
  refine (congrArg ((inducedMk φ Y 1).lTensor (InducedSpace φ X))
    (transpose_doubleLeg_tmul X Y y x)).trans (Eq.trans ?_ h.symm)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => congrArg₂ (· ⊗ₜ[k] ·) ?_ ?_
  · exact (congrArg (fun b => inducedMk φ X b x) (mul_one _)).symm
  · refine (inducedMk_mul φ Y 1 (Module.finBasis k H i) y).symm.trans ?_
    exact congrArg (fun b => inducedMk φ Y b y) ((one_mul _).trans (mul_one _).symm)

/-- Value. The coend of `X` has dimension `dim H · dim X`. -/
theorem finrank_doubleCentralizer (X : FDRep k H) :
    Module.finrank k ((doubleCentralizer k H).cowedge (mop X)).pt.unmop.V =
      Module.finrank k H * Module.finrank k X.V := by
  refine (doubleEquiv X).finrank_eq.trans ?_
  rw [Module.finrank_tensorProduct, Subspace.dual_finrank_eq]

/-- Value. For the group algebra of the group of order two and the coefficient `f` of the unit, the
member of the transformation at the regular representation sends `g ⊗ 1 ⊗ f` to the class of the
linear form that is the coefficient of `g`. -/
theorem doubleCentralizer_ι_groupAlgebra :
    let H := MonoidAlgebra ℚ (Multiplicative (ZMod 2))
    let g : H := MonoidAlgebra.single (Multiplicative.ofAdd 1) 1
    let f : Module.Dual ℚ H := Finsupp.lapply 1 ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap
    TensorProduct.rid ℚ (Module.Dual ℚ H) (doubleEquiv (𝟙_ (FDRep ℚ H))
      (underlyingMap ((doubleCentralizer ℚ H).ι (mop (𝟙_ (FDRep ℚ H)))
        (mop (leftRegular ℚ H))).unmop (g ⊗ₜ[ℚ] ((1 : ℚ) ⊗ₜ[ℚ] f)))) g = 1 := by
  intro H g f
  have h : doubleEquiv (𝟙_ (FDRep ℚ H)) ((doubleLeg (𝟙_ (FDRep ℚ H)) (leftRegular ℚ H)).1
      (g ⊗ₜ[ℚ] ((1 : ℚ) ⊗ₜ[ℚ] f))) = matrixCoeff (Algebra.lmul ℚ H) (g ⊗ₜ[ℚ] f) ⊗ₜ[ℚ] (1 : ℚ) :=
    doubleEquiv_dualInclusion _ _
  have hg : g * g = 1 := by
    rw [MonoidAlgebra.single_mul_single, one_mul]
    rfl
  have e : TensorProduct.rid ℚ (Module.Dual ℚ H)
      (matrixCoeff (Algebra.lmul ℚ H) (g ⊗ₜ[ℚ] f) ⊗ₜ[ℚ] (1 : ℚ)) g = f (g * g) := by
    rw [TensorProduct.rid_tmul, one_smul]
    rfl
  refine (congrArg (fun t => TensorProduct.rid ℚ (Module.Dual ℚ H) t g) h).trans (e.trans ?_)
  rw [hg]
  change (MonoidAlgebra.single (1 : Multiplicative (ZMod 2)) (1 : ℚ)).coeff 1 = 1
  simp

end Published.HopfMonad.DoubleCentralizerSanity

end
