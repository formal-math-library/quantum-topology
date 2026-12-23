import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.Bridge.Proofs.HigherCat.Duals.Reflect
import Canon.Bridge.Proofs.HigherCat.NFoldConverse
import Canon.CobordismGeneral.DualPart.Proofs.CellsLevels
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Cells
import Canon.Lemmas.HigherCat.SegalSpaceInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Invariance
import Canon.Tangle.Higher.Evaluation
import Canon.TangleGeneral.Assembly.Proofs.Targets

/-!
# Replacing targets of tangle theories

Being a target for tangles is invariant under levelwise weak equivalences of spaces with Kan
levels: in a complete direction an invertible cell is a path, so adjoints of cells are adjoints
up to paths, which are invariant.  So a target may be replaced by its cobar construction, which is
injectively fibrant.

## Main results

* `TangleGeneral.IsTangleTarget.of_isWeakEquivalence`: invariance of targets.
* `TangleGeneral.IsTangleTarget.replacement`: the cobar construction of a target is one.
* `TangleGeneral.constAt_comp`: the image of a base point.
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace TangleGeneral

variable {N k : ℕ} {C C' : NUpleSimplicialSpace.{0} N}

/-- In a complete direction, adjoints of cells are adjoints up to paths. -/
theorem admitsAdjointCells_of_admitsAdjoints {j : ℕ} (hj : j < N) (hc : SatisfiesCSS C ⟨j, hj⟩)
    (h : AdmitsAdjoints j C) : Bridge.AdmitsAdjointCells (C.cells j) := fun f ↦ by
  have hrow := CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row hj hc (op ⦋1⦌)
  obtain ⟨⟨l, ω, hω, -, e, he, hs, ht⟩, ⟨r, ω', hω', ⟨e', he', hs', ht'⟩, -⟩⟩ := h f
  have h₁ := CobordismLow.DimensionTwo.DualPart.π₀_eq_of_isIso_arrow hrow e' he'
  have h₂ := CobordismLow.DimensionTwo.DualPart.π₀_eq_of_isIso_arrow hrow e he
  rw [hs', ht'] at h₁
  rw [hs, ht] at h₂
  exact ⟨⟨ω', hω', h₁.symm⟩, ⟨ω, hω, h₂.symm⟩⟩

/-- The Segal condition and globularity are invariant. -/
theorem isNFoldSegal_of_isWeakEquivalence (φ : C ⟶ C')
    (hφ : ∀ K, HigherCat.IsWeakEquivalence (φ.app K)) (hC : IsNFoldSegal C)
    (kC : ∀ K, SSet.KanComplex (C.obj K)) (kC' : ∀ K, SSet.KanComplex (C'.obj K)) :
    IsNFoldSegal C' :=
  Bridge.isNFoldSegal_of_canon ((Bridge.canon_isNFoldSegalSpace hC kC).of_levelwise (F := φ)
    (fun K ↦ (Bridge.isWeakEquivalence_iff _).2 (hφ K)) kC')

/-- **Targets for tangles are invariant** under levelwise weak equivalences of spaces with Kan
levels. -/
theorem IsTangleTarget.of_isWeakEquivalence (hC : IsTangleTarget k C) (φ : C ⟶ C')
    (hφ : ∀ K, HigherCat.IsWeakEquivalence (φ.app K)) (kC' : ∀ K, SSet.KanComplex (C'.obj K)) :
    IsTangleTarget k C' where
  isNFoldSegal := isNFoldSegal_of_isWeakEquivalence φ hφ hC.isNFoldSegal
    (fun K ↦ hC.kanComplex K.unop) kC'
  kanComplex _ := kC' _
  satisfiesCSS i hi m :=
    (isCompleteSegalSpace_iff_of_isWeakEquivalence
      (Functor.whiskerLeft (sliceFunctor i (zeroAfter i m)).op φ) (fun _ ↦ hφ _)
      (fun _ ↦ hC.kanComplex _) fun _ ↦ kC' _).1 (hC.satisfiesCSS i hi m)
  admitsAdjoints j hj hjN :=
    Bridge.AdmitsAdjointCells.admitsAdjoints kC'
      ((Bridge.admitsAdjointCells_cells_iff j φ (fun K ↦ hC.kanComplex K.unop) kC' hφ).1
        (admitsAdjointCells_of_admitsAdjoints hjN (hC.satisfiesCSS ⟨j, hjN⟩ hj)
          (hC.admitsAdjoints j hj hjN)))

/-- The unit of the cobar construction is a levelwise weak equivalence. -/
theorem isWeakEquivalence_unit_app (C : NUpleSimplicialSpace.{0} N)
    (K : (Fin N → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((Canon.InjectiveReplacement.unit C).app K) :=
  (Bridge.isWeakEquivalence_iff _).1
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit C K)

/-- **The cobar construction of a target is a target**, injectively fibrant. -/
theorem IsTangleTarget.replacement (hC : IsTangleTarget k C) :
    IsTangleTarget k (Canon.InjectiveReplacement.obj C) :=
  hC.of_isWeakEquivalence (Canon.InjectiveReplacement.unit C) (isWeakEquivalence_unit_app C)
    (Canon.InjectiveReplacement.isInjectivelyFibrant fun K ↦ hC.kanComplex K.unop).kanComplex_obj

/-- The image of an object under a map. -/
abbrev imageObj (φ : C ⟶ C') (x : C.Obj) : C'.Obj :=
  (φ.app (op (zeroIndex N))).app (op ⦋0⦌) x

/-- A map carries constant maps to constant maps. -/
theorem constAt_comp {A : NUpleSimplicialSpace.{0} N} (φ : C ⟶ C') (x : C.Obj) :
    A.constAt x ≫ φ = A.constAt (imageObj φ x) := by
  ext m : 2
  refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (φ.naturality (toZero m.unop).op) (op ⦋0⦌)) x

end TangleGeneral
