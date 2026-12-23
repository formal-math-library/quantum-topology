import Canon.PrTensor.Presentation.Proofs.TensPort.SegalPowers
import Canon.PrTensor.Presentation.Proofs.TensPort.EdgeSegal

/-!
# The space of a diagram of strings is a symmetric monoidal Segal space

Classification along a direction keeps gluing and essential constancy in the later directions. So
the classified columns of a Segal diagram of strings are a symmetric monoidal 3-fold Segal space,
and so is their replacement, the space of the diagram.
-/

open CategoryTheory Simplicial Opposite HomotopicalAlgebra

namespace BraidedDualizability.BrTensModel.Universe

open Canon

namespace TensorMoritaDiagram



open MultiSimplicialSpace

variable {P : TensorMoritaDiagram}

/-- The classified replaced columns are 3-fold Segal spaces at every level. -/
theorem IsSegalDiagram.isNFoldSegalSpace_classify_replacedColumns (hs : P.IsSegalDiagram)
    (h : P.IsStringDiagram) (m : ℕ) :
    (MultiSimplicialSpace.classify 0 (P.replacedColumns.level m)).IsNFoldSegalSpace := by
  have hB := h.isInjectivelyFibrant_replacedColumns
  have h₀ := hs.isSegalAlong_replacedColumns h m 0
  refine ⟨⟨fun k ↦ kanComplex_classify h₀ k, fun j k ↦ ?_⟩, fun j k hk ↦ ?_⟩
  · rcases eq_or_ne j 0 with rfl | hj
    · exact isSegalSpace_direction_classify_self h₀ k
    · exact GammaSpace.isSegalSpace_classify_of_gt (γ := SegalGamma.mk m) hB h₀ k
        (Fin.pos_iff_ne_zero.2 hj) (hs.isSegalSpace_direction_replacedColumns h m j)
  · fin_cases j
    · exact isWeakEquivalence_classify_toZeroAbove hk
    · exact GammaSpace.isWeakEquivalence_classify_toZeroAbove_of_gt (γ := SegalGamma.mk m) hB h₀
        (by decide) (P.isWeakEquivalence_map_replacedColumns_toZeroAbove m) k hk
    · have : IsIso (toZeroAbove (2 : Fin 3) k) := (isIso_pi_iff _).2 fun l ↦ by
        rw [show toZeroAbove (2 : Fin 3) k l = _ from dif_neg (not_lt.2 (Fin.le_last l))]
        exact (eqToIso
          (if_neg (not_lt.2 (Fin.le_last l)) : zeroAbove (2 : Fin 3) k l = k l).symm).isIso_hom
      exact @IsWeakEquivalence.of_isIso _ _ _
        (@Functor.map_isIso _ _ _ _ _ _ _ _ (isIso_op (toZeroAbove (2 : Fin 3) k)))

/-- The classified columns of a Segal diagram of strings are a symmetric monoidal 3-fold Segal
space. -/
theorem IsSegalDiagram.isSymmetricMonoidal_edgeStage (hs : P.IsSegalDiagram)
    (h : P.IsStringDiagram) : P.edgeStage.IsSymmetricMonoidalNFoldSegalSpace where
  isNFold m := (hs.isNFoldSegalSpace_classify_replacedColumns h m).of_levelwise
    (F := GammaSpace.levelClassifyMap 0 P.replacedColumns m) (fun _ ↦ IsWeakEquivalence.id _)
    fun k ↦ GammaSpace.kanComplex_classify_obj 0
      (fun m ↦ hs.isSegalAlong_replacedColumns h m 0) (SegalGamma.mk m, k)
  segal := GammaSpace.isWeakEquivalence_segalMap_classify h.isInjectivelyFibrant_replacedColumns
    (fun m ↦ hs.isSegalAlong_replacedColumns h m 0)
    (hs.isWeakEquivalence_segalMap_replacedColumns h)

/-- The space of a Segal diagram of strings is a symmetric monoidal 3-fold Segal space. -/
theorem IsSegalDiagram.isSymmetricMonoidal_moritaSpace (hs : P.IsSegalDiagram)
    (h : P.IsStringDiagram) : P.moritaSpace.IsSymmetricMonoidalNFoldSegalSpace :=
  GammaSpace.IsSymmetricMonoidalNFoldSegalSpace.of_levelwise (hs.isSymmetricMonoidal_edgeStage h)
    (InjectiveReplacement.isLevelwiseWeakEquivalence_unit P.edgeStage)
    (InjectiveReplacement.isInjectivelyFibrant (GammaSpace.kanComplex_classify_obj 0
      fun m ↦ hs.isSegalAlong_replacedColumns h m 0)).kanComplex_obj

end TensorMoritaDiagram

end BraidedDualizability.BrTensModel.Universe
