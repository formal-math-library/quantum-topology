import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.BimoduleUnrestrict
import Canon.PrTensor.Presentation.Proofs.Model.CellCollage
import Canon.PrTensor.Presentation.Proofs.Model.CollageEdgeRecognition

/-!
# Every diagram on an edge comes from a bimodule category

A code with cocontinuous actions of the codes of two presentable tensor categories becomes a
bimodule category over them by encoding, and the code of that bimodule category is equivalent to
it. Hence a collage on an edge between the codes of two tensor categories is, up to an equivalence
that is trivial at both ends, that of a bimodule category.

## Main definitions

* `BraidedDualizability.TensModel.TensorCatBimodule.ofCode`: the bimodule category of a coded one.

## Main results

* `BraidedDualizability.TensModel.exists_collageHom_edge`: the collages on an edge are those of
  bimodule categories.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Simplicial
open Canon

namespace BraidedDualizability.TensModel

universe u

variable {k : Type u} [Field k]

namespace TensorCatBimodule

variable (S T : Canon.TensorCat.{u, u, u + 1} k) (N : PrCode k)
  [MonoidalLeftAction (TensorCat.code S).Obj N.Obj]
  [MonoidalRightAction (TensorCat.code T).Obj N.Obj]
  [BimoduleCategory k (TensorCat.code S).Obj (TensorCat.code T).Obj N.Obj]
  [IsCocontinuousBimodule (TensorCat.code S).Obj (TensorCat.code T).Obj N.Obj]

/-- The bimodule category of a coded bimodule category over the codes of two tensor categories. -/
def ofCode : Canon.TensorCatBimodule S T :=
  letI := restrictLeftAction (TensorCat.encode S) N.Obj
  letI := restrictRightAction (TensorCat.encode T) N.Obj
  letI := BimoduleCategory.restrict (M := N.Obj) (TensorCat.encode S) (TensorCat.encode T)
    ((TensorCat.isCocontinuousLinear_encode S).isRightExactLinear k)
    ((TensorCat.isCocontinuousLinear_encode T).isRightExactLinear k)
  haveI := (TensorCat.isCocontinuousLinear_encode S).preservesColimits
  haveI := (TensorCat.isCocontinuousLinear_encode T).preservesColimits
  haveI h : IsCocontinuousBimodule S.carrier T.carrier N.Obj :=
    IsCocontinuousBimodule.restrict (C := (TensorCat.code S).Obj) (D := (TensorCat.code T).Obj)
      (TensorCat.encode S) (TensorCat.encode T)
  { carrier := N.Obj
    preservesColimits_left := h.preservesColimits_left
    preservesColimits_left' := h.preservesColimits_left'
    preservesColimits_right := h.preservesColimits_right
    preservesColimits_right' := h.preservesColimits_right' }

/-- The identity of a coded bimodule category, as a bimodule functor over the codes to the
bimodule category that it defines. -/
def toOfCode : BimoduleFunctor k (TensorCat.code S).Obj (TensorCat.code T).Obj N.Obj
    (ofCode S T N).carrier :=
  letI := restrictLeftAction (TensorCat.encode S) N.Obj
  letI := restrictRightAction (TensorCat.encode T) N.Obj
  letI := BimoduleCategory.restrict (M := N.Obj) (TensorCat.encode S) (TensorCat.encode T)
    ((TensorCat.isCocontinuousLinear_encode S).isRightExactLinear k)
    ((TensorCat.isCocontinuousLinear_encode T).isRightExactLinear k)
  BimoduleFunctor.unrestrict (TensorCat.decode S) (TensorCat.encode S) (TensorCat.decodeEncodeIso S)
    (TensorCat.decode T) (TensorCat.encode T) (TensorCat.decodeEncodeIso T)
    ((TensorCat.isCocontinuousLinear_decode S).isRightExactLinear k)
    ((TensorCat.isCocontinuousLinear_encode S).isRightExactLinear k)
    ((TensorCat.isCocontinuousLinear_decode T).isRightExactLinear k)
    ((TensorCat.isCocontinuousLinear_encode T).isRightExactLinear k)
    (M' := (ofCode S T N).carrier) (BimoduleFunctor.id k S.carrier T.carrier N.Obj)

/-- The cocontinuous bimodule functor from a coded bimodule category to the code of the bimodule
category that it defines. -/
def encodeOfCode : BimHom k (TensorCat.code S).Obj (TensorCat.code T).Obj N.Obj
    (code (ofCode S T N)).Obj :=
  ⟨(toOfCode S T N).comp (encode (ofCode S T N)),
    IsCocontinuousLinear.comp (G := (encode (ofCode S T N)).toFunctor)
      (show IsCocontinuousLinear k (toOfCode S T N).toFunctor from
        ⟨inferInstanceAs (𝟭 N.Obj).Additive, inferInstanceAs ((𝟭 N.Obj).Linear k),
          inferInstanceAs (PreservesColimitsOfSize.{u, u} (𝟭 N.Obj))⟩)
      (isCocontinuousLinear_encode _)⟩

/-- It is an equivalence of categories. -/
instance : (encodeOfCode S T N).obj.toFunctor.IsEquivalence :=
  @Functor.isEquivalence_trans _ _ _ _ _ _ (𝟭 N.Obj) (codeEquivalence (ofCode S T N)).inverse
    inferInstance (codeEquivalence (ofCode S T N)).isEquivalence_inverse

end TensorCatBimodule

/-- Every collage on `[1]` between the collages of two tensor categories is equivalent, by a
morphism that is the identity at both ends, to that of a bimodule category. -/
theorem exists_collageHom_edge {S T : Canon.TensorCat.{u, u, u + 1} k} (E : CollageData k ⦋1⦌)
    (h₁ : E.pullback (SimplexCategory.const ⦋0⦌ _ 0) = TensorCat.collage S)
    (h₀ : E.pullback (SimplexCategory.const ⦋0⦌ _ 1) = TensorCat.collage T) :
    ∃ (M : Canon.TensorCatBimodule S T) (H : CollageHom E (TensorCatBimodule.collage M)),
      (∀ i j h, (H.app i j h).IsEquivalence) ∧
        HEq (H.pullback (SimplexCategory.const ⦋0⦌ _ 0)) (CollageHom.id (TensorCat.collage S)) ∧
        HEq (H.pullback (SimplexCategory.const ⦋0⦌ _ 1)) (CollageHom.id (TensorCat.collage T)) := by
  obtain ⟨N, _, _, _, _, rfl⟩ := Collage.exists_eq_edge E h₁ h₀
  refine ⟨TensorCatBimodule.ofCode S T N,
      Collage.edgeMap (TensorCatBimodule.encodeOfCode S T N), ?_,
    heq_of_eq (Collage.edgeMap_pullback_source _), heq_of_eq (Collage.edgeMap_pullback_target _)⟩
  intro i j h
  fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
  exacts [inferInstanceAs (𝟭 (TensorCat.code S).Obj).IsEquivalence,
    inferInstanceAs (TensorCatBimodule.encodeOfCode S T N).obj.toFunctor.IsEquivalence,
    inferInstanceAs (𝟭 (TensorCat.code T).Obj).IsEquivalence]

end BraidedDualizability.TensModel

end
