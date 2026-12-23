import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.BimoduleTransport
import Canon.PrTensor.Presentation.Proofs.Model.BimHom
import Canon.PrTensor.Presentation.Proofs.Model.BimoduleRestriction
import Canon.PrTensor.Presentation.Proofs.Model.TensorTransport

/-!
# Coded bimodule categories

Bimodule categories of presentable tensor categories have codes on which the codes of the two
tensor categories act cocontinuously, and cocontinuous bimodule functors move to the codes.

* `BraidedDualizability.TensModel.TensorCatBimodule.code`: a code of a bimodule category.
* `BraidedDualizability.TensModel.TensorCatBimodule.codeMap`: cocontinuous bimodule functors and
  their transformations on codes.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear
open Canon

namespace BraidedDualizability.TensModel

universe u v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

section Conjugation

variable {k : Type u} [CommRing k]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {M' : Type u₃} [Category.{v₃} M'] [Preadditive M'] [Linear k M']
  [MonoidalLeftAction C M'] [MonoidalRightAction D M'] [BimoduleCategory k C D M']
  {M : Type u₄} [Category.{v₄} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory k C D M]
  {N : Type u₅} [Category.{v₅} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C N] [MonoidalRightAction D N] [BimoduleCategory k C D N]
  {N' : Type u₆} [Category.{v₆} N'] [Preadditive N'] [Linear k N']
  [MonoidalLeftAction C N'] [MonoidalRightAction D N'] [BimoduleCategory k C D N']

/-- Sandwiching bimodule functors between two fixed ones, as a functor. -/
def conjugate (P : BimoduleFunctor k C D M' M) (Q : BimoduleFunctor k C D N N') :
    BimoduleFunctor k C D M N ⥤ BimoduleFunctor k C D M' N' where
  obj F := (P.comp F).comp Q
  map {F G} η :=
    { toNatTrans := Functor.whiskerRight (Functor.whiskerLeft P.toFunctor η.toNatTrans) Q.toFunctor
      left_comm := fun c m ↦ by
        change (μₗ Q.toFunctor c _ ≫ Q.toFunctor.map (μₗ F.toFunctor c _ ≫
              F.toFunctor.map (μₗ P.toFunctor c m))) ≫
            Q.toFunctor.map (η.toNatTrans.app (P.toFunctor.obj (c ⊙ₗ m))) =
          c ⊴ₗ Q.toFunctor.map (η.toNatTrans.app (P.toFunctor.obj m)) ≫
            μₗ Q.toFunctor c _ ≫ Q.toFunctor.map (μₗ G.toFunctor c _ ≫
              G.toFunctor.map (μₗ P.toFunctor c m))
        rw [μₗ_naturality_right_assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
          Category.assoc, η.toNatTrans.naturality, reassoc_of% η.left_comm]
      right_comm := fun m d ↦ by
        change (μᵣ Q.toFunctor _ d ≫ Q.toFunctor.map (μᵣ F.toFunctor _ d ≫
              F.toFunctor.map (μᵣ P.toFunctor m d))) ≫
            Q.toFunctor.map (η.toNatTrans.app (P.toFunctor.obj (m ⊙ᵣ d))) =
          Q.toFunctor.map (η.toNatTrans.app (P.toFunctor.obj m)) ⊵ᵣ d ≫
            μᵣ Q.toFunctor _ d ≫ Q.toFunctor.map (μᵣ G.toFunctor _ d ≫
              G.toFunctor.map (μᵣ P.toFunctor m d))
        rw [μᵣ_naturality_left_assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
          Category.assoc, η.toNatTrans.naturality, reassoc_of% η.right_comm] }
  map_id F := by
    apply BimoduleFunctor.hom_ext
    ext m
    exact Q.toFunctor.map_id _
  map_comp η θ := by
    apply BimoduleFunctor.hom_ext
    ext m
    exact Q.toFunctor.map_comp _ _

end Conjugation

namespace TensorCatBimodule


variable {k : Type u} [Field k] {S T : Canon.TensorCat.{u, u, u + 1} k}
  (M : Canon.TensorCatBimodule S T)

/-- A code of a bimodule category. -/
def code : PrCode k :=
  haveI := M.isLocallyPresentable
  (PrCode.exists_equivalence k M.carrier).choose

/-- The category of the code of a bimodule category is equivalent to it. -/
def codeEquivalence : (code M).Obj ≌ M.carrier :=
  haveI := M.isLocallyPresentable
  (PrCode.exists_equivalence k M.carrier).choose_spec.choose

/-- The equivalence with a code is linear and cocontinuous. -/
theorem isCocontinuousLinear_codeEquivalence :
    IsCocontinuousLinear k (codeEquivalence M).functor :=
  haveI := M.isLocallyPresentable
  (PrCode.exists_equivalence k M.carrier).choose_spec.choose_spec

/-- The equivalence with a code is additive. -/
instance : (codeEquivalence M).functor.Additive :=
  (isCocontinuousLinear_codeEquivalence M).additive

/-- The equivalence with a code is linear. -/
instance : (codeEquivalence M).functor.Linear k :=
  (isCocontinuousLinear_codeEquivalence M).linear

/-- The quasi-inverse of the equivalence with a code is additive. -/
instance : (codeEquivalence M).symm.functor.Additive :=
  inferInstanceAs (codeEquivalence M).inverse.Additive

/-- The quasi-inverse of the equivalence with a code is linear. -/
instance : (codeEquivalence M).symm.functor.Linear k :=
  inferInstanceAs ((codeEquivalence M).inverse.Linear k)

/-- The code of the source acts through decoding. -/
instance decodedLeftAction : MonoidalLeftAction (TensorCat.code S).Obj M.carrier :=
  restrictLeftAction (TensorCat.decode S) M.carrier

/-- The code of the target acts through decoding. -/
instance decodedRightAction : MonoidalRightAction (TensorCat.code T).Obj M.carrier :=
  restrictRightAction (TensorCat.decode T) M.carrier

/-- A bimodule category over the two codes. -/
instance decodedBimodule :
    BimoduleCategory k (TensorCat.code S).Obj (TensorCat.code T).Obj M.carrier :=
  BimoduleCategory.restrict (TensorCat.decode S) (TensorCat.decode T)
    ((TensorCat.isCocontinuousLinear_decode S).isRightExactLinear k)
    ((TensorCat.isCocontinuousLinear_decode T).isRightExactLinear k)

/-- The actions through decoding are cocontinuous. -/
instance decoded_isCocontinuousBimodule :
    IsCocontinuousBimodule (TensorCat.code S).Obj (TensorCat.code T).Obj M.carrier :=
  have := (TensorCat.isCocontinuousLinear_decode S).preservesColimits
  have := (TensorCat.isCocontinuousLinear_decode T).preservesColimits
  IsCocontinuousBimodule.restrict (TensorCat.decode S) (TensorCat.decode T)

/-- The code of the source acts on the code of a bimodule category. -/
instance codeLeftAction : MonoidalLeftAction (TensorCat.code S).Obj (code M).Obj :=
  leftActionOfEquivalence (codeEquivalence M).symm

/-- The code of the target acts on the code of a bimodule category. -/
instance codeRightAction : MonoidalRightAction (TensorCat.code T).Obj (code M).Obj :=
  rightActionOfEquivalence (codeEquivalence M).symm

/-- The code of a bimodule category is a bimodule category over the codes. -/
instance codeBimodule :
    BimoduleCategory k (TensorCat.code S).Obj (TensorCat.code T).Obj (code M).Obj :=
  BimoduleCategory.ofEquivalence (codeEquivalence M).symm

/-- The actions on the code are cocontinuous. -/
instance code_isCocontinuousBimodule :
    IsCocontinuousBimodule (TensorCat.code S).Obj (TensorCat.code T).Obj (code M).Obj :=
  IsCocontinuousBimodule.ofEquivalence (codeEquivalence M).symm

/-- Encoding, as a bimodule functor. -/
def encode :
    BimoduleFunctor k (TensorCat.code S).Obj (TensorCat.code T).Obj M.carrier (code M).Obj :=
  BimoduleFunctor.ofEquivalence (codeEquivalence M).symm

/-- Decoding, as a bimodule functor. -/
def decode :
    BimoduleFunctor k (TensorCat.code S).Obj (TensorCat.code T).Obj (code M).Obj M.carrier :=
  BimoduleFunctor.inverseOfEquivalence (codeEquivalence M).symm

/-- Encoding is linear and cocontinuous. -/
theorem isCocontinuousLinear_encode : IsCocontinuousLinear k (encode M).toFunctor :=
  ⟨inferInstanceAs (codeEquivalence M).inverse.Additive,
    inferInstanceAs ((codeEquivalence M).inverse.Linear k),
    (codeEquivalence M).symm.toAdjunction.leftAdjoint_preservesColimits⟩

/-- Decoding is linear and cocontinuous. -/
theorem isCocontinuousLinear_decode : IsCocontinuousLinear k (decode M).toFunctor :=
  isCocontinuousLinear_codeEquivalence M

/-- Encoding followed by decoding is the identity bimodule functor. -/
def encodeDecodeIso : (encode M).comp (decode M) ≅
    BimoduleFunctor.id k (TensorCat.code S).Obj (TensorCat.code T).Obj M.carrier :=
  let e := (codeEquivalence M).symm
  BimoduleFunctor.isoOfNatIso e.unitIso.symm
    (fun c m ↦ by
      change (e.unit.app (c ⊙ₗ e.inverse.obj (e.functor.obj m)) ≫
          e.inverse.map (e.functor.map (c ⊴ₗ e.unitInv.app m))) ≫ e.unitInv.app (c ⊙ₗ m) =
        c ⊴ₗ e.unitInv.app m ≫ 𝟙 _
      simp)
    (fun m d ↦ by
      change (e.unit.app (e.inverse.obj (e.functor.obj m) ⊙ᵣ d) ≫
          e.inverse.map (e.functor.map (e.unitInv.app m ⊵ᵣ d))) ≫ e.unitInv.app (m ⊙ᵣ d) =
        e.unitInv.app m ⊵ᵣ d ≫ 𝟙 _
      simp)

/-- Cocontinuous bimodule functors and their transformations on codes. -/
def codeMap (N : Canon.TensorCatBimodule S T) :
    BimHom k S.carrier T.carrier M.carrier N.carrier ⥤
      BimHom k (TensorCat.code S).Obj (TensorCat.code T).Obj (code M).Obj (code N).Obj :=
  ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ BimoduleFunctor.restrict (TensorCat.decode S) (TensorCat.decode T)
      ((TensorCat.isCocontinuousLinear_decode S).isRightExactLinear k)
      ((TensorCat.isCocontinuousLinear_decode T).isRightExactLinear k) ⋙
        conjugate (decode M) (encode N))
    fun F ↦ ((isCocontinuousLinear_decode M).comp F.property).comp (isCocontinuousLinear_encode N)

end TensorCatBimodule

end BraidedDualizability.TensModel

end
