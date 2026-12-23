import Canon.Other.Proofs.Lemmas.Category.Frobenius.CrosscapImage
import Canon.Other.Proofs.Lemmas.Category.Frobenius.Map
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EndUnit.Evaluation
import Canon.Other.Proofs.Lemmas.TQFT.Extended.ClosedBordismSentences
import Canon.Other.Proofs.Lemmas.TQFT.Extended.ClosedComparison.UnorientedCompleteness
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.Unoriented.CrosscapRelations
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.Unoriented.WordForm

/-!
# Evaluation on the 2-morphisms out of the identity of the unit, unoriented

Evaluation of the unoriented presentation in a model is injective on 2-morphisms
out of the identity of the unit if closed surfaces are separated there, as these are composites of
operations, involution and crosscap and have normal forms, and surjective if all states of powers
of the circle are such composites. In a bordism model with a connected circle both hold.

## Main results

* `Bord2.Unoriented.injective_evalCell_endoPow`.
* `Bord2.Unoriented.surjective_evalCell_endoPow`.
* `Bord2.Unoriented.bijective_evalCell_unit`: bijectivity in bordism models.
-/

noncomputable section

namespace Canon.Bord2.Unoriented

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free SymmetricMonoidalBicategory
open MonoidalCategory
open FrobeniusWord (IsCrosscap IsCrosscapHom IsSeparating)
open scoped CategoryTheory.Obj

attribute [local instance] circleMonObj circleComonObj
attribute [local instance] CategoryTheory.Functor.obj.instComonObj

universe w v t

variable {M : Type t} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  (J : presentation.Model M)

/-- The image of the crosscap in a model. -/
abbrev crosscapValue : 𝟙_ _ ⟶ (endEval J).obj circle :=
  Functor.LaxMonoidal.ε (endEval J) ≫ (endEval J).map crosscap

/-- The image of the circle is commutative. -/
theorem isCommMonObj_endEval : IsCommMonObj ((endEval J).obj circle) := ⟨by
  have : IsCommMonObj circle := isCommMonObj_circle
  change (β_ _ _).hom ≫ Functor.LaxMonoidal.μ (endEval J) _ _ ≫ _ =
    Functor.LaxMonoidal.μ (endEval J) _ _ ≫ _
  rw [← Functor.LaxBraided.braided_assoc, ← Functor.map_comp, IsCommMonObj.mul_comm]⟩

/-- Evaluation is injective on 2-morphisms from the identity to a power of the circle. -/
theorem injective_evalCell_endoPow
    (hsep : IsSeparating (crosscapValue J)) (n : ℕ) :
    Function.Injective (evalCell J : (endoPow circle 0 ⟶ endoPow circle n) → _) := by
  intro η η' h
  have : IsFrobeniusObj circle := isFrobeniusObj_circle
  have : IsCommMonObj circle := isCommMonObj_circle
  have := isMonHom_circleTwist
  have := isComonHom_circleTwist
  have e : (endEval J).map (η ≫ (powReverse circle n).hom) =
      (endEval J).map (η' ≫ (powReverse circle n).hom) :=
    (evalCell_comp J η _).trans ((congrArg (· ≫ _) h).trans (evalCell_comp J η' _).symm)
  exact (cancel_mono _).1 (IsCrosscapHom.map_injective (FrobeniusWord.crosscapComparison_obj _ _ _)
    isCrosscap_circleTwist hsep (exists_crosscap_eval η) (exists_crosscap_eval η')
    e)

/-- If every state of powers of the image of the circle is a composite of operations, involution and
crosscap, evaluation reaches every 2-morphism from the identity to a power of the circle. -/
theorem surjective_evalCell_endoPow
    (hB : ∀ {n : ℕ} (y : tensorPow ((endEval J).obj circle) 0 ⟶
      tensorPow ((endEval J).obj circle) n),
        IsCrosscapHom ((endEval J).map circleTwist) (crosscapValue J) y) (n : ℕ) :
    Function.Surjective (evalCell J : (endoPow circle 0 ⟶ endoPow circle n) → _) := by
  intro θ
  let q := (endEval J).mapIso (powReverse circle n) ≪≫ tensorPowMapIso (endEval J) circle n
  obtain ⟨x, -, hx⟩ := (hB (θ ≫ q.hom)).exists_map
  refine ⟨x ≫ (powReverse circle n).inv, ?_⟩
  have h := hx.trans (Category.id_comp _)
  refine (cancel_mono q.hom).1 (Eq.trans ?_ h)
  refine (congrArg (· ≫ q.hom) (evalCell_comp J _ _)).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      ((endEval J).mapIso (powReverse circle n)).inv_hom_id).trans (Category.id_comp _))))

section Bordism

attribute [local instance] TQFT.unorientedCircleMonObj TQFT.unorientedCircleComonObj
  TQFT.isFrobeniusObj_unorientedCircle TQFT.isCommMonObj_unorientedCircle

variable {S : Type} [InvolutiveNeg S] [Unique S] (J : presentation.Model (BordismPoints S))
  [ConnectedSpace
    ((MooreBordism.unorientedEndComparison S).obj ((endEval J).obj circle)).manifold.carrier]

/-- In a bordism model with a connected circle evaluation is bijective on 2-morphisms out of the
identity of the unit. -/
theorem bijective_evalCell_unit (x : (unit : presentation.Free) ⟶ unit) :
    Function.Bijective (evalCell J : (𝟙 (unit : presentation.Free) ⟶ x) → _) := by
  have : IsFrobeniusObj circle := isFrobeniusObj_circle
  have : IsCommMonObj circle := isCommMonObj_circle
  have := isMonHom_circleTwist
  have := isComonHom_circleTwist
  have hcmp := FrobeniusWord.crosscapComparison_obj (endEval J) circleTwist crosscap
  have hA := hcmp.isCrosscap isCrosscap_circleTwist
  have := hcmp.isMonHom
  have := hcmp.isComonHom
  have := IsFrobeniusObj.map (endEval J) circle
  have : IsCommMonObj ((endEval J).obj circle) := isCommMonObj_endEval J
  obtain ⟨j, hj⟩ := MooreBordism.exists_crosscapComparison hA
  have hsep : IsSeparating (crosscapValue J) :=
    hj.isSeparating (TQFT.isSeparating_mobiusHom rfl rfl rfl rfl)
  obtain ⟨n, ⟨i⟩⟩ := exists_iso_endoPow x
  refine ⟨fun θ θ' h => (cancel_mono i.hom).1
    (injective_evalCell_endoPow J hsep n ?_), fun θ => ?_⟩
  · exact (evalCell_comp J θ i.hom).trans
      ((congrArg (· ≫ _) h).trans (evalCell_comp J θ' i.hom).symm)
  · obtain ⟨ψ, hψ⟩ := surjective_evalCell_endoPow J (MooreBordism.isCrosscapHom_state hA) n
      (θ ≫ evalCell J i.hom)
    refine ⟨ψ ≫ i.inv, (evalCell_comp J ψ i.inv).trans ?_⟩
    exact (congrArg (· ≫ _) hψ).trans ((Category.assoc _ _ _).trans ((congrArg (θ ≫ ·)
      ((evalCell_comp J i.hom i.inv).symm.trans (congrArg (evalCell J) i.hom_inv_id))).trans
        (Category.comp_id θ)))

end Bordism

end Canon.Bord2.Unoriented
