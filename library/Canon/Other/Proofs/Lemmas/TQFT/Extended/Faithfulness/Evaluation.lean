import Canon.Other.Proofs.Lemmas.Category.Frobenius.Map
import Canon.Other.Proofs.Lemmas.Category.Frobenius.NormalForm.Evaluation
import Canon.Other.Proofs.Lemmas.Category.Frobenius.NormalForm.Map
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EndUnit.Evaluation
import Canon.Other.Proofs.Lemmas.TQFT.Extended.ClosedBordismSentences
import Canon.Other.Proofs.Lemmas.TQFT.Extended.ClosedComparison.Completeness
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.WordForm

/-!
# Evaluation on the 2-morphisms out of the identity of the unit

In a bordism model of the oriented presentation whose circle is connected, evaluation is bijective
on 2-morphisms from the identity of the unit, given coherence: they are values of words of
Frobenius operations, bordisms separate the invariants of words and all states are values.

## Main results

* `Bord2.Oriented.injective_evalCell_endoPow`.
* `Bord2.Oriented.surjective_evalCell_endoPow`.
* `Bord2.Oriented.bijective_evalCell_unit`.
-/

noncomputable section

namespace Canon.Bord2.Oriented

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free SymmetricMonoidalBicategory
open MonoidalCategory
open scoped CategoryTheory.Obj

attribute [local instance] presentedMonObj presentedComonObj
attribute [local instance] CategoryTheory.Functor.obj.instComonObj

variable (J : presentation.Model (BordismPoints ℤˣ))
  [ConnectedSpace (MooreBordism.closedManifold ((endEval J).obj presentedCircle)).carrier]

/-- Pastings of coherence cells and cusps between powers of the circle are shuffles. -/
abbrev CuspCoherence : Prop :=
  ∀ {a b : ℕ} (θ : endoPow presentedCircle a ⟶ endoPow presentedCircle b),
    IsPastingOf cusps θ →
      ∃ (e : a = b) (σ : endoPow presentedCircle a ≅ endoPow presentedCircle a),
      IsShuffle presentedCircle σ ∧
        θ = σ.hom ≫ eqToHom (congrArg (endoPow presentedCircle) e)

omit [ConnectedSpace (MooreBordism.closedManifold ((endEval J).obj presentedCircle)).carrier] in
/-- The image of the presented circle is commutative. -/
theorem isCommMonObj_endEval : IsCommMonObj ((endEval J).obj presentedCircle) := ⟨by
  have : IsCommMonObj presentedCircle := presentedData.isCommMonObj_circle isCoherent_presentedData
  change (β_ _ _).hom ≫ Functor.LaxMonoidal.μ (endEval J) _ _ ≫ _ =
    Functor.LaxMonoidal.μ (endEval J) _ _ ≫ _
  rw [← Functor.LaxBraided.braided_assoc, ← Functor.map_comp, IsCommMonObj.mul_comm]⟩

/-- Evaluation is injective on 2-morphisms from the identity to a power of the circle. -/
theorem injective_evalCell_endoPow (hcoh : CuspCoherence) (n : ℕ) :
    Function.Injective (evalCell J :
      (endoPow presentedCircle 0 ⟶ endoPow presentedCircle n) → _) := by
  intro η η' h
  have : IsFrobeniusObj presentedCircle :=
    presentedData.isFrobeniusObj_circle isCoherent_presentedData
  have : IsCommMonObj presentedCircle := presentedData.isCommMonObj_circle isCoherent_presentedData
  have := IsFrobeniusObj.map (endEval J) presentedCircle
  have := isCommMonObj_endEval J
  obtain ⟨w, hw⟩ := exists_word_eval hcoh η
  obtain ⟨w', hw'⟩ := exists_word_eval hcoh η'
  have e : (endEval J).map (w.eval presentedCircle) = (endEval J).map
      (w'.eval presentedCircle) := by
    rw [hw, hw']
    exact (evalCell_comp J η _).trans ((congrArg (· ≫ _) h).trans (evalCell_comp J η' _).symm)
  have e' : w.eval ((endEval J).obj presentedCircle) = w'.eval ((endEval J).obj presentedCircle) :=
    (cancel_epi _).1 ((FrobeniusWord.map_eval w).symm.trans
      ((congrArg (· ≫ _) e).trans (FrobeniusWord.map_eval w')))
  have e'' := FrobeniusWord.eval_eq_of_invariant_eq (A := presentedCircle)
    (MooreBordism.invariant_eq_of_eval_eq e')
  rw [hw, hw'] at e''
  exact (cancel_mono _).1 e''

/-- Evaluation reaches every 2-morphism from the identity to a power of the circle. -/
theorem surjective_evalCell_endoPow (n : ℕ) :
    Function.Surjective (evalCell J :
      (endoPow presentedCircle 0 ⟶ endoPow presentedCircle n) → _) := by
  intro θ
  have : IsFrobeniusObj presentedCircle :=
    presentedData.isFrobeniusObj_circle isCoherent_presentedData
  have : IsCommMonObj presentedCircle := presentedData.isCommMonObj_circle isCoherent_presentedData
  have := IsFrobeniusObj.map (endEval J) presentedCircle
  have := isCommMonObj_endEval J
  let q := (endEval J).mapIso (powReverse presentedCircle n) ≪≫
    tensorPowMapIso (endEval J) presentedCircle n
  obtain ⟨w, hw⟩ := MooreBordism.exists_word_eval_eq
    (A := (endEval J).obj presentedCircle) (θ ≫ q.hom)
  refine ⟨w.eval presentedCircle ≫ (powReverse presentedCircle n).inv, ?_⟩
  have h := (FrobeniusWord.map_eval (F := endEval J) (A := presentedCircle) w).trans
    ((congrArg (_ ≫ ·) hw).trans (Category.id_comp _))
  refine (cancel_mono q.hom).1 ((Eq.trans ?_ h))
  refine (congrArg (· ≫ q.hom) (evalCell_comp J _ _)).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      ((endEval J).mapIso (powReverse presentedCircle n)).inv_hom_id).trans (Category.id_comp _))))

/-- Evaluation is bijective on 2-morphisms out of the identity of the unit. -/
theorem bijective_evalCell_unit (hcoh : CuspCoherence) (x : (unit : presentation.Free) ⟶ unit) :
    Function.Bijective (evalCell J : (𝟙 (unit : presentation.Free) ⟶ x) → _) := by
  obtain ⟨n, ⟨i⟩⟩ := exists_iso_endoPow x
  refine ⟨fun θ θ' h => (cancel_mono i.hom).1 (injective_evalCell_endoPow J hcoh n ?_), fun θ => ?_⟩
  · exact (evalCell_comp J θ i.hom).trans
      ((congrArg (· ≫ _) h).trans (evalCell_comp J θ' i.hom).symm)
  · obtain ⟨ψ, hψ⟩ := surjective_evalCell_endoPow J n (θ ≫ evalCell J i.hom)
    refine ⟨ψ ≫ i.inv, (evalCell_comp J ψ i.inv).trans ?_⟩
    exact (congrArg (· ≫ _) hψ).trans ((Category.assoc _ _ _).trans ((congrArg (θ ≫ ·)
      ((evalCell_comp J i.hom i.inv).symm.trans (congrArg (evalCell J) i.hom_inv_id))).trans
        (Category.comp_id θ)))

end Canon.Bord2.Oriented
