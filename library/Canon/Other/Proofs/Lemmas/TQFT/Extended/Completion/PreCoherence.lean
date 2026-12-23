import Canon.Other.Proofs.Lemmas.TQFT.Extended.Completion.PreCusps
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.Coherence

/-!
# Coherence of cusps in the presentation of precoherent data

The coevaluation swallowtail is a relation of precoherent data, so the moves with elbows are robust
there and pastings of cusps between powers of the circle are shuffles.

## Main results

* `Bord2.Oriented.Pre.cuspCoherence`.
-/

universe w v u

namespace Canon.Bord2.Oriented

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  SymmetricMonoidalPresentation SymmetricMonoidalBicategory

namespace Pre

/-- The values of the generators in a model of the relations of precoherent data. -/
abbrev modelData {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
    (I : prePresentation.Model M) : CellData M where
  plus := I.obj Point.plus
  minus := I.obj Point.minus
  ev := I.hom Elbow.ev
  coev := I.hom Elbow.coev
  saddle := ⟨I.hom₂ Cell.saddle, I.hom₂ Cell.saddle'⟩
  cup := I.hom₂ Cell.circleBirth
  cap := I.hom₂ Cell.circleDeath
  cuspPlus := ⟨I.hom₂ Cell.cuspPlusDeath, I.hom₂ Cell.cuspPlusBirth⟩
  cuspMinus := ⟨I.hom₂ Cell.cuspMinusDeath, I.hom₂ Cell.cuspMinusBirth⟩

/-- A relation of precoherent data holds in every model of them. -/
theorem eval_preRelation {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
    (I : prePresentation.Model M) {x y : Gen} {f g : x ⟶ y} {η θ : f ⟶ g}
    (h : PreRelation η θ) :
    Free.evalCell (freeModel I.toInterpretation) η =
      Free.evalCell (freeModel I.toInterpretation) θ := by
  obtain ⟨η, rfl⟩ := Quotient.exists_rep η
  obtain ⟨θ, rfl⟩ := Quotient.exists_rep θ
  exact I.rel h

section

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  (I : prePresentation.Model M)

/-- The cusp of the positive point in a model. -/
def plusCusp : zigzagFst (modelData I).ev ((modelData I).coev ≫
    braiding (modelData I).plus (modelData I).minus) ≅ 𝟙 (modelData I).plus where
  hom := (modelData I).cuspPlus.hom
  inv := (modelData I).cuspPlus.inv
  hom_inv_id := eval_preRelation I .cuspInversionPlus
  inv_hom_id := eval_preRelation I .cuspInversionPlus'

/-- The cusp of the negative point in a model. -/
def minusCusp : zigzagSnd (modelData I).ev ((modelData I).coev ≫
    braiding (modelData I).plus (modelData I).minus) ≅ 𝟙 (modelData I).minus where
  hom := (modelData I).cuspMinus.hom
  inv := (modelData I).cuspMinus.inv
  hom_inv_id := eval_preRelation I .cuspInversionMinus
  inv_hom_id := eval_preRelation I .cuspInversionMinus'

set_option maxHeartbeats 4000000 in
-- The value of the relation is a long pasting that has to be unfolded.
/-- The two cusps of a model match along the coevaluation. -/
theorem zigzagCoevIso_comp_cusp :
    (zigzagCoevIso (modelData I).ev ((modelData I).coev ≫
        braiding (modelData I).plus (modelData I).minus)).hom ≫
      ((modelData I).coev ≫ braiding (modelData I).plus (modelData I).minus) ◁
        tensorHom₂ (minusCusp I).hom (𝟙 (𝟙 (modelData I).plus)) =
      ((modelData I).coev ≫ braiding (modelData I).plus (modelData I).minus) ◁
        tensorHom₂ (𝟙 (𝟙 (modelData I).minus)) (plusCusp I).hom := by
  exact zigzagCoevIso_hom_of_swallowtail (plusCusp I) (minusCusp I)
    (eval_preRelation I .swallowtail)

end

open Free in
/-- The pastings of cusps between powers of the circle of the presentation of precoherent data are
shuffles. -/
theorem cuspCoherence : CuspCoherence := by
  intro a b θ h
  obtain ⟨π, rfl⟩ := h.exists_paragraph
  have hpow : ∀ m : ℕ, endoPow circle m = powSentence (.comp coevSentence evSentence) m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => exact congrArg (Sentence.comp · (.comp coevSentence evSentence)) ih
  have hnf : ∀ m : ℕ, normalise (P := prePresentation) (endoPow circle m) = endoPow circle m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => exact congrArg (Sentence.comp · (.comp coevSentence evSentence)) ih
  let J : (restrictComputad cusps).Interpretation PreFree :=
    restrictInterpretation (universalModel (P := prePresentation))
  have cast_paragraph : ∀ {f f' g g' : Sentence Elbow .unit .unit} (_ : f = f') (_ : g = g')
      (Q : (restrictComputad cusps).Paragraph f g), ∃ Q' : (restrictComputad cusps).Paragraph f' g',
        HEq (J.eval₂ Q') (J.eval₂ Q) := by
    intro f f' g g' e e' Q
    subst e e'
    exact ⟨Q, .rfl⟩
  obtain ⟨π', hπ⟩ := cast_paragraph (hpow a) (hpow b) π
  obtain ⟨rfl, σ, hσ, hσπ⟩ := exists_isShuffle_eval₂ (J := J)
    (φ' := plusCusp (universalModel (P := prePresentation)))
    (φ := minusCusp (universalModel (P := prePresentation)))
    (zigzagCoevIso_comp_cusp (universalModel (P := prePresentation))) rfl rfl rfl rfl π'
  refine ⟨rfl, σ, hσ, ?_⟩
  rw [eqToHom_refl, Category.comp_id]
  exact eq_of_heq (((eval₂_universalModel_heq (v := .unit) (w := .unit) (includeParagraph π)
    (hnf a) (hnf a)).symm.trans (heq_of_eq (eval₂_includeParagraph
      (universalModel (P := prePresentation)) π))).trans (hπ.symm.trans hσπ))

end Canon.Bord2.Oriented.Pre
