/-
Data whose values come from values on sentences out of the unit identify what those identify.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.Correction

/-!
# Faithfulness from second values

Let `S` and `D` be anomaly-free modular objects, `D` in `LinCat^ss_k` with simple unit, and let
values on sentences out of the unit agree with `D` at the associator, the braiding and the twist.
After a correction they are the values of `D`, so two paragraphs with one value in `S` have one
value in `D`.  State sums are such values for every model of the centre, as they depend only on
the bordism.

## Main results

* `ShortProofs.TuraevViroExtended.SentenceValues.dataValue_eq`: faithfulness.
-/

universe w₁ v₁ u₁ w v u u'

open CategoryTheory Bicategory BordismPresentation
  CategoryTheory.FinSemisimpleLinCat CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat

namespace ShortProofs.TuraevViroExtended.SentenceValues

/-- In a modular object the contexts out of the unit separate the 2-cells between sentences. -/
theorem eq_of_forall_context {N : SymMonBicat.{w, v, u}} {D : ModularObjectData N}
    (hD : D.IsAnomalyFree) {a b : FreeMonoidalCategory PUnit.{u' + 1}}
    {f g : BinarySentence RibbonGen₁.{u'} a b}
    {x y : N.evalSentence (fun _ => D.obj) (dataHom D) f ⟶
      N.evalSentence (fun _ => D.obj) (dataHom D) g}
    (h : ∀ (z : FreeMonoidalCategory PUnit.{u' + 1}) (K : Context RibbonGen₁.{u'} .unit z a b),
      K.map N (fun _ => D.obj) (dataHom D) x = K.map N (fun _ => D.obj) (dataHom D) y) :
    x = y := by
  let ψ : ModularModel.modularRelations.{u'}.Model N :=
    { obj := (modelOfData D hD).obj, hom := (modelOfData D hD).hom
      hom₂ := (modelOfData D hD).hom₂
      rel_eq := fun p q h => (modelOfData D hD).rel_eq p q (anomalyFree_rel_of_modular h) }
  let τ : SentenceValues (tN := dataHom₂.{_, _, _, u'} D) (tM := dataHom₂.{_, _, _, u'} D) :=
    { value := fun _ _ η => η
      value_comp := fun _ _ _ _ _ => rfl
      value_coherence := fun _ _ => rfl
      value_whiskerRight := fun _ _ _ _ => rfl }
  exact ((represented_modular (ψN := ψ) (ψM := ψ) τ a) b f g x).unique (fun _ _ => rfl) h

variable {B : SymMonBicat.{w₁, v₁, u₁}} {S : ModularObjectData B}
  {k : Type w} [Field k] [IsAlgClosed k] {V : DeligneSymMonBicat.{w, v, u} k}
  {D : ModularObjectData V.toSymMonBicat}

/-- **Faithfulness from second values.** -/
theorem dataValue_eq (hS : S.IsAnomalyFree) (hD : D.IsAnomalyFree) (hsimple : HasSimpleUnit V D)
    (τ : SentenceValues (tN := dataHom₂.{w₁, v₁, u₁, u'} S) (tM := dataHom₂.{_, _, _, u'} D))
    (halpha : τ.Agree (dataHom₂ S RibbonGen₂.alpha) D.assoc.hom)
    (hbeta : τ.Agree (dataHom₂ S RibbonGen₂.beta) D.braid.hom)
    (htheta : τ.Agree (dataHom₂ S RibbonGen₂.theta) D.twist.hom)
    {a b : FreeMonoidalCategory PUnit.{u' + 1}} {f g : BinarySentence RibbonGen₁.{u'} a b}
    (p q : Paragraph RibbonGen₂.{u'} f g) (h : dataValue S p = dataValue S q) :
    dataValue D p = dataValue D q := by
  obtain ⟨c, hc⟩ := exists_correction hS hD hsimple τ halpha hbeta htheta
  refine eq_of_forall_context hD fun z K => ?_
  have hK : dataValue S (K.paragraph p) = dataValue S (K.paragraph q) :=
    (K.evalParagraph_paragraph B _ _ _ p).trans ((congrArg _ h).trans
      (K.evalParagraph_paragraph B _ _ _ q).symm)
  refine (K.evalParagraph_paragraph V.toSymMonBicat _ _ (dataHom₂ D) p).symm.trans (.trans ?_
    (K.evalParagraph_paragraph V.toSymMonBicat _ _ (dataHom₂ D) q))
  exact (cancel_mono (sentenceIso c (K.plug g)).hom).1 ((hc _ _ _).trans
    ((congrArg (fun η => _ ≫ τ.value _ _ η) hK).trans (hc _ _ _).symm))

end ShortProofs.TuraevViroExtended.SentenceValues
