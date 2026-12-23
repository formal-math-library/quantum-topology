import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Adjunction
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Generators.EvalComponents
import Canon.Other.Proofs.Lemmas.TQFT.Extended.PresentationReduction

/-!
# Squares at the boundaries of the generating 2-morphisms

Between evaluations in two models of the unoriented presentation, the squares built from squares at
the two elbows are computed at the sources and targets of the generating 2-morphisms. They commute
with all ten generating 2-morphisms as soon as they do with the death of a circle, the separating
saddle, the death of a zigzag and the two twists.
-/

universe w v u

namespace Canon.Bord2.Unoriented

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {I J : presentation.Model M} (φ : ∀ x : presentation.Obj, I.obj x ⟶ J.obj x)
  (σ : ∀ {x y : Word presentation.Obj} (e : presentation.Hom x y),
    (evalComponents φ).SquareAt (ofHom e))

/-- The square at the evaluation. -/
abbrev evOf : BicatSquare (I.hom Elbow.ev) (J.hom Elbow.ev) (tensorHom (φ ()) (φ ()))
    (𝟙 (SymmetricMonoidalBicategoryData.unit : M)) := σ Elbow.ev

/-- The square at the coevaluation. -/
abbrev coevOf : BicatSquare (I.hom Elbow.coev) (J.hom Elbow.coev)
    (𝟙 (SymmetricMonoidalBicategoryData.unit : M)) (tensorHom (φ ()) (φ ())) := σ Elbow.coev

/-- The square at a circle. -/
lemma sentenceSquare_circle :
    (evalComponents φ).sentenceSquare σ (coevSentence.comp evSentence) =
      BicatSquare.paste (coevOf φ σ) (evOf φ σ) := by
  erw [Components.sentenceSquare_comp]
  rfl

/-- The square at a pair of elbows. -/
lemma sentenceSquare_elbows :
    (evalComponents φ).sentenceSquare σ (evSentence.comp coevSentence) =
      BicatSquare.paste (evOf φ σ) (coevOf φ σ) := by
  erw [Components.sentenceSquare_comp]
  rfl

/-- The square at the zigzag. -/
lemma sentenceSquare_zigzag :
    (evalComponents φ).sentenceSquare σ zigzagSentence =
      BicatSquare.paste (rightUnitorNat (φ ()))
        (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (φ ())) (coevOf φ σ))
          (BicatSquare.paste (associatorNat (φ ()) (φ ()) (φ ())).mate
            (BicatSquare.paste (BicatSquare.tensor (evOf φ σ) (BicatSquare.id (φ ())))
              (leftUnitorNat (φ ()))))) := by
  erw [Components.sentenceSquare_comp, Components.sentenceSquare_comp,
    Components.sentenceSquare_comp, Components.sentenceSquare_comp,
    Components.sentenceSquare_rightUnitor, Components.sentenceSquare_tensor,
    Components.sentenceSquare_id, Components.sentenceSquare_assocInv,
    Components.sentenceSquare_tensor, Components.sentenceSquare_id,
    Components.sentenceSquare_leftUnitor]
  rfl

/-- The square at the twisted evaluation. -/
lemma sentenceSquare_evBraid :
    (evalComponents φ).sentenceSquare σ ((Sentence.braiding ptWord ptWord).comp evSentence) =
      BicatSquare.paste (braidingNat (φ ()) (φ ())) (evOf φ σ) := by
  erw [Components.sentenceSquare_comp, Components.sentenceSquare_braiding]
  rfl

/-- The square at the twisted coevaluation. -/
lemma sentenceSquare_coevBraid :
    (evalComponents φ).sentenceSquare σ (coevSentence.comp (Sentence.braiding ptWord ptWord)) =
      BicatSquare.paste (coevOf φ σ) (braidingNat (φ ()) (φ ())) := by
  erw [Components.sentenceSquare_comp, Components.sentenceSquare_braiding]
  rfl

omit [SymmetricMonoidalBicategory M] in
/-- Squares commuting with an invertible 2-cell commute with its inverse. -/
lemma inv_commutes {a a' b b' : M} {u u' : a ⟶ b} {v v' : a' ⟶ b'}
    {p : a ⟶ a'} {q : b ⟶ b'} {A : BicatSquare u v p q} {B : BicatSquare u' v' p q}
    {x : u ⟶ u'} {x' : u' ⟶ u} {y : v ⟶ v'} {y' : v' ⟶ v} (hx : x ≫ x' = 𝟙 u) (hy : y' ≫ y = 𝟙 v')
    (h : p ◁ y ≫ B.hom = A.hom ≫ x ▷ q) :
    p ◁ y' ≫ A.hom = B.hom ≫ x' ▷ q := by
  calc p ◁ y' ≫ A.hom = p ◁ y' ≫ (A.hom ≫ x ▷ q) ≫ x' ▷ q := by
        rw [Category.assoc, ← comp_whiskerRight, hx, id_whiskerRight, Category.comp_id]
    _ = B.hom ≫ x' ▷ q := by
        rw [← h, Category.assoc, ← Bicategory.whiskerLeft_comp_assoc, hy, Bicategory.whiskerLeft_id,
          Category.id_comp]

/-- Squares at the elbows commuting with five of the generating 2-morphisms commute with all. -/
theorem isNaturalAtGenerators_of_elbows
    (hcap : 𝟙 (SymmetricMonoidalBicategoryData.unit : M) ◁ J.hom₂ Cell.cap ≫
        (BicatSquare.id (𝟙 (SymmetricMonoidalBicategoryData.unit : M))).hom =
      (BicatSquare.paste (coevOf φ σ) (evOf φ σ)).hom ≫
        I.hom₂ Cell.cap ▷ 𝟙 (SymmetricMonoidalBicategoryData.unit : M))
    (hsaddle : tensorHom (φ ()) (φ ()) ◁ J.hom₂ Cell.saddle ≫
        (BicatSquare.id (tensorHom (φ ()) (φ ()))).hom =
      (BicatSquare.paste (evOf φ σ) (coevOf φ σ)).hom ≫
        I.hom₂ Cell.saddle ▷ tensorHom (φ ()) (φ ()))
    (hcusp : φ () ◁ J.hom₂ Cell.cuspDeath ≫ (BicatSquare.id (φ ())).hom =
      (BicatSquare.paste (rightUnitorNat (φ ()))
        (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (φ ())) (coevOf φ σ))
          (BicatSquare.paste (associatorNat (φ ()) (φ ()) (φ ())).mate
            (BicatSquare.paste (BicatSquare.tensor (evOf φ σ) (BicatSquare.id (φ ())))
              (leftUnitorNat (φ ())))))).hom ≫ I.hom₂ Cell.cuspDeath ▷ φ ())
    (hev : tensorHom (φ ()) (φ ()) ◁ J.hom₂ Cell.evTwist ≫
        (BicatSquare.paste (braidingNat (φ ()) (φ ())) (evOf φ σ)).hom =
      (evOf φ σ).hom ≫ I.hom₂ Cell.evTwist ▷ 𝟙 (SymmetricMonoidalBicategoryData.unit : M))
    (hcoev : 𝟙 (SymmetricMonoidalBicategoryData.unit : M) ◁ J.hom₂ Cell.coevTwist ≫
        (BicatSquare.paste (coevOf φ σ) (braidingNat (φ ()) (φ ()))).hom =
      (coevOf φ σ).hom ≫ I.hom₂ Cell.coevTwist ▷ tensorHom (φ ()) (φ ())) :
    (evalComponents φ).IsNaturalAtGenerators σ := by
  intro a b g g' η
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  cases η
  · erw [sentenceSquare_circle, Components.sentenceSquare_id]
    exact BicatSquare.unit_of_mateEquiv (adjL := coevAdjunction I) (adjR := coevAdjunction J)
      (BicatSquare.inv_eq_mateEquiv_of_counit _ _ _ _ hsaddle)
  · erw [sentenceSquare_circle, Components.sentenceSquare_id]
    exact hcap
  · erw [sentenceSquare_elbows, Components.sentenceSquare_id]
    exact hsaddle
  · erw [sentenceSquare_elbows, Components.sentenceSquare_id]
    exact BicatSquare.unit_of_mateEquiv (adjL := evAdjunction I) (adjR := evAdjunction J)
      (BicatSquare.inv_eq_mateEquiv_of_counit _ _ _ _ hcap)
  · erw [sentenceSquare_zigzag, Components.sentenceSquare_id]
    exact hcusp
  · erw [sentenceSquare_zigzag, Components.sentenceSquare_id]
    exact inv_commutes (eval_relation I .cuspInversion) (eval_relation J .cuspInversion') hcusp
  · erw [sentenceSquare_evBraid]
    exact inv_commutes (eval_relation I .evTwistUntwist) (eval_relation J .evUntwistTwist) hev
  · erw [sentenceSquare_evBraid]
    exact hev
  · erw [sentenceSquare_coevBraid]
    exact inv_commutes (eval_relation I .coevTwistUntwist) (eval_relation J .coevUntwistTwist) hcoev
  · erw [sentenceSquare_coevBraid]
    exact hcoev

variable {φ σ} (h : (evalComponents φ).IsNaturalAtGenerators σ)
include h

/-- The squares commute with the death of a circle. -/
lemma cap_commutes :
    𝟙 (SymmetricMonoidalBicategoryData.unit : M) ◁ J.hom₂ Cell.cap ≫
        (BicatSquare.id (𝟙 (SymmetricMonoidalBicategoryData.unit : M))).hom =
      (BicatSquare.paste (coevOf φ σ) (evOf φ σ)).hom ≫
        I.hom₂ Cell.cap ▷ 𝟙 (SymmetricMonoidalBicategoryData.unit : M) := by
  have e := @h ⟨.unit⟩ ⟨.unit⟩ _ _ Cell.cap
  erw [sentenceSquare_circle, Components.sentenceSquare_id] at e
  exact e

/-- The squares commute with the death of a zigzag. -/
lemma cuspDeath_commutes :
    φ () ◁ J.hom₂ Cell.cuspDeath ≫ (BicatSquare.id (φ ())).hom =
      (BicatSquare.paste (rightUnitorNat (φ ()))
        (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (φ ())) (coevOf φ σ))
          (BicatSquare.paste (associatorNat (φ ()) (φ ()) (φ ())).mate
            (BicatSquare.paste (BicatSquare.tensor (evOf φ σ) (BicatSquare.id (φ ())))
              (leftUnitorNat (φ ())))))).hom ≫ I.hom₂ Cell.cuspDeath ▷ φ () := by
  have e := @h ⟨ptWord⟩ ⟨ptWord⟩ _ _ Cell.cuspDeath
  erw [sentenceSquare_zigzag, Components.sentenceSquare_id] at e
  exact e

/-- The squares commute with the twist of the evaluation. -/
lemma evTwist_commutes :
    tensorHom (φ ()) (φ ()) ◁ J.hom₂ Cell.evTwist ≫
        (BicatSquare.paste (braidingNat (φ ()) (φ ())) (evOf φ σ)).hom =
      (evOf φ σ).hom ≫ I.hom₂ Cell.evTwist ▷ 𝟙 (SymmetricMonoidalBicategoryData.unit : M) := by
  have e := @h ⟨.tensor ptWord ptWord⟩ ⟨.unit⟩ _ _ Cell.evTwist
  erw [sentenceSquare_evBraid] at e
  exact e

/-- The squares commute with the twist of the coevaluation. -/
lemma coevTwist_commutes :
    𝟙 (SymmetricMonoidalBicategoryData.unit : M) ◁ J.hom₂ Cell.coevTwist ≫
        (BicatSquare.paste (coevOf φ σ) (braidingNat (φ ()) (φ ()))).hom =
      (coevOf φ σ).hom ≫ I.hom₂ Cell.coevTwist ▷ tensorHom (φ ()) (φ ()) := by
  have e := @h ⟨.unit⟩ ⟨.tensor ptWord ptWord⟩ _ _ Cell.coevTwist
  erw [sentenceSquare_coevBraid] at e
  exact e

end Canon.Bord2.Unoriented
