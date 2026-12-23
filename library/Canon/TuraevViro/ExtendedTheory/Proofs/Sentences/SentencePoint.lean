/-
The transported values of sentences at an object, read at an object of the model.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Classification.Transport
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.TransportPoint

/-!
# Values of sentences read in a model

A comparison of a homomorphism `Z` on a model with a model in linear categories, an object `g`
over the unit word and an object `u` of the model isomorphic to its transport identify the value
at `g` of every 1-cell which is the value of a sentence with the value of the sentence at `u`.
Paragraphs act as in the model, and whiskering by the value of a sentence is its functor.

## Main definitions

* `ShortProofs.TuraevViroExtended.SentenceTransport.castApp`, `valueIso`: the identification.

## Main results

* `SentenceTransport.map_valueIso_cell`: paragraphs.
* `SentenceTransport.map_valueIso_whisker`: whiskering.
-/

universe w₁ v₁ u₁ w v u u'

open CategoryTheory Bicategory BordismPresentation CategoryTheory.FinSemisimpleLinCat

noncomputable section

namespace ShortProofs.TuraevViroExtended.SentenceTransport

variable {B : SymMonBicat.{w₁, v₁, u₁}} {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}
  {Z : SymmetricMonoidalHomomorphism B V.toSymMonBicat} {P : SymmetricMonoidalPresentation.{u'}}
  {φ₀ : P.Model B} {φ : P.Model V.toSymMonBicat} (T : SentenceTransport Z φ₀ φ)
  {a b : FreeMonoidalCategory P.gen₀} {X Y : B.carrier}

/-- The equivalence at a word, out of an object equal to the value of the word. -/
abbrev castApp (hX : φ₀.word a = X) : V.imageObj Z X ⟶ modelWord φ a :=
  eqToHom (congrArg (V.imageObj Z) hX.symm) ≫ T.functorAt a

/-- It is an equivalence of categories. -/
theorem isEquivalence_castApp (hX : φ₀.word a = X) : (T.castApp hX).functor.IsEquivalence := by
  subst hX
  have := Classification.isEquivalence_functor (T.isEquivalence_app a)
  change (𝟭 _ ⋙ (T.functorAt a).functor).IsEquivalence
  infer_instance

variable (g : V.imageObj Z (φ₀.word .unit)) {u : modelWord φ .unit}
  (θ : (T.functorAt .unit).functor.obj g ≅ u)

/-- The value at `g` of a 1-cell which is the value of a sentence is that of the sentence
at `u`. -/
def valueIso (hX : φ₀.word a = X) {f : φ₀.word .unit ⟶ X} {s : BinarySentence P.gen₁ .unit a}
    (hf : f ≍ φ₀.sentence s) :
    (T.castApp hX).functor.obj (pointObject Z g f) ≅ (modelSentence φ s).functor.obj u := by
  subst hX
  obtain rfl := eq_of_heq hf
  exact T.pointIso g s ≪≫ (modelSentence φ s).functor.mapIso θ

/-- **Paragraphs** act as in the model. -/
theorem map_valueIso_cell (hX : φ₀.word a = X) {f f' : φ₀.word .unit ⟶ X}
    {s s' : BinarySentence P.gen₁ .unit a} (hf : f ≍ φ₀.sentence s) (hf' : f' ≍ φ₀.sentence s')
    (p : Paragraph P.gen₂ s s') {η : f ⟶ f'} (hη : η ≍ φ₀.paragraph p) :
    (T.castApp hX).functor.map (pointCell Z g η) ≫ (T.valueIso g θ hX hf').hom =
      (T.valueIso g θ hX hf).hom ≫ modelCell p u := by
  subst hX
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hf'
  obtain rfl := eq_of_heq hη
  change (T.functorAt a).functor.map _ ≫ (T.pointIso g s').hom ≫
      (modelSentence φ s').functor.map θ.hom =
    ((T.pointIso g s).hom ≫ (modelSentence φ s).functor.map θ.hom) ≫ modelCell p u
  rw [← Category.assoc, T.map_pointCell g p, Category.assoc, Category.assoc]
  refine congrArg ((T.pointIso g s).hom ≫ ·) ?_
  exact (NatTrans.naturality (show modelSentence φ s ⟶ modelSentence φ s' from φ.paragraph p)
    θ.hom).symm

omit T in
/-- The composite around a square `F m ≫ π' = π ≫ H n` widened by identifications on both
sides. -/
theorem map_chase {A B' D : Type*} [Category A] [Category B'] [Category D] (F : A ⥤ B')
    (H : D ⥤ B') {p q p' q' : A} (c : p ≅ q) (c' : p' ≅ q') (m : q ⟶ q') {x x' y y' z z' : D}
    (π : F.obj q ⟶ H.obj x) (π' : F.obj q' ⟶ H.obj x') (ρ : x ≅ y) (ρ' : x' ⟶ y') (σ : y ≅ z)
    (σ' : y' ⟶ z') (n : x ⟶ x') (hn : F.map m ≫ π' = π ≫ H.map n) :
    F.map (c.hom ≫ m ≫ c'.inv) ≫ (F.map c'.hom ≫ π' ≫ H.map ρ') ≫ H.map σ' =
      ((F.map c.hom ≫ π ≫ H.map ρ.hom) ≫ H.map σ.hom) ≫
        H.map ((σ.inv ≫ ρ.inv) ≫ n ≫ ρ' ≫ σ') := by
  simp [reassoc_of% hn]

/-- **Whiskering** by the value of a sentence is the functor of the sentence. -/
theorem map_valueIso_whisker (hX : φ₀.word a = X) (hY : φ₀.word b = Y) {h₀ : X ⟶ Y}
    {h : BinarySentence P.gen₁ a b} (hh : h₀ ≍ φ₀.sentence h) {f f' : φ₀.word .unit ⟶ X}
    {F F' : φ₀.word .unit ⟶ Y} {s s' : BinarySentence P.gen₁ .unit a}
    (hf : f ≍ φ₀.sentence s) (hf' : f' ≍ φ₀.sentence s')
    (hF : F ≍ φ₀.sentence (h.comp s)) (hF' : F' ≍ φ₀.sentence (h.comp s'))
    (q : F = f ≫ h₀) (q' : F' = f' ≫ h₀) (t : pointObject Z g f ⟶ pointObject Z g f') :
    (T.castApp hY).functor.map (pointCell Z g (eqToHom q) ≫ (pointComp Z g f h₀).hom ≫
        (imageMap Z h₀).functor.map t ≫ (pointComp Z g f' h₀).inv ≫
          pointCell Z g (eqToHom q'.symm)) ≫ (T.valueIso g θ hY hF').hom =
      (T.valueIso g θ hY hF).hom ≫ (modelSentence φ h).functor.map
        ((T.valueIso g θ hX hf).inv ≫ (T.castApp hX).functor.map t ≫
          (T.valueIso g θ hX hf').hom) := by
  subst hX hY
  obtain rfl := eq_of_heq hh
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hf'
  obtain rfl := eq_of_heq hF
  obtain rfl := eq_of_heq hF'
  have hid : ∀ {c : B.carrier} {x : φ₀.word .unit ⟶ c},
      pointCell Z g (𝟙 x) = 𝟙 (pointObject Z g x) := fun {c x} =>
    congrArg (fun t : imageMap Z x ⟶ imageMap Z x => NatTrans.app t g)
      (Z.toPseudofunctor.map₂_id x)
  have e₁ : pointCell Z g (eqToHom q) = 𝟙 _ := hid
  have e₂ : pointCell Z g (eqToHom q'.symm) = 𝟙 _ := hid
  rw [e₁, e₂]
  erw [Category.id_comp, Category.comp_id]
  change (T.functorAt b).functor.map _ ≫ (T.pointIso g (h.comp s')).hom ≫
      (modelSentence φ (h.comp s')).functor.map θ.hom =
    ((T.pointIso g (h.comp s)).hom ≫ (modelSentence φ (h.comp s)).functor.map θ.hom) ≫
      (modelSentence φ h).functor.map
        (((modelSentence φ s).functor.map θ.inv ≫ (T.pointIso g s).inv) ≫
          (T.functorAt a).functor.map t ≫
            (T.pointIso g s').hom ≫ (modelSentence φ s').functor.map θ.hom)
  have hn : (T.functorAt b).functor.map ((imageMap Z (φ₀.sentence h)).functor.map t) ≫
      (T.pointIso (pointObject Z g (φ₀.sentence s')) h).hom =
    (T.pointIso (pointObject Z g (φ₀.sentence s)) h).hom ≫
      (modelSentence φ h).functor.map ((T.functorAt a).functor.map t) :=
    NatTrans.naturality (show imageMap Z (φ₀.sentence h) ≫ T.functorAt b ⟶
      T.functorAt a ≫ modelSentence φ h from (T.nat h).hom) t
  rw [T.pointIso_comp g s' h, T.pointIso_comp g s h]
  exact map_chase (T.functorAt b).functor (modelSentence φ h).functor
    (pointComp Z g (φ₀.sentence s) (φ₀.sentence h))
    (pointComp Z g (φ₀.sentence s') (φ₀.sentence h)) _
    (T.pointIso (pointObject Z g (φ₀.sentence s)) h).hom
    (T.pointIso (pointObject Z g (φ₀.sentence s')) h).hom (T.pointIso g s)
    (T.pointIso g s').hom ((modelSentence φ s).functor.mapIso θ)
    ((modelSentence φ s').functor.map θ.hom) _ hn

end ShortProofs.TuraevViroExtended.SentenceTransport

end
