/-
The correction of morphisms given for the classes between the values of sentences.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Generators.Values

/-!
# The correction, sentence by sentence

Different sentences may have one surface as value, so morphisms are given for the classes between
the values of two sentences, indexed by the sentences.  If they compose, are the values of the
homomorphism at coherence cells and at the associator, the braiding and the twist in contexts,
and are whiskered by sentences as the homomorphism does, then they are its values up to one
automorphism for each sentence.

## Main results

* `ShortProofs.TuraevViroExtended.exists_sentence_correction`: the correction.
-/

open CategoryTheory Bicategory MonoidalCategory BordismB TensorCat TuraevViro
open BordismPresentation BordismPresentation.Model

universe v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {k : Type} [Field k] {V : FinSemisimpleLinCat.DeligneSymMonBicat.{0, v, u} k}
  (Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat)

/-- The component of an identity cell. -/
theorem pointCell_id {a b : (BordismBicat 1).carrier} (g : V.imageObj Z a) (f : a ⟶ b) :
    pointCell Z g (𝟙 f) = 𝟙 (pointObject Z g f) :=
  congrArg (fun t : imageMap Z f ⟶ imageMap Z f => NatTrans.app t g)
    (Z.toPseudofunctor.map₂_id f)

/-- **The correction, sentence by sentence.** -/
theorem exists_sentence_correction [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    {I : BuildInput} (hI : I.IsCircleInput)
    (hZ : V.IsBalancedCategoryOfImage Z (Classification.circlePseudomonoid hI) C θ)
    (hunit : ∀ f : 𝟙_ C ⟶ 𝟙_ C, ∃ a : k, f = a • 𝟙 _) {X : ℕ → (BordismBicat 1).carrier}
    (hX : ∀ n, (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).word
      (Surfaces.circlesWord n) = X n)
    {F : ∀ n, BinarySentence anomalyFreeModularPresentation.{0}.gen₁ .unit
      (Surfaces.circlesWord n) → ((BordismBicat 1).monoidal.tensorUnit.unit ⟶ X n)}
    (hF : ∀ n s, F n s ≍ (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).sentence s)
    {τ : ∀ n s s', (F n s ⟶ F n s') →
      (pointObject Z ((unitMap Z).functor.obj V.unitObj) (F n s) ⟶
        pointObject Z ((unitMap Z).functor.obj V.unitObj) (F n s'))}
    (hcomp : ∀ n s s' s'' (η : F n s ⟶ F n s') (θ : F n s' ⟶ F n s''),
      τ n s s'' (η ≫ θ) = τ n s s' η ≫ τ n s' s'' θ)
    (hcoh : ∀ n s s' (p : Paragraph anomalyFreeModularPresentation.{0}.gen₂ s s'), p.IsCoherence →
      ∀ η : F n s ⟶ F n s',
        η ≍ (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).paragraph p →
        τ n s s' η = pointCell Z ((unitMap Z).functor.obj V.unitObj) η)
    (hwhisker : ∀ m n (h : BinarySentence anomalyFreeModularPresentation.{0}.gen₁
        (Surfaces.circlesWord m) (Surfaces.circlesWord n)) (h₀ : X m ⟶ X n),
      h₀ ≍ (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).sentence h →
      ∀ s s' (e : F n (h.comp s) = F m s ≫ h₀) (e' : F n (h.comp s') = F m s' ≫ h₀)
        (η : F m s ⟶ F m s'),
        τ n (h.comp s) (h.comp s') (eqToHom e ≫ η ▷ h₀ ≫ eqToHom e'.symm) =
          pointCell Z ((unitMap Z).functor.obj V.unitObj) (eqToHom e) ≫
            (pointComp Z ((unitMap Z).functor.obj V.unitObj) (F m s) h₀).hom ≫
              (imageMap Z h₀).functor.map (τ m s s' η) ≫
                (pointComp Z ((unitMap Z).functor.obj V.unitObj) (F m s') h₀).inv ≫
                  pointCell Z ((unitMap Z).functor.obj V.unitObj) (eqToHom e'.symm))
    (hgen : ∀ {a b : FreeMonoidalCategory anomalyFreeModularPresentation.{0}.gen₀}
      {f f' : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ a b}
      (x : anomalyFreeModularPresentation.{0}.gen₂ f f'), IsCylinderCell x →
      ∀ n (K : Context anomalyFreeModularPresentation.{0}.gen₁ .unit (Surfaces.circlesWord n) a b)
        (η : F n (K.plug f) ⟶ F n (K.plug f')),
        η ≍ (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).paragraph
          (K.paragraph (Paragraph.ofGen x)) →
        τ n _ _ η = pointCell Z ((unitMap Z).functor.obj V.unitObj) η) :
    ∃ c : ∀ n s, pointObject Z ((unitMap Z).functor.obj V.unitObj) (F n s) ≅
        pointObject Z ((unitMap Z).functor.obj V.unitObj) (F n s),
      ∀ n s s' (η : F n s ⟶ F n s'),
        pointCell Z ((unitMap Z).functor.obj V.unitObj) η ≫ (c n s').hom =
          (c n s).hom ≫ τ n s s' η := by
  let φ := modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data
  obtain rfl : X = fun n => φ.word (Surfaces.circlesWord n) := funext fun n => (hX n).symm
  obtain rfl : F = fun n s => φ.sentence s :=
    funext fun n => funext fun s => eq_of_heq (hF n s)
  obtain ⟨D, hD, hsimple, -, ⟨T⟩⟩ := exists_sentenceTransport hI Z hZ hunit
  have := isEquivalence_unitMap Z
  have hg : GeneratesSummands fun _ : PUnit.{1} => (unitMap Z).functor.obj V.unitObj :=
    generatesSummands_map (unitMap Z).functor V.generates_unitObj
  have hg' : ∀ ψ : (unitMap Z).functor.obj V.unitObj ⟶ (unitMap Z).functor.obj V.unitObj,
      ∃ a : k, ψ = a • 𝟙 _ := fun ψ => by
    obtain ⟨ψ', rfl⟩ := (unitMap Z).functor.map_surjective ψ
    obtain ⟨a, rfl⟩ := V.exists_eq_smul ψ'
    exact ⟨a, ((unitMap Z).functor.map_smul _ _).trans
      (congrArg (a • ·) ((unitMap Z).functor.map_id _))⟩
  have gen {a b : FreeMonoidalCategory anomalyFreeModularPresentation.{0}.gen₀}
      {f f' : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ a b}
      {x : anomalyFreeModularPresentation.{0}.gen₂ f f'} (hx : IsCylinderCell x) :
      IsPointImageAt hI.isAnomalyFree_data Z ((unitMap Z).functor.obj V.unitObj)
        Surfaces.circlesWord τ x := by
    have ha : a = RibbonGen₁.A ∨ a = RibbonGen₁.A.tensor RibbonGen₁.A ∨
        a = (RibbonGen₁.A.tensor RibbonGen₁.A).tensor RibbonGen₁.A := by
      cases hx <;> first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)
    obtain ⟨n, K, hK⟩ := exists_injective_context_circlesWord ha b
    exact ⟨n, K, fun ψ => hK V.toSymMonBicat ψ f f', hgen x hx n K _ HEq.rfl⟩
  obtain ⟨c, hc⟩ := exists_point_correction hI.isAnomalyFree_data hD hsimple T hg hg'
    Surfaces.circlesWord exists_structureEquiv_circlesWord τ hcomp
    (fun n {s s'} p hp => hcoh n s s' p hp _ HEq.rfl)
    (fun {m n} h s s' η => by
      have := hwhisker m n h _ HEq.rfl s s' rfl rfl η
      simp only at this
      erw [pointCell_id, pointCell_id, Category.id_comp, Category.id_comp, Category.comp_id,
        Category.comp_id] at this
      exact this)
    (gen .alpha) (gen .beta) (gen .theta)
  refine ⟨c, fun n s s' η => ?_⟩
  obtain ⟨p, rfl⟩ := Generation.exists_paragraph_eq_builtModel hI hI.isAnomalyFree_data s s' η
  exact hc n s s' p

end ShortProofs.TuraevViroExtended

end
