/-
Second values of bordism classes from a system of pieces compared with a model.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.LinearTrees
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.Contexts
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.LinearCoherent
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.ColourDescent
import Canon.TuraevViro.ExtendedTheory.Proofs.Existence.FaithfulValues
import Canon.TuraevViro.ExtendedTheory.Proofs.Sentences.SentencePoint

/-!
# Second values from a system of pieces

Let a coherent system of pieces be compared with the values of data in linear categories, and let
every 2-cell of another bicategory between the values of sentences out of the empty word act on
its spaces, so that composites act one after the other, paragraphs as in the system and whiskered
cells on the first factor of glued vectors.  Through the comparison these 2-cells have second
values in linear categories, which agree with the data where the comparison commutes.

## Main results

* `ShortProofs.TuraevViroExtended.exists_sentenceValues_of_action`: the values.
-/

open CategoryTheory Bicategory BordismPresentation CategoryTheory.FinSemisimpleLinCat

universe w₁ v₁ u₁ w v v' u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open Pieces

variable {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}

/-- Linear maps from the morphisms into `a` to those into `b`, out of each member of a simple
family, are composition with one morphism. -/
theorem Pieces.IsSimpleFamily.exists_comp_eq {E : Type*} [Category* E] [Preadditive E] [Linear k E]
    {J : Type*} {G : J → E} (hG : IsSimpleFamily k G) {a b : E}
    (L : ∀ j, (G j ⟶ a) →ₗ[k] (G j ⟶ b)) : ∃ t : a ⟶ b, ∀ j x, L j x = x ≫ t := by
  refine (existsUnique_comp_eq hG.generates (fun j => (L j).toAddMonoidHom)
    fun j j' f x => ?_).exists
  by_cases h : j = j'
  · subst h
    obtain ⟨c, rfl⟩ := hG.exists_eq_smul f
    simp
  · simp [hG.eq_zero h f]

/-- A 2-cell out of the unit is known from composition with its component at the generator after
morphisms out of a generating family. -/
theorem eq_of_forall_comp_app {A : FinSemisimpleLinCat.{w, v, u} k} {J : Type*} {G : J → A}
    (hG : GeneratesSummands G) {F F' : V.monoidal.tensorUnit.unit ⟶ A} {t t' : F ⟶ F'}
    (h : ∀ j (x : G j ⟶ F.functor.obj V.unitObj),
      x ≫ NatTrans.app t V.unitObj = x ≫ NatTrans.app t' V.unitObj) : t = t' := by
  refine (bijective_app_of_generates V.generates_unitObj V.exists_eq_smul F F').injective ?_
  obtain ⟨n, j, p, s, hps⟩ := hG (F.functor.obj V.unitObj)
  have key : ∀ r : F.functor.obj V.unitObj ⟶ F'.functor.obj V.unitObj,
      r = ∑ l, p l ≫ s l ≫ r := fun r => by
    simp only [← Category.assoc, ← Preadditive.sum_comp, hps, Category.id_comp]
  exact (key _).trans ((Finset.sum_congr rfl fun l _ => congrArg (p l ≫ ·) (h _ (s l))).trans
    (key _).symm)

variable {B : SymMonBicat.{w₁, v₁, u₁}} {S₀ : ModularObjectData B}
  {M : ModularObjectData V.toSymMonBicat} {J : Type} {G : PUnit.{1} → J → dataCat V M}
  {hc : ∀ g, IsSimpleFamily k (G g)} {S : PieceSystem.{v'} J k CylinderCell.{0}}
  (φ : WordIso S (linearSystem V (fun _ => dataCat V M) (dataHom.{_, _, _, 0} M) G
    (fun c : CylinderCell _ _ => dataHom₂ M c.1) hc))

/-- **Second values from an action on the pieces.** -/
theorem exists_sentenceValues_of_action (hS : S.IsCoherent) (hspan : S.IsSpanned)
    (A : ∀ {y : FreeMonoidalCategory PUnit.{1}} (s s' : BinarySentence RibbonGen₁.{0} .unit y),
      (B.evalSentence (fun _ => S₀.obj) (dataHom S₀) s ⟶
        B.evalSentence (fun _ => S₀.obj) (dataHom S₀) s') →
      ∀ Y, S.space s PUnit.unit Y →ₗ[k] S.space s' PUnit.unit Y)
    (hcomp : ∀ {y : FreeMonoidalCategory PUnit.{1}}
      (s s' s'' : BinarySentence RibbonGen₁.{0} .unit y)
      (η : B.evalSentence (fun _ => S₀.obj) (dataHom S₀) s ⟶
        B.evalSentence (fun _ => S₀.obj) (dataHom S₀) s')
      (θ : B.evalSentence (fun _ => S₀.obj) (dataHom S₀) s' ⟶
        B.evalSentence (fun _ => S₀.obj) (dataHom S₀) s'') (Y) (v),
      A s s'' (η ≫ θ) Y v = A s' s'' θ Y (A s s' η Y v))
    (hact : ∀ {y : FreeMonoidalCategory PUnit.{1}} {s s' : BinarySentence RibbonGen₁.{0} .unit y}
      (p : Paragraph CylinderCell.{0} s s') (Y) (v),
      A s s' (B.evalParagraph (fun _ => S₀.obj) (dataHom S₀)
        (fun c : CylinderCell _ _ => dataHom₂ S₀ c.1) p) Y v = S.act p PUnit.unit Y v)
    (hglue : ∀ {y z : FreeMonoidalCategory PUnit.{1}} (h : BinarySentence RibbonGen₁.{0} y z)
      (s s' : BinarySentence RibbonGen₁.{0} .unit y)
      (η : B.evalSentence (fun _ => S₀.obj) (dataHom S₀) s ⟶
        B.evalSentence (fun _ => S₀.obj) (dataHom S₀) s') (X) (Y) (v) (w),
      A (h.comp s) (h.comp s') (η ▷ B.evalSentence (fun _ => S₀.obj) (dataHom S₀) h) Y
          (S.glue h s PUnit.unit X Y v w) =
        S.glue h s' PUnit.unit X Y (A s s' η X v) w) :
    ∃ τ : SentenceValues (tN := dataHom₂.{_, _, _, 0} S₀) (tM := dataHom₂.{_, _, _, 0} M),
      (∀ {y : FreeMonoidalCategory PUnit.{1}} (s s' : BinarySentence RibbonGen₁.{0} .unit y)
        (η : B.evalSentence (fun _ => S₀.obj) (dataHom S₀) s ⟶
          B.evalSentence (fun _ => S₀.obj) (dataHom S₀) s') (Y) (v),
        φ.equiv s' PUnit.unit Y (A s s' η Y v) =
          pieceCell V (fun _ => dataCat V M) (dataHom M) G (τ.value s s' η) PUnit.unit Y
            (φ.equiv s PUnit.unit Y v)) ∧
      ∀ {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence RibbonGen₁.{0} a b}
        (c : CylinderCell f g), φ.Commutes (Paragraph.ofGen c) →
          τ.Agree (dataHom₂ S₀ c.1) (dataHom₂ M c.1) := by
  have hlin := isCoherent_linearSystem V (fun _ => dataCat V M) (dataHom.{_, _, _, 0} M) G
    (fun c : CylinderCell _ _ => dataHom₂ M c.1) hc
  have gen := fun y => (isSimpleFamily_colourPure V (fun _ => dataCat V M) hc y)
  -- the 2-cell with the components that the action prescribes
  have key : ∀ (y : FreeMonoidalCategory PUnit.{1})
      (s s' : BinarySentence RibbonGen₁.{0} .unit y)
      (η : B.evalSentence (fun _ => S₀.obj) (dataHom S₀) s ⟶
        B.evalSentence (fun _ => S₀.obj) (dataHom S₀) s'),
      ∃ t : sentenceMap V (fun _ => dataCat V M) (dataHom M) s ⟶
          sentenceMap V (fun _ => dataCat V M) (dataHom M) s',
        ∀ Y v, φ.equiv s' PUnit.unit Y (A s s' η Y v) =
          φ.equiv s PUnit.unit Y v ≫ NatTrans.app t V.unitObj := by
    intro y s s' η
    obtain ⟨t₀, ht₀⟩ := (gen y).exists_comp_eq fun Y => (φ.equiv s' PUnit.unit Y).toLinearMap ∘ₗ
      A s s' η Y ∘ₗ (φ.equiv s PUnit.unit Y).symm.toLinearMap
    obtain ⟨t, rfl⟩ := (bijective_app_of_generates V.generates_unitObj V.exists_eq_smul
      (sentenceMap V (fun _ => dataCat V M) (dataHom M) s)
      (sentenceMap V (fun _ => dataCat V M) (dataHom M) s')).surjective t₀
    refine ⟨t, fun Y v => ?_⟩
    have := ht₀ Y (φ.equiv s PUnit.unit Y v)
    exact (congrArg (fun v => φ.equiv s' PUnit.unit Y (A s s' η Y v))
      (LinearEquiv.symm_apply_apply _ v).symm).trans this
  choose t ht using key
  -- a 2-cell with these components is that one
  have uniq : ∀ {y : FreeMonoidalCategory PUnit.{1}} (s s' : BinarySentence RibbonGen₁.{0} .unit y)
      (η : B.evalSentence (fun _ => S₀.obj) (dataHom S₀) s ⟶
        B.evalSentence (fun _ => S₀.obj) (dataHom S₀) s')
      (u : sentenceMap V (fun _ => dataCat V M) (dataHom M) s ⟶
          sentenceMap V (fun _ => dataCat V M) (dataHom M) s'),
      (∀ Y v, φ.equiv s' PUnit.unit Y (A s s' η Y v) =
        φ.equiv s PUnit.unit Y v ≫ NatTrans.app u V.unitObj) → t y s s' η = u := by
    intro y s s' η u hu
    refine eq_of_forall_comp_app (gen y).generates fun Y x => ?_
    obtain ⟨v, rfl⟩ := (φ.equiv s PUnit.unit Y).surjective x
    exact (ht y s s' η Y v).symm.trans (hu Y v)
  -- a paragraph which the comparison commutes with has the value of the data
  have cell : ∀ {y : FreeMonoidalCategory PUnit.{1}} {s s' : BinarySentence RibbonGen₁.{0} .unit y}
      (p : Paragraph CylinderCell.{0} s s'), φ.Commutes p →
      t y s s' (B.evalParagraph (fun _ => S₀.obj) (dataHom S₀)
        (fun c : CylinderCell _ _ => dataHom₂ S₀ c.1) p) =
        V.toSymMonBicat.evalParagraph (fun _ => M.obj) (dataHom M)
          (fun c : CylinderCell _ _ => dataHom₂ M c.1) p := fun p hp =>
    uniq _ _ _ _ fun Y v => (congrArg _ (hact p Y v)).trans (hp PUnit.unit Y v)
  refine ⟨{
    value := t _
    value_comp := fun s s' s'' η θ => uniq _ _ _ _ fun Y v => ?_
    value_coherence := fun {y s s'} p hp => ?_
    value_whiskerRight := fun h s s' η => uniq _ _ _ _ fun Y v => ?_ },
    fun s s' => ht _ s s', fun {a b f g} c hc y K => ?_⟩
  · refine (congrArg _ (hcomp s s' s'' η θ Y v)).trans ((ht _ _ _ _ _ _).trans ?_)
    exact (congrArg (· ≫ _) (ht _ _ _ _ _ _)).trans (Category.assoc _ _ _)
  · exact (congrArg _ (evalParagraph_coherencePart _ _ p hp).symm).trans
      ((cell _ (φ.equiv_act_of_isCoherence hS hlin hspan _ (isCoherence_coherencePart p hp))).trans
        (evalParagraph_coherencePart _ _ p hp))
  · refine LinearMap.congr_fun (S.ext_glue
      (L := (φ.equiv (h.comp s') PUnit.unit Y).toLinearMap ∘ₗ A _ _ _ Y)
      (L' := Linear.rightComp k _ (NatTrans.app (t _ s s' η ▷ sentenceMap V (fun _ => dataCat V M)
        (dataHom M) h) V.unitObj) ∘ₗ (φ.equiv (h.comp s) PUnit.unit Y).toLinearMap)
      fun X v w => ?_) v
    refine (congrArg _ (hglue h s s' η X Y v w)).trans ((φ.equiv_glue ..).trans ?_)
    refine Eq.trans ?_ (congrArg (· ≫ _) (φ.equiv_glue h s PUnit.unit X Y v w)).symm
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact congrArg (φ.equiv h X Y w ≫ ·) ((congrArg _ (ht _ s s' η X v)).trans
      (Functor.map_comp _ _ _))
  · exact (congrArg _ (K.evalParagraph_paragraph B _ _ _ (Paragraph.ofGen c)).symm).trans
      ((cell _ (φ.commutes_paragraph hS hlin K hc)).trans
        (K.evalParagraph_paragraph V.toSymMonBicat _ _ _ (Paragraph.ofGen c)))

end ShortProofs.TuraevViroExtended

end
