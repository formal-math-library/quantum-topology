/-
The Turaev–Viro values of every class from those at the associator, the braiding and the twist.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.BentWords
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.CylinderCells
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.PointCorrection
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.WhiskeredValues
import Canon.TuraevViro.ExtendedTheory.Proofs.Generators.ImageModel
import Canon.TuraevViro.ExtendedTheory.Proofs.Sentences.ClassMorphism
import Canon.TuraevViro.ExtendedTheory.Proofs.Values

/-!
# The values of all classes from three classes

Let natural isomorphisms of the spaces of a homomorphism, with the centre as the category of the
circle, and the images of the cylinder operators be given at the values of sentences in the
circle.  Let them carry the state sums of every class to composition with a morphism, that of a
coherence cell to its value, and let whiskering by sentences act on these morphisms as the
homomorphism does.  If they carry the associator, the braiding and the twist in some injective
contexts to their values, then, corrected by automorphisms of the values of the surfaces, they
carry every class to its value, and the homomorphism is the extended Turaev–Viro theory.

## Main definitions

* `ShortProofs.TuraevViroExtended.IsSentenceValue`: a surface is the value of a sentence.
* `ShortProofs.TuraevViroExtended.IsValueAt`: morphisms of values are the values of the
  homomorphism at a generator in some context.

## Main results

* `ShortProofs.TuraevViroExtended.isValueAt_of_forall_context`: values right in every context out
  of the unit are values at the associator, the braiding and the twist.
* `ShortProofs.TuraevViroExtended.exists_value_correction`: the correction.
* `ShortProofs.TuraevViroExtended.isExtendedTheory_of_generatorValues`: the criterion.
-/

open CategoryTheory Bicategory MonoidalCategory BordismB TensorCat TuraevViro
open BordismPresentation BordismPresentation.Model

universe v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

/-- The surface `f` out of the empty manifold is the value of a sentence into the word of `n`
circles in the model of the input `I`. -/
def IsSentenceValue {I : BuildInput} (hI : I.IsCircleInput) (n : ℕ)
    {A : (BordismBicat 1).carrier} (f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ A) : Prop :=
  ∃ s : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ .unit (Surfaces.circlesWord n),
    f ≍ (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).sentence s

section Correction

variable {k : Type} [Field k] {V : FinSemisimpleLinCat.DeligneSymMonBicat.{0, v, u} k}
  (Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat)
  {I : BuildInput} (hI : I.IsCircleInput) {X : ℕ → (BordismBicat 1).carrier}

/-- The morphisms `τ` are the values of the homomorphism at the generator `x` in some context out
of the unit which is injective on 2-cells in the modular models in the target. -/
def IsValueAt (τ : ∀ n (f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ X n),
      IsSentenceValue hI n f → IsSentenceValue hI n f' → (f ⟶ f') →
        (pointObject Z ((unitMap Z).functor.obj V.unitObj) f ⟶
          pointObject Z ((unitMap Z).functor.obj V.unitObj) f'))
    {a b : FreeMonoidalCategory anomalyFreeModularPresentation.{0}.gen₀}
    {s s' : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ a b}
    (x : anomalyFreeModularPresentation.{0}.gen₂ s s') : Prop :=
  ∃ (n : ℕ) (K : Context anomalyFreeModularPresentation.{0}.gen₁ .unit (Surfaces.circlesWord n)
      a b),
    (∀ ψ : ModularModel.modularRelations.{0}.Model V.toSymMonBicat,
      Function.Injective (K.map V.toSymMonBicat ψ.obj ψ.hom (f := s) (g := s'))) ∧
    ∀ (f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ X n) hf hf' (η : f ⟶ f'),
      f ≍ (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).sentence (K.plug s) →
      f' ≍ (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).sentence (K.plug s') →
      η ≍ (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).paragraph
        (K.paragraph (Paragraph.ofGen x)) →
      τ n f f' hf hf' η = pointCell Z ((unitMap Z).functor.obj V.unitObj) η

variable {Z hI} in
/-- Values which are those of the homomorphism at a generator in every context out of the unit
are values at the associator, the braiding and the twist. -/
theorem isValueAt_of_forall_context {τ : ∀ n (f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶
      X n), IsSentenceValue hI n f → IsSentenceValue hI n f' → (f ⟶ f') →
        (pointObject Z ((unitMap Z).functor.obj V.unitObj) f ⟶
          pointObject Z ((unitMap Z).functor.obj V.unitObj) f')}
    {a b : FreeMonoidalCategory anomalyFreeModularPresentation.{0}.gen₀}
    {s s' : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ a b}
    {x : anomalyFreeModularPresentation.{0}.gen₂ s s'} (hx : IsCylinderCell x)
    (h : ∀ n (K : Context anomalyFreeModularPresentation.{0}.gen₁ .unit (Surfaces.circlesWord n)
        a b) (f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ X n) hf hf' (η : f ⟶ f'),
      f ≍ (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).sentence (K.plug s) →
      f' ≍ (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).sentence (K.plug s') →
      η ≍ (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).paragraph
        (K.paragraph (Paragraph.ofGen x)) →
      τ n f f' hf hf' η = pointCell Z ((unitMap Z).functor.obj V.unitObj) η) :
    IsValueAt Z hI τ x := by
  have ha : a = RibbonGen₁.A ∨ a = RibbonGen₁.A.tensor RibbonGen₁.A ∨
      a = (RibbonGen₁.A.tensor RibbonGen₁.A).tensor RibbonGen₁.A := by
    cases hx <;> first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)
  obtain ⟨n, K, hK⟩ := exists_injective_context_circlesWord ha b
  exact ⟨n, K, fun ψ => hK V.toSymMonBicat ψ s s', h n K⟩

/-- **The correction on the values of sentences.** -/
theorem exists_value_correction [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (hZ : V.IsBalancedCategoryOfImage Z (Classification.circlePseudomonoid hI) C θ)
    (hunit : ∀ f : 𝟙_ C ⟶ 𝟙_ C, ∃ a : k, f = a • 𝟙 _)
    (hX : ∀ n, (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).word
      (Surfaces.circlesWord n) = X n)
    {τ : ∀ n (f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ X n),
      IsSentenceValue hI n f → IsSentenceValue hI n f' → (f ⟶ f') →
        (pointObject Z ((unitMap Z).functor.obj V.unitObj) f ⟶
          pointObject Z ((unitMap Z).functor.obj V.unitObj) f')}
    (hcomp : ∀ n (f f' f'' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ X n) hf hf' hf''
      (η : f ⟶ f') (θ : f' ⟶ f''),
      τ n f f'' hf hf'' (η ≫ θ) = τ n f f' hf hf' η ≫ τ n f' f'' hf' hf'' θ)
    (hcoh : ∀ n
      (s s' : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ .unit (Surfaces.circlesWord n))
      (p : Paragraph anomalyFreeModularPresentation.{0}.gen₂ s s'), p.IsCoherence →
      ∀ (f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ X n) hf hf' (η : f ⟶ f'),
        f ≍ (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).sentence s →
        f' ≍ (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).sentence s' →
        η ≍ (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).paragraph p →
        τ n f f' hf hf' η = pointCell Z ((unitMap Z).functor.obj V.unitObj) η)
    (hwhisker : ∀ m n (h : BinarySentence anomalyFreeModularPresentation.{0}.gen₁
        (Surfaces.circlesWord m) (Surfaces.circlesWord n)) (h₀ : X m ⟶ X n),
      h₀ ≍ (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).sentence h →
      ∀ (f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ X m) hf hf' hg hg' (η : f ⟶ f'),
        τ n (f ≫ h₀) (f' ≫ h₀) hg hg' (η ▷ h₀) =
          (pointComp Z ((unitMap Z).functor.obj V.unitObj) f h₀).hom ≫
            (imageMap Z h₀).functor.map (τ m f f' hf hf' η) ≫
              (pointComp Z ((unitMap Z).functor.obj V.unitObj) f' h₀).inv)
    (halpha : IsValueAt Z hI τ RibbonGen₂.alpha) (hbeta : IsValueAt Z hI τ RibbonGen₂.beta)
    (htheta : IsValueAt Z hI τ RibbonGen₂.theta) :
    ∃ c : ∀ n (f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ X n), IsSentenceValue hI n f →
        (pointObject Z ((unitMap Z).functor.obj V.unitObj) f ≅
          pointObject Z ((unitMap Z).functor.obj V.unitObj) f),
      ∀ n (f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ X n) hf hf' (η : f ⟶ f'),
        pointCell Z ((unitMap Z).functor.obj V.unitObj) η ≫ (c n f' hf').hom =
          (c n f hf).hom ≫ τ n f f' hf hf' η := by
  let φ := modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data
  obtain rfl : X = fun n => φ.word (Surfaces.circlesWord n) := funext fun n => (hX n).symm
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
  have hs : ∀ n (s : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ .unit
      (Surfaces.circlesWord n)), IsSentenceValue hI n (φ.sentence s) := fun n s => ⟨s, HEq.rfl⟩
  let τ' n (s s' : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ .unit
      (Surfaces.circlesWord n)) (η : φ.sentence s ⟶ φ.sentence s') :=
    τ n (φ.sentence s) (φ.sentence s') (hs n s) (hs n s') η
  have gen {a b : FreeMonoidalCategory anomalyFreeModularPresentation.{0}.gen₀}
      {s s' : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ a b}
      {x : anomalyFreeModularPresentation.{0}.gen₂ s s'} (h : IsValueAt Z hI τ x) :
      IsPointImageAt hI.isAnomalyFree_data Z ((unitMap Z).functor.obj V.unitObj)
        Surfaces.circlesWord τ' x :=
    let ⟨n, K, hK, h⟩ := h
    ⟨n, K, hK, h _ _ _ _ _ HEq.rfl HEq.rfl HEq.rfl⟩
  obtain ⟨c, hc⟩ := exists_point_correction hI.isAnomalyFree_data hD hsimple T hg hg'
    Surfaces.circlesWord exists_structureEquiv_circlesWord τ'
    (fun n s s' s'' η θ => hcomp n _ _ _ _ _ _ η θ)
    (fun n _ _ p hp => hcoh n _ _ p hp _ _ _ _ _ HEq.rfl HEq.rfl HEq.rfl)
    (fun {m n} h s s' η => hwhisker m n h _ HEq.rfl _ _ (hs m s) (hs m s') (hs n (h.comp s))
      (hs n (h.comp s')) η)
    (gen halpha) (gen hbeta) (gen htheta)
  refine ⟨fun n f hf => (eq_of_heq hf.choose_spec).symm ▸ c n hf.choose,
    fun n f f' hf hf' η => ?_⟩
  have key : ∀ (s s' : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ .unit
      (Surfaces.circlesWord n)) (e : f = φ.sentence s) (e' : f' = φ.sentence s'),
      pointCell Z ((unitMap Z).functor.obj V.unitObj) η ≫ (e'.symm ▸ c n s').hom =
        (e.symm ▸ c n s).hom ≫ τ n f f' hf hf' η := by
    rintro s s' rfl rfl
    obtain ⟨p, rfl⟩ := Generation.exists_paragraph_eq_builtModel hI hI.isAnomalyFree_data s s' η
    exact hc n s s' p
  exact key _ _ (eq_of_heq hf.choose_spec) (eq_of_heq hf'.choose_spec)

end Correction

variable {k : Type} [Field k] [IsAlgClosed k]
  {V : FinSemisimpleLinCat.DeligneSymMonBicat.{0, v, max u v} k}
  {Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}}
  {D : {D : k // TensorCat.IsGlobalDimension k C D}}
  {e : DrinfeldCenter C ≌ (V.imageObj Z TuraevViro.circleObj).carrier}

/-- **The Turaev–Viro values from the associator, the braiding and the twist.**  Let state sums
commute with the operators of the cylinders and let these absorb some triangulated identity class
over each chord-free triangulation.  Let natural isomorphisms at the
values of sentences carry every class to composition with some morphism, coherence cells to their
values, and whiskering by sentences as the homomorphism does.  If they carry the three generators
in injective contexts to their values, then the homomorphism is the extended Turaev–Viro
theory. -/
theorem isExtendedTheory_of_generatorValues [e.functor.Additive] [e.functor.Linear k]
    {I : BuildInput} (hI : I.IsCircleInput) (hD₀ : D.1 ≠ 0)
    (hcircle : ∀ P : BalancedPseudomonoid (BordismBicat 1),
      (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P →
        V.IsBalancedCategoryOfImage Z P (DrinfeldCenter C)
          (pivotalTwist (C := DrinfeldCenter C) PivotalCategoryB.pivotalIso
            PivotalCategoryB.pivotalIso_naturality))
    (hproj : ∀ {n : ℕ}
      {f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      {W : TwoBordism f f'} {T : SurfaceTriangulation false f (markedPoint n)}
      {T' : SurfaceTriangulation false f' (markedPoint n)}
      (K : CobordismTriangulation W T T') (Y : Fin n → Center C),
      T'.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K.relative.map k Y r D =
        K.relative.map k Y r D ∘ₗ T.closure.projector k Y ⟨r.1, r.2.1⟩)
    (hcylinder : ∀ {n : ℕ}
      {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      (T : SurfaceTriangulation false f (markedPoint n)), T.IsChordFree →
      ∃ (W : TwoBordism f f) (K : CobordismTriangulation W T T),
        TwoBordism.Class.mk W = 𝟙 f ∧ ∀ Y : Fin n → Center C,
          T.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K.relative.map k Y r D =
            T.closure.projector k Y ⟨r.1, r.2.1⟩)
    (Φ : ∀ {n : ℕ} {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n},
      IsSentenceValue hI n f → ChordFreeSpaces r e f)
    (hnat : ∀ {n : ℕ} {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      (hf : IsSentenceValue hI n f), (Φ hf).IsNatural)
    (τ : ∀ n (f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n),
      IsSentenceValue hI n f → IsSentenceValue hI n f' → (f ⟶ f') →
        (surfaceObject Z f ⟶ surfaceObject Z f'))
    (hclass : ∀ n (f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n) hf hf'
      (η : f ⟶ f'), IsClassMorphism r e D (Φ hf) (Φ hf') η (τ n f f' hf hf' η))
    (hcoh : ∀ n
      (s s' : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ .unit (Surfaces.circlesWord n))
      (p : Paragraph anomalyFreeModularPresentation.{0}.gen₂ s s'), p.IsCoherence →
      ∀ (f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n) hf hf'
        (η : f ⟶ f'),
        f ≍ (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).sentence s →
        f' ≍ (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).sentence s' →
        η ≍ (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).paragraph p →
        τ n f f' hf hf' η = cobordismValue Z η)
    (hwhisker : ∀ m n (h : BinarySentence anomalyFreeModularPresentation.{0}.gen₁
        (Surfaces.circlesWord m) (Surfaces.circlesWord n))
      (h₀ : TuraevViro.circles m ⟶ TuraevViro.circles n),
      h₀ ≍ (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).sentence h →
      ∀ (f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles m) hf hf' hg hg'
        (η : f ⟶ f'),
        τ n (f ≫ h₀) (f' ≫ h₀) hg hg' (η ▷ h₀) = (whiskerObjectIso Z h₀ f).hom ≫
          (middleMap Z h₀).functor.map (τ m f f' hf hf' η) ≫ (whiskerObjectIso Z h₀ f').inv)
    (halpha : IsValueAt Z hI τ RibbonGen₂.alpha) (hbeta : IsValueAt Z hI τ RibbonGen₂.beta)
    (htheta : IsValueAt Z hI τ RibbonGen₂.theta) :
    IsExtendedTheory Z C r D := by
  have hP := Classification.isCirclePseudomonoid_circlePseudomonoid hI
  -- the morphism of a composite is the composite
  have hτ : ∀ n (f f' f'' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n)
      hf hf' hf'' (η : f ⟶ f') (θ : f' ⟶ f''),
      τ n f f'' hf hf'' (η ≫ θ) = τ n f f' hf hf' η ≫ τ n f' f'' hf' hf'' θ := fun n f f' f''
      hf hf' hf'' η θ => by
    obtain ⟨T₁⟩ := Surfaces.nonempty_surfaceTriangulation f
    exact IsClassMorphism.eq hD₀ (fun W => nonempty_cobordismTriangulation W)
      (fun T _ => Surfaces.exists_agreeOnCircles T)
      (fun h h' h'' => map_eq_comp_of_class_comp hD₀ h h' h'') hproj
      (fun {_ _ _} h {_} K Y => projector_comp_map_of_identityClass hD₀ hcylinder h K Y) T₁
      (hnat hf) (hnat hf'') (hclass n f f'' hf hf'' (η ≫ θ))
      (IsClassMorphism.comp hD₀ (fun W => nonempty_cobordismTriangulation W)
        (fun K => K.agreeOnCircles) (fun T _ => Surfaces.exists_agreeOnCircles T)
        (fun h h' h'' => map_eq_comp_of_class_comp hD₀ h h' h'') hproj (hclass n f f' hf hf' η)
        (hclass n f' f'' hf' hf'' θ))
  obtain ⟨c, hc⟩ : ∃ c : ∀ n (f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶
      TuraevViro.circles n), IsSentenceValue hI n f → (surfaceObject Z f ≅ surfaceObject Z f),
      ∀ n (f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n) hf hf'
        (η : f ⟶ f'),
        cobordismValue Z η ≫ (c n f' hf').hom = (c n f hf).hom ≫ τ n f f' hf hf' η :=
    exists_value_correction Z hI (hcircle _ hP) (exists_eq_smul_id_center C) evalWord_circlesWord
      hτ hcoh hwhisker halpha hbeta htheta
  refine isExtendedTheory_of_sentenceValues hI hD₀ hcircle hproj hcylinder
    (fun {n f} hf T hT Y => (Linear.homCongr k (Iso.refl _) (c n f hf)).trans (Φ hf T hT Y))
    (fun {n f} hf T hT Y Y' g x => ?_) fun {n f f'} hf hf' η T hT T' hT' W hW K Y x => ?_
  · simp only [LinearEquiv.trans_apply, Linear.homCongr_apply, Iso.refl_inv, Category.id_comp,
      Category.assoc]
    exact hnat hf T hT Y Y' g (x ≫ (c n f hf).hom)
  · simp only [LinearEquiv.trans_apply, Linear.homCongr_apply, Iso.refl_inv, Category.id_comp,
      Category.assoc, hc n f f' hf hf' η]
    exact (hclass n f f' hf hf' η T hT T' hT' W hW K Y _).trans (by rw [Category.assoc])

end ShortProofs.TuraevViroExtended

end
