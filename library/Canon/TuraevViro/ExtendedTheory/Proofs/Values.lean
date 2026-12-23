/-
The Turaev–Viro values of a homomorphism from those at the values of sentences.
-/
import Canon.Lemmas.BordismPresentation.Generation.Assembly.Final
import Canon.Lemmas.BordismPresentation.Model.Proofs.Assembly
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Classification.Circle
import Canon.Lemmas.BordismPresentation.Surfaces.Transport
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.Converse
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.Proofs.Existence
import Canon.Lemmas.ShortProofs.TuraevViro.Composition.Proofs.ClassMap
import Canon.TuraevViro.ExtendedTheory.Proofs.Bridge.ChordFree
import Canon.TuraevViro.ExtendedTheory.Proofs.Invariance.MapInvariance
import Canon.TuraevViro.ExtendedTheory.Proofs.Sentences.ClassMorphism
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Existence

/-!
# The values at every surface from those at the values of sentences

Every surface out of the empty manifold is isomorphic to the value of a sentence in the circle.
The state sums depend only on the classes of cobordisms and compose, and cobordisms are
triangulated.  So natural isomorphisms for the chord-free triangulations of the values of
sentences, through which every class between these values acts as the value of the homomorphism,
make it the extended Turaev–Viro theory.

## Main results

* `ShortProofs.TuraevViroExtended.exists_base_iso`: every surface is isomorphic to the value of a
  sentence.
* `ShortProofs.TuraevViroExtended.map_eq_comp_of_class_comp`: state sums compose.
* `ShortProofs.TuraevViroExtended.projector_comp_map_of_identityClass`: absorption of one
  triangulated identity class gives that of all.
* `ShortProofs.TuraevViroExtended.isExtendedTheory_of_sentenceValues`: the criterion.
-/

open CategoryTheory Bicategory MonoidalCategory BordismB TensorCat TuraevViro
open BordismPresentation BordismPresentation.Model
open scoped CategoryTheory.Prod

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

/-- Every surface out of the empty manifold is isomorphic to the value of a sentence. -/
theorem exists_base_iso {I : BuildInput} (hI : I.IsCircleInput) {n : ℕ}
    (f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n) :
    ∃ f₀ : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n,
      (∃ s : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ .unit
          (Surfaces.circlesWord n),
        f₀ ≍ (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).sentence s) ∧
      Nonempty (f₀ ≅ f) := by
  let φ := modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data
  have key : ∀ (X : (BordismBicat 1).carrier) (_ : φ.word (Surfaces.circlesWord n) = X)
      (f : φ.word .unit ⟶ X), ∃ f₀ : φ.word .unit ⟶ X,
        (∃ s : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ .unit
          (Surfaces.circlesWord n), f₀ ≍ φ.sentence s) ∧ Nonempty (f₀ ≅ f) := by
    rintro X rfl f
    obtain ⟨s, hs⟩ := Surfaces.exists_model_sentence_iso φ rfl
      (heq_of_eq (Generation.classOf_mul hI)) (heq_of_eq (Generation.classOf_comul hI))
      (heq_of_eq (Generation.classOf_unit hI)) (heq_of_eq (Generation.classOf_counit hI)) f
    exact ⟨_, ⟨s, HEq.rfl⟩, hs⟩
  exact key _ (evalWord_circlesWord n) f

variable {k : Type w} [Field k] [IsAlgClosed k]
  {V : FinSemisimpleLinCat.DeligneSymMonBicat.{w, v, max u v} k}
  {Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}}
  {D : {D : k // TensorCat.IsGlobalDimension k C D}}
  {e : DrinfeldCenter C ≌ (V.imageObj Z TuraevViro.circleObj).carrier}

/-- The state sum of a composite class is the composite of the state sums. -/
theorem map_eq_comp_of_class_comp (hD₀ : D.1 ≠ 0) {n : ℕ}
    {f f' f'' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
    {η : f ⟶ f'} {η' : f' ⟶ f''}
    {W : TwoBordism f f'} {W' : TwoBordism f' f''} {W'' : TwoBordism f f''}
    (h : TwoBordism.Class.mk W = η) (h' : TwoBordism.Class.mk W' = η')
    (h'' : TwoBordism.Class.mk W'' = η ≫ η')
    {T : SurfaceTriangulation false f (markedPoint n)}
    {T' : SurfaceTriangulation false f' (markedPoint n)}
    {T'' : SurfaceTriangulation false f'' (markedPoint n)}
    (K : CobordismTriangulation W T T') (K' : CobordismTriangulation W' T' T'')
    (K'' : CobordismTriangulation W'' T T'') (Y : Fin n → Center C) :
    K''.relative.map k Y r D = K'.relative.map k Y r D ∘ₗ K.relative.map k Y r D :=
  map_eq_comp_of_mk_eq_comp r D
    (fun {_ _ _ _} hV {_ _} L L' Y => TVInvariance.map_eq_of_mk_eq_mk Y r D hD₀ hV L L')
    h h' h'' K K' K'' Y

/-- The operator of the cylinder absorbs every triangulated identity class when it absorbs one
over each chord-free triangulation: the two ends of a triangulation of an identity class have no
common chord, so they are chord-free. -/
theorem projector_comp_map_of_identityClass (hD₀ : D.1 ≠ 0)
    (hcylinder : ∀ {n : ℕ}
      {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      (T : SurfaceTriangulation false f (markedPoint n)), T.IsChordFree →
      ∃ (W : TwoBordism f f) (K : CobordismTriangulation W T T),
        TwoBordism.Class.mk W = 𝟙 f ∧ ∀ Y : Fin n → Center C,
          T.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K.relative.map k Y r D =
            T.closure.projector k Y ⟨r.1, r.2.1⟩)
    {n : ℕ} {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
    {W : TwoBordism f f} (h : TwoBordism.Class.mk W = 𝟙 f)
    {T : SurfaceTriangulation false f (markedPoint n)} (K : CobordismTriangulation W T T)
    (Y : Fin n → Center C) :
    T.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K.relative.map k Y r D =
      T.closure.projector k Y ⟨r.1, r.2.1⟩ := by
  obtain ⟨W', K', h', hK'⟩ := hcylinder T fun a ha hv =>
    K.haveNoCommonChord _ (SurfaceTriangulation.IsCircleMap.id T) a ha hv
      (by rwa [Finset.image_id])
  rw [TVInvariance.map_eq_of_mk_eq_mk Y r D hD₀ (h.trans h'.symm) K K']
  exact hK' Y

/-- **The Turaev–Viro values from those at the values of sentences.**  Let the operators of the
cylinders commute with state sums and absorb some triangulated identity class over each chord-free
triangulation.  Let natural isomorphisms be given for the chord-free triangulations of the values
of sentences, through which the state sums of every class between these values are composition
with the value of the homomorphism.  Then the homomorphism is the extended Turaev–Viro theory. -/
theorem isExtendedTheory_of_sentenceValues [e.functor.Additive] [e.functor.Linear k]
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
      (∃ s : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ .unit
          (Surfaces.circlesWord n),
        f ≍ (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).sentence s) →
      ChordFreeSpaces r e f)
    (hnat : ∀ {n : ℕ} {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      (hf : ∃ s : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ .unit
          (Surfaces.circlesWord n),
        f ≍ (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).sentence s),
      (Φ hf).IsNatural)
    (hvalue : ∀ {n : ℕ}
      {f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      (hf : ∃ s : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ .unit
          (Surfaces.circlesWord n),
        f ≍ (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).sentence s)
      (hf' : ∃ s : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ .unit
          (Surfaces.circlesWord n),
        f' ≍ (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).sentence s)
      (η : f ⟶ f'), IsClassMorphism r e D (Φ hf) (Φ hf') η (cobordismValue Z η)) :
    IsExtendedTheory Z C r D :=
  isExtendedTheory_of_classValues hD₀ (fun W => nonempty_cobordismTriangulation W)
    (fun K => K.agreeOnCircles) (fun T _ => Surfaces.exists_agreeOnCircles T)
    (fun h h' h'' => map_eq_comp_of_class_comp hD₀ h h' h'') hproj
    (fun {_ _ _} h {_} K Y => projector_comp_map_of_identityClass hD₀ hcylinder h K Y) hcircle
    ⟨_, Classification.isCirclePseudomonoid_circlePseudomonoid hI⟩
    (fun hT₁ hagree Y => nonempty_range_equiv_of_agreeOnCircles r D hD₀
      (fun W => nonempty_cobordismTriangulation W)
      (fun h h' h'' => map_eq_comp_of_class_comp hD₀ h h' h'') hproj
      (fun {_ _ _} h {_} K Y => projector_comp_map_of_identityClass hD₀ hcylinder h K Y)
      hT₁ hagree Y)
    _ (fun f => exists_base_iso hI f) Φ hnat hvalue

end ShortProofs.TuraevViroExtended

end
