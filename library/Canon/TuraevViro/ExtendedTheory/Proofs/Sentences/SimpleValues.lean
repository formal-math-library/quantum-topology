/-
The extended theory from values of sentences at simple colours.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TubeBijective
import Canon.Lemmas.ShortProofs.TuraevViro.Transport.Proofs.RangeValue
import Canon.TuraevViro.ExtendedTheory.Proofs.Generators.Values
import Canon.TuraevViro.ExtendedTheory.Proofs.Sentences.PatternValues
import Canon.TuraevViro.ExtendedTheory.Proofs.Sentences.SentenceCorrection

/-!
# From values at simple colours to the extended theory

Let isomorphisms be given, at a simple family of colours and on chosen triangulations of the
values of sentences, between the spaces of a homomorphism and the images of the operators of the
cylinders.  Each class then has one morphism through them.  If this is the value of the
homomorphism at coherence cells and at the associator, the braiding and the twist in contexts,
and is whiskered by sentences as the homomorphism does, then, with insertion systems for the
identity surfaces of the circles, the homomorphism is the extended Turaev–Viro theory.

## Main definitions

* `ShortProofs.TuraevViroExtended.sentenceSurface`: the value of a sentence as a surface.
* `ShortProofs.TuraevViroExtended.IsSimpleMorphism`: the morphism of a class at simple colours.

## Main results

* `ShortProofs.TuraevViroExtended.existsUnique_isSimpleMorphism`: there is exactly one.
* `ShortProofs.TuraevViroExtended.isExtendedTheory_of_simpleValues`: the criterion.
-/

open CategoryTheory Bicategory MonoidalCategory BordismB TensorCat TuraevViro
open Supplements (circleProduct)
open BordismPresentation BordismPresentation.Model

universe v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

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
  {J : Type} (z : J → DrinfeldCenter C)

variable (D) in
/-- Through `Φ` and `Φ'`, given at the colours `z`, the state sums of the class `η` between `T` and
`T'` are composition with `t`. -/
def IsSimpleMorphism {n : ℕ}
    {f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
    {T : SurfaceTriangulation false f (markedPoint n)}
    {T' : SurfaceTriangulation false f' (markedPoint n)}
    (Φ : ∀ l : Fin n → J,
      ((circleProduct Z n).obj (fun j => e.functor.obj ((z (l j))ᘁ)) ⟶ surfaceObject Z f) ≃ₗ[k]
        LinearMap.range (T.closure.projector k (fun j => (z (l j) : Center C)) ⟨r.1, r.2.1⟩))
    (Φ' : ∀ l : Fin n → J,
      ((circleProduct Z n).obj (fun j => e.functor.obj ((z (l j))ᘁ)) ⟶ surfaceObject Z f') ≃ₗ[k]
        LinearMap.range (T'.closure.projector k (fun j => (z (l j) : Center C)) ⟨r.1, r.2.1⟩))
    (η : f ⟶ f') (t : surfaceObject Z f ⟶ surfaceObject Z f') : Prop :=
  ∀ X : TwoBordism f f', TwoBordism.Class.mk X = η →
    ∀ (K : CobordismTriangulation X T T') (l : Fin n → J) x,
      K.value k (fun j => (z (l j) : Center C)) r D (Φ l x).1 = (Φ' l (x ≫ t)).1

/-- **One morphism at simple colours.** -/
theorem existsUnique_isSimpleMorphism (hD₀ : D.1 ≠ 0) {n : ℕ}
    (hsimples : Pieces.IsSimpleFamily k fun l : Fin n → J =>
      (circleProduct Z n).obj fun j => e.functor.obj ((z (l j))ᘁ))
    {f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
    {T : SurfaceTriangulation false f (markedPoint n)}
    {T' : SurfaceTriangulation false f' (markedPoint n)} (hT : T.IsChordFree)
    (hTT' : T.AgreeOnCircles T')
    (Φ : ∀ l : Fin n → J,
      ((circleProduct Z n).obj (fun j => e.functor.obj ((z (l j))ᘁ)) ⟶ surfaceObject Z f) ≃ₗ[k]
        LinearMap.range (T.closure.projector k (fun j => (z (l j) : Center C)) ⟨r.1, r.2.1⟩))
    (Φ' : ∀ l : Fin n → J,
      ((circleProduct Z n).obj (fun j => e.functor.obj ((z (l j))ᘁ)) ⟶ surfaceObject Z f') ≃ₗ[k]
        LinearMap.range (T'.closure.projector k (fun j => (z (l j) : Center C)) ⟨r.1, r.2.1⟩))
    (η : f ⟶ f') : ∃! t, IsSimpleMorphism D z Φ Φ' η t := by
  obtain ⟨X, hX⟩ := exists_mk_eq η
  obtain ⟨K⟩ := nonempty_cobordismTriangulation X hTT' hT.haveNoCommonChord
  let L (l : Fin n → J) := (Φ' l).symm.toLinearMap ∘ₗ
    ShortProofs.TuraevViro.rangeValue k r D K (fun j => (z (l j) : Center C)) ∘ₗ
      (Φ l).toLinearMap
  have hL : ∀ l x, (Φ' l (L l x)).1 = K.value k (fun j => (z (l j) : Center C)) r D (Φ l x).1 :=
    fun l x => congrArg Subtype.val ((Φ' l).apply_symm_apply _)
  obtain ⟨t, ht, htu⟩ := existsUnique_comp_eq hsimples.generates (fun l => (L l).toAddMonoidHom)
    fun l l' φ x => by
      by_cases h : l = l'
      · subst h
        obtain ⟨c, rfl⟩ := hsimples.exists_eq_smul φ
        simp
      · simp [hsimples.eq_zero h φ]
  refine ⟨t, fun X' hX' K' l x => ?_, fun t' ht' => htu t' fun l x => ?_⟩
  · refine Eq.trans ?_ ((congrArg (fun y => (Φ' l y).1) (ht l x)).symm.trans rfl).symm
    refine Eq.trans ?_ (hL l x).symm
    exact congrArg Subtype.val (LinearMap.congr_fun (ShortProofs.TuraevViro.rangeValue_eq_of_mk_eq_mk
      k r D hD₀ (hX'.trans hX.symm) K' K) (Φ l x))
  · exact (Φ' l).injective (Subtype.ext ((hL l x).trans (ht' X hX K l x)))

/-- The images of the operators of the cylinders are finite dimensional. -/
theorem finiteDimensional_range_projector {N : ℕ} {ι : Type} [Fintype ι]
    {K : PreAbstractSimplicialComplex (Fin N)} {P : Set (Fin 3 → Fin N)} {v : ι → Fin N}
    (S : DiscClosure K P v) (Y : ι → Center C) :
    FiniteDimensional k (LinearMap.range (S.projector k Y ⟨r.1, r.2.1⟩)) := by
  classical
  let _ : Fintype (TensorCat.SimpleClass C) :=
    @Fintype.ofFinite _ (TensorCat.SimpleClass.finite_of_isFiniteAbelian k C)
  have : ∀ A B : C, Module.Finite k (A ⟶ B) := IsLocallyFinite.finite_hom (k := k)
  let _ : Fintype K.OrdEdge := @Fintype.ofFinite _ Subtype.finite
  let _ : Fintype K.OrdTriangle := @Fintype.ofFinite _ Subtype.finite
  have := (finite_and_finrank_extendedStateSpace k S.orientation S.base (S.colours Y)).1
  exact inferInstance

/-- The value of a sentence into the word of `n` circles, as a surface bounded by `n` circles. -/
def sentenceSurface {I : BuildInput} (hI : I.IsCircleInput) (n : ℕ)
    (s : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ .unit (Surfaces.circlesWord n)) :
    (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n :=
  cast (congrArg (fun X => (BordismBicat 1).monoidal.tensorUnit.unit ⟶ X) (evalWord_circlesWord n))
    ((modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).sentence s)

/-- It is the value of the sentence. -/
theorem sentenceSurface_heq {I : BuildInput} (hI : I.IsCircleInput) (n : ℕ)
    (s : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ .unit (Surfaces.circlesWord n)) :
    sentenceSurface hI n s ≍ (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).sentence s :=
  cast_heq _ _

/-- Natural values for every sentence, carried to the values of the homomorphism by automorphisms,
make it the extended theory. -/
theorem isExtendedTheory_of_sentenceClassValues [e.functor.Additive] [e.functor.Linear k]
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
    (Ψ : ∀ n s, ChordFreeSpaces r e (sentenceSurface hI n s))
    (hnat : ∀ n s, (Ψ n s).IsNatural)
    (τ : ∀ n s s', (sentenceSurface hI n s ⟶ sentenceSurface hI n s') →
      (surfaceObject Z (sentenceSurface hI n s) ⟶ surfaceObject Z (sentenceSurface hI n s')))
    (hcl : ∀ n s s' η, IsClassMorphism r e D (Ψ n s) (Ψ n s') η (τ n s s' η))
    (c : ∀ n s,
      surfaceObject Z (sentenceSurface hI n s) ≅ surfaceObject Z (sentenceSurface hI n s))
    (hc : ∀ n s s' η, cobordismValue Z η ≫ (c n s').hom = (c n s).hom ≫ τ n s s' η) :
    IsExtendedTheory Z C r D := by
  let Ψc (n : ℕ) (s) : ChordFreeSpaces r e (sentenceSurface hI n s) := fun T hT Y =>
    (Linear.homCongr k (Iso.refl _) (c n s)).trans (Ψ n s T hT Y)
  have hcnat : ∀ n s, (Ψc n s).IsNatural := fun n s T hT Y Y' g x => by
    simp only [Ψc, LinearEquiv.trans_apply, Linear.homCongr_apply, Iso.refl_inv, Category.id_comp,
      Category.assoc]
    exact hnat n s T hT Y Y' g (x ≫ (c n s).hom)
  have hccl : ∀ n s s' η, IsClassMorphism r e D (Ψc n s) (Ψc n s') η (cobordismValue Z η) :=
    fun n s s' η T hT T' hT' X hX K Y x => by
      simp only [Ψc, LinearEquiv.trans_apply, Linear.homCongr_apply, Iso.refl_inv,
        Category.id_comp, Category.assoc, hc n s s' η]
      exact (hcl n s s' η T hT T' hT' X hX K Y _).trans (by rw [Category.assoc])
  have hs : ∀ {n : ℕ} {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      (hf : IsSentenceValue hI n f), f = sentenceSurface hI n hf.choose := fun hf =>
    eq_of_heq (hf.choose_spec.trans (sentenceSurface_heq hI _ _).symm)
  have key : ∀ (n : ℕ) (f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n) s
      (q : f = sentenceSurface hI n s), (q.symm ▸ Ψc n s : ChordFreeSpaces r e f).IsNatural := by
    rintro n f s rfl
    exact hcnat n s
  have key' : ∀ (n : ℕ) (f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n)
      s s' (q : f = sentenceSurface hI n s) (q' : f' = sentenceSurface hI n s') (η : f ⟶ f'),
      IsClassMorphism r e D (q.symm ▸ Ψc n s : ChordFreeSpaces r e f)
        (q'.symm ▸ Ψc n s' : ChordFreeSpaces r e f') η (cobordismValue Z η) := by
    rintro n f f' s s' rfl rfl η
    exact hccl n s s' η
  clear_value Ψc
  let Φ' {n : ℕ} {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      (hf : IsSentenceValue hI n f) : ChordFreeSpaces r e f := (hs hf).symm ▸ Ψc n hf.choose
  have hΦ' : ∀ {n : ℕ} {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      (hf : IsSentenceValue hI n f), (Φ' hf).IsNatural :=
    fun {n f} hf => key n f hf.choose (hs hf)
  have hΦc : ∀ {n : ℕ}
      {f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      (hf : IsSentenceValue hI n f) (hf' : IsSentenceValue hI n f') (η : f ⟶ f'),
      IsClassMorphism r e D (Φ' hf) (Φ' hf') η (cobordismValue Z η) :=
    fun {n f f'} hf hf' η => key' n f f' hf.choose hf'.choose (hs hf) (hs hf') η
  clear_value Φ'
  exact isExtendedTheory_of_sentenceValues hI hD₀ hcircle hproj hcylinder Φ' hΦ' hΦc

/-- **The criterion at simple colours.** -/
theorem isExtendedTheory_of_simpleValues [e.functor.Additive] [e.functor.Linear k] [DecidableEq J]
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
    (hsimples : ∀ n, Pieces.IsSimpleFamily k fun l : Fin n → J =>
      (circleProduct Z n).obj fun j => e.functor.obj ((z (l j))ᘁ))
    (T : ∀ n s, SurfaceTriangulation false (sentenceSurface hI n s) (markedPoint n))
    (hT : ∀ n s, (T n s).IsChordFree) (hTT : ∀ n s s', (T n s).AgreeOnCircles (T n s'))
    (hsys : ∀ n s (U : SurfaceTriangulation false (sentenceSurface hI n s) (markedPoint n)),
      U.IsChordFree → ∃ A : InsertionSystem r D Z (𝟙 (TuraevViro.circles n)) e
        (sentenceSurface hI n) (T n) (fun (l : Fin n → J) j => z (l j)),
        ∀ s', (A.surface s').AgreeOnCircles U)
    (Φ : ∀ n s (l : Fin n → J),
      ((circleProduct Z n).obj (fun j => e.functor.obj ((z (l j))ᘁ)) ⟶
          surfaceObject Z (sentenceSurface hI n s)) ≃ₗ[k]
        LinearMap.range ((T n s).closure.projector k (fun j => (z (l j) : Center C))
          ⟨r.1, r.2.1⟩))
    (hcoh : ∀ n s s' (p : Paragraph anomalyFreeModularPresentation.{0}.gen₂ s s'), p.IsCoherence →
      ∀ η : sentenceSurface hI n s ⟶ sentenceSurface hI n s',
        η ≍ (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).paragraph p →
        IsSimpleMorphism D z (Φ n s) (Φ n s') η (cobordismValue Z η))
    (hwhisker : ∀ m n (h : BinarySentence anomalyFreeModularPresentation.{0}.gen₁
        (Surfaces.circlesWord m) (Surfaces.circlesWord n))
      (h₀ : TuraevViro.circles m ⟶ TuraevViro.circles n),
      h₀ ≍ (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).sentence h →
      ∀ s s' (q : sentenceSurface hI n (h.comp s) = sentenceSurface hI m s ≫ h₀)
        (q' : sentenceSurface hI n (h.comp s') = sentenceSurface hI m s' ≫ h₀)
        (η : sentenceSurface hI m s ⟶ sentenceSurface hI m s') t,
        IsSimpleMorphism D z (Φ m s) (Φ m s') η t →
          IsSimpleMorphism D z (Φ n (h.comp s)) (Φ n (h.comp s'))
            (eqToHom q ≫ η ▷ h₀ ≫ eqToHom q'.symm)
            (cobordismValue Z (eqToHom q) ≫ (whiskerObjectIso Z h₀ _).hom ≫
              (middleMap Z h₀).functor.map t ≫ (whiskerObjectIso Z h₀ _).inv ≫
                cobordismValue Z (eqToHom q'.symm)))
    (hgen : ∀ {a b : FreeMonoidalCategory anomalyFreeModularPresentation.{0}.gen₀}
      {f f' : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ a b}
      (x : anomalyFreeModularPresentation.{0}.gen₂ f f'), IsCylinderCell x →
      ∀ n (K : Context anomalyFreeModularPresentation.{0}.gen₁ .unit (Surfaces.circlesWord n) a b)
        (η : sentenceSurface hI n (K.plug f) ⟶ sentenceSurface hI n (K.plug f')),
        η ≍ (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).paragraph
          (K.paragraph (Paragraph.ofGen x)) →
        IsSimpleMorphism D z (Φ n _) (Φ n _) η (cobordismValue Z η)) :
    IsExtendedTheory Z C r D := by
  have hfree : ∀ {n : ℕ} {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      (T : SurfaceTriangulation false f (markedPoint n))
      (f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n),
      ∃ T' : SurfaceTriangulation false f' (markedPoint n), T'.IsChordFree ∧ T.AgreeOnCircles T' :=
    fun T _ => Surfaces.exists_agreeOnCircles T
  have uni : ∀ n s s' (η : sentenceSurface hI n s ⟶ sentenceSurface hI n s'),
      ∃! t, IsSimpleMorphism D z (Φ n s) (Φ n s') η t := fun n s s' η =>
    existsUnique_isSimpleMorphism z hD₀ (hsimples n) (hT n s) (hTT n s s') (Φ n s) (Φ n s') η
  choose τ hτ hτu using uni
  choose Ψ hΨnat hΨ using fun n => exists_patternValues r D e hD₀
    (fun W => nonempty_cobordismTriangulation W) (fun T f' => hfree T f')
    (fun h h' h'' => map_eq_comp_of_class_comp hD₀ h h' h'') (fun K Y => hproj K Y)
    (fun {_ _} h {_} K Y => projector_comp_map_of_identityClass hD₀ hcylinder h K Y)
    (fun hT₁ hagree Y => nonempty_range_equiv_of_agreeOnCircles r D hD₀
      (fun W => nonempty_cobordismTriangulation W)
      (fun h h' h'' => map_eq_comp_of_class_comp hD₀ h h' h'') hproj
      (fun {_ _ _} h {_} K Y => projector_comp_map_of_identityClass hD₀ hcylinder h K Y)
      hT₁ hagree Y)
    (fun {_ T} Y _ => finiteDimensional_range_projector T.closure Y) (sentenceSurface hI n) (T n)
    (hT n) (hTT n) (fun (l : Fin n → J) j => z (l j)) (hsimples n) (hsys n) (Φ n)
  have hcl : ∀ n s s' η, IsClassMorphism r e D (Ψ n s) (Ψ n s') η (τ n s s' η) :=
    fun n s s' η => hΨ n s s' η _ (hτ n s s' η)
  obtain ⟨c, hc⟩ := exists_sentence_correction Z hI
    (hcircle _ (Classification.isCirclePseudomonoid_circlePseudomonoid hI))
    (exists_eq_smul_id_center C) evalWord_circlesWord (F := sentenceSurface hI)
    (sentenceSurface_heq hI) (τ := τ)
    (fun n s s' s'' η θ => by
      obtain ⟨T₁⟩ := Surfaces.nonempty_surfaceTriangulation (sentenceSurface hI n s)
      exact IsClassMorphism.eq hD₀ (fun W => nonempty_cobordismTriangulation W) hfree
        (fun h h' h'' => map_eq_comp_of_class_comp hD₀ h h' h'') hproj
        (fun {_ _ _} h {_} K Y => projector_comp_map_of_identityClass hD₀ hcylinder h K Y) T₁
        (hΨnat n s) (hΨnat n s'') (hcl n s s'' (η ≫ θ))
        (IsClassMorphism.comp hD₀ (fun W => nonempty_cobordismTriangulation W)
          (fun K => K.agreeOnCircles) hfree
          (fun h h' h'' => map_eq_comp_of_class_comp hD₀ h h' h'') hproj (hcl n s s' η)
          (hcl n s' s'' θ)))
    (fun n s s' p hp η hη => (hτu n s s' η _ (hcoh n s s' p hp η hη)).symm)
    (fun m n h h₀ hh s s' q q' η =>
      (hτu n _ _ _ _ (hwhisker m n h h₀ hh s s' q q' η _ (hτ m s s' η))).symm)
    (fun x hx n K η hη => (hτu n _ _ η _ (hgen x hx n K η hη)).symm)
  exact isExtendedTheory_of_sentenceClassValues hI hD₀ hcircle hproj hcylinder Ψ hΨnat τ hcl c hc

end ShortProofs.TuraevViroExtended

end
