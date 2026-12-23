/-
The morphism of a class over all chord-free triangulations, and the criterion for the extended
theory.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Induction
import Canon.TuraevViro.ExtendedTheory.Proofs.Sentences.StateSumMorphism

/-!
# The morphism of a class over all chord-free triangulations

Let natural isomorphisms be given from the spaces of a homomorphism at some surfaces to the images
of the operators of the cylinders of their chord-free triangulations.  When the state sums of a
class between two of them are composition with one morphism for all these triangulations, this
morphism is unique and composes.  When it is the value of the homomorphism for every class between
surfaces that meet every isomorphism class, the homomorphism is the extended Turaev–Viro theory.

## Main definitions

* `ShortProofs.TuraevViroExtended.IsClassMorphism`: the state sums of a class between all chord-free
  triangulations are composition with a morphism.

## Main results

* `ShortProofs.TuraevViroExtended.IsClassMorphism.comp`: it is kept by composition.
* `ShortProofs.TuraevViroExtended.IsClassMorphism.eq`: there is at most one.
* `ShortProofs.TuraevViroExtended.hasStateSumValue_of_isClassMorphism`: the equation on all
  triangulations from that on the chord-free ones.
* `ShortProofs.TuraevViroExtended.isExtendedTheory_of_classValues`: the criterion.
-/

open CategoryTheory Bicategory MonoidalCategory BordismB TensorCat TuraevViro
open Supplements (circleProduct)
open scoped CategoryTheory.Prod

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {k : Type w} [Field k] [IsAlgClosed k]
  {V : FinSemisimpleLinCat.DeligneSymMonBicat.{w, v, max u v} k}
  {Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

section

variable (r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
  (e : DrinfeldCenter C ≌ (V.imageObj Z TuraevViro.circleObj).carrier)

/-- Natural isomorphisms for the chord-free triangulations of one surface. -/
abbrev ChordFreeSpaces {n : ℕ}
    (f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n) :=
  ∀ T : SurfaceTriangulation false f (markedPoint n), T.IsChordFree →
    ∀ Y : Fin n → DrinfeldCenter C,
      ((circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶ surfaceObject Z f) ≃ₗ[k]
        LinearMap.range (T.closure.projector k (fun j => (Y j : Center C)) ⟨r.1, r.2.1⟩)

/-- Naturality of the isomorphisms in the colours. -/
def ChordFreeSpaces.IsNatural {n : ℕ}
    {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
    (Φ : ChordFreeSpaces r e f) : Prop :=
  ∀ T hT (Y Y' : Fin n → DrinfeldCenter C) (g : ∀ j, Y j ⟶ Y' j) x,
    (Φ T hT Y' ((circleProduct Z n).map (fun j => e.functor.map ((g j)ᘁ)) ≫ x)).1 =
      T.closure.colourMap k (fun j => g j) (Φ T hT Y x).1

variable (D : {D : k // TensorCat.IsGlobalDimension k C D})

/-- Through `Φ` and `Φ'` the state sums of the class `η` between all chord-free triangulations
are composition with `t`. -/
def IsClassMorphism {n : ℕ}
    {f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
    (Φ : ChordFreeSpaces r e f) (Φ' : ChordFreeSpaces r e f')
    (η : f ⟶ f') (t : surfaceObject Z f ⟶ surfaceObject Z f') : Prop :=
  ∀ T hT T' hT', IsStateSumMorphism r D e (Φ T hT) (Φ' T' hT') η t

end

variable {r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}}
  {D : {D : k // TensorCat.IsGlobalDimension k C D}}
  {e : DrinfeldCenter C ≌ (V.imageObj Z TuraevViro.circleObj).carrier}
  (hD₀ : D.1 ≠ 0)
  (hexists : ∀ {n : ℕ} {f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
    (W : TwoBordism f f') {T : SurfaceTriangulation false f (markedPoint n)}
    {T' : SurfaceTriangulation false f' (markedPoint n)},
    T.AgreeOnCircles T' → T.HaveNoCommonChord T' → Nonempty (CobordismTriangulation W T T'))
  (hagree : ∀ {n : ℕ} {f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
    {W : TwoBordism f f'} {T : SurfaceTriangulation false f (markedPoint n)}
    {T' : SurfaceTriangulation false f' (markedPoint n)},
    CobordismTriangulation W T T' → T.AgreeOnCircles T')
  (hfree : ∀ {n : ℕ} {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
    (T : SurfaceTriangulation false f (markedPoint n))
    (f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n),
    ∃ T' : SurfaceTriangulation false f' (markedPoint n),
      T'.IsChordFree ∧ T.AgreeOnCircles T')
  (hcomp : ∀ {n : ℕ}
    {f f' f'' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
    {η : f ⟶ f'} {η' : f' ⟶ f''}
    {W : TwoBordism f f'} {W' : TwoBordism f' f''} {W'' : TwoBordism f f''},
    TwoBordism.Class.mk W = η → TwoBordism.Class.mk W' = η' →
    TwoBordism.Class.mk W'' = η ≫ η' →
    ∀ {T : SurfaceTriangulation false f (markedPoint n)}
      {T' : SurfaceTriangulation false f' (markedPoint n)}
      {T'' : SurfaceTriangulation false f'' (markedPoint n)}
      (K : CobordismTriangulation W T T') (K' : CobordismTriangulation W' T' T'')
      (K'' : CobordismTriangulation W'' T T'') (Y : Fin n → Center C),
      K''.relative.map k Y r D = K'.relative.map k Y r D ∘ₗ K.relative.map k Y r D)
  (hproj : ∀ {n : ℕ}
    {f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
    {W : TwoBordism f f'} {T : SurfaceTriangulation false f (markedPoint n)}
    {T' : SurfaceTriangulation false f' (markedPoint n)}
    (K : CobordismTriangulation W T T') (Y : Fin n → Center C),
    T'.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K.relative.map k Y r D =
      K.relative.map k Y r D ∘ₗ T.closure.projector k Y ⟨r.1, r.2.1⟩)

include hD₀ hexists hagree hfree hcomp hproj

/-- **Composition.** -/
theorem IsClassMorphism.comp {n : ℕ}
    {f f' f'' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
    {Φ : ChordFreeSpaces r e f} {Φ' : ChordFreeSpaces r e f'} {Φ'' : ChordFreeSpaces r e f''}
    {η : f ⟶ f'} {θ : f' ⟶ f''} {t : surfaceObject Z f ⟶ surfaceObject Z f'}
    {s : surfaceObject Z f' ⟶ surfaceObject Z f''} (ht : IsClassMorphism r e D Φ Φ' η t)
    (hs : IsClassMorphism r e D Φ' Φ'' θ s) :
    IsClassMorphism r e D Φ Φ'' (η ≫ θ) (t ≫ s) := by
  intro T hT T'' hT'' X'' hX'' K'' Y x
  obtain ⟨T', hT', hTT'⟩ := hfree T f'
  refine IsStateSumMorphism.comp r D (fun X'' hX'' K'' Y => ?_) (ht T hT T' hT')
    (hs T' hT' T'' hT'') X'' hX'' K'' Y x
  obtain ⟨X, hX⟩ := Quot.exists_rep (η : f ⟶ f')
  obtain ⟨X', hX'⟩ := Quot.exists_rep (θ : f' ⟶ f'')
  obtain ⟨K⟩ := hexists X hTT' hT.haveNoCommonChord
  obtain ⟨K'⟩ := hexists X' (hTT'.symm.trans (hagree K'')) hT'.haveNoCommonChord
  exact ⟨X, X', hX, hX', K, K', fun a _ =>
    (value_value r D hD₀ (hproj K' _) (hcomp hX hX' hX'' K K' K'' _) a).symm⟩

/-- **The equation on all triangulations.**  Let the natural family `Ψ` agree with `Φ` and `Φ'` on
chord-free triangulations and have the equation for identity classes.  Then a class whose
morphism is the value of the homomorphism has the equation. -/
theorem hasStateSumValue_of_isClassMorphism {Ψ : SurfaceSpaces Z r e}
    (hone : ∀ (n : ℕ) (f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n),
      HasStateSumValue D Ψ (𝟙 f))
    {n : ℕ} {f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
    {Φ : ChordFreeSpaces r e f} {Φ' : ChordFreeSpaces r e f'} {η : f ⟶ f'}
    (hΦ : ∀ T hT Y, Ψ n f T Y = Φ T hT Y) (hΦ' : ∀ T hT Y, Ψ n f' T Y = Φ' T hT Y)
    (h : IsClassMorphism r e D Φ Φ' η (cobordismValue Z η)) :
    HasStateSumValue D Ψ η := by
  intro X hX T T' K Y x
  obtain ⟨T₀, hT₀, hTT₀⟩ := hfree T f
  obtain ⟨T₀', hT₀', hTT₀'⟩ := hfree T f'
  obtain ⟨E, hE⟩ := Quot.exists_rep (𝟙 f : f ⟶ f)
  obtain ⟨E', hE'⟩ := Quot.exists_rep (𝟙 f' : f' ⟶ f')
  obtain ⟨L⟩ := hexists E hTT₀.symm hT₀.haveNoCommonChord
  obtain ⟨L'⟩ := hexists E' (hTT₀'.symm.trans (hagree K)) hT₀'.haveNoCommonChord
  obtain ⟨M⟩ := hexists X (hTT₀.symm.trans hTT₀') hT₀.haveNoCommonChord
  obtain ⟨N⟩ := hexists X (hTT₀.symm.trans (hagree K)) hT₀.haveNoCommonChord
  have h₁ := hcomp hE hX (hX.trans (Category.id_comp η).symm) L K N (fun j => (Y j : Center C))
  have h₂ := hcomp hX hE' (hX.trans (Category.comp_id η).symm) M L' N (fun j => (Y j : Center C))
  have hL := hone n f E hE T₀ T L Y x
  rw [cobordismValue_id, Category.comp_id] at hL
  have hL' := hone n f' E' hE' T₀' T' L' Y (x ≫ cobordismValue Z η)
  rw [cobordismValue_id, Category.comp_id] at hL'
  refine (congrArg (K.value k _ r D) hL.symm).trans ?_
  refine (value_value r D hD₀ (hproj K _) h₁ _).trans ?_
  refine Eq.trans ?_ hL'
  refine (value_value r D hD₀ (hproj L' _) h₂ _).symm.trans (congrArg (L'.value k _ r D) ?_)
  rw [hΦ T₀ hT₀ Y, hΦ' T₀' hT₀' Y]
  exact h T₀ hT₀ T₀' hT₀' X hX M Y x

variable (hid : ∀ {n : ℕ} {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
    {W : TwoBordism f f}, TwoBordism.Class.mk W = 𝟙 f →
    ∀ {T : SurfaceTriangulation false f (markedPoint n)} (K : CobordismTriangulation W T T)
      (Y : Fin n → Center C),
      T.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K.relative.map k Y r D =
        T.closure.projector k Y ⟨r.1, r.2.1⟩)

include hid

omit hagree in
/-- **Uniqueness.** -/
theorem IsClassMorphism.eq {n : ℕ}
    {f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
    (T₁ : SurfaceTriangulation false f (markedPoint n))
    {Φ : ChordFreeSpaces r e f} {Φ' : ChordFreeSpaces r e f'} (hΦ : Φ.IsNatural)
    (hΦ' : Φ'.IsNatural) {η : f ⟶ f'} {t t' : surfaceObject Z f ⟶ surfaceObject Z f'}
    (ht : IsClassMorphism r e D Φ Φ' η t) (ht' : IsClassMorphism r e D Φ Φ' η t') : t = t' := by
  obtain ⟨T, hT, -⟩ := hfree T₁ f
  obtain ⟨T', hT', hTT'⟩ := hfree T f'
  exact (existsUnique_isStateSumMorphism r D hD₀ hexists hproj
    (fun h₀ h h' K₀ K K' Y => hcomp h₀ h (h'.trans (Category.id_comp _).symm) K₀ K K' Y)
    (fun h K Y => hid h K Y) hT hTT' (hΦ T hT) (hΦ' T' hT') η).unique
    (ht T hT T' hT') (ht' T hT T' hT')

/-- **The criterion.**  Let `Base` meet every isomorphism class of surfaces and let natural
isomorphisms be given for the chord-free triangulations of its surfaces through which the morphism
of every class between them is the value of the homomorphism.  Then the homomorphism is the
extended Turaev–Viro theory, once state sums compose and agree in rank. -/
theorem isExtendedTheory_of_classValues [e.functor.Additive] [e.functor.Linear k]
    (hcircle : ∀ P : BalancedPseudomonoid (BordismBicat 1),
      (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P →
        V.IsBalancedCategoryOfImage Z P (DrinfeldCenter C)
          (pivotalTwist (C := DrinfeldCenter C) PivotalCategoryB.pivotalIso
            PivotalCategoryB.pivotalIso_naturality))
    (hP : ∃ P : BalancedPseudomonoid (BordismBicat 1),
      (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P)
    (hrank : ∀ {n : ℕ} {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      {T₁ T : SurfaceTriangulation false f (markedPoint n)},
      T₁.IsChordFree → T₁.AgreeOnCircles T → ∀ Y : Fin n → Center C, Nonempty
        (LinearMap.range (T₁.closure.projector k Y ⟨r.1, r.2.1⟩) ≃ₗ[k]
          LinearMap.range (T.closure.projector k Y ⟨r.1, r.2.1⟩)))
    (Base : ∀ {n : ℕ}, ((BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n) → Prop)
    (hBase : ∀ {n : ℕ} (f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n),
      ∃ f₀, Base f₀ ∧ Nonempty (f₀ ≅ f))
    (Φ : ∀ {n : ℕ} {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n},
      Base f → ChordFreeSpaces r e f)
    (hnat : ∀ {n : ℕ} {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      (hf : Base f), (Φ hf).IsNatural)
    (hvalue : ∀ {n : ℕ} {f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      (hf : Base f) (hf' : Base f') (η : f ⟶ f'),
      IsClassMorphism r e D (Φ hf) (Φ hf') η (cobordismValue Z η)) :
    IsExtendedTheory Z C r D := by
  obtain ⟨Ψ, hΨnat, hΨext, hiso⟩ := exists_surfaceSpaces_of_base r D hD₀ hexists hagree hfree
    hcomp hproj hid hrank Base hBase (fun T => T.IsChordFree) (fun h => h)
    (fun _ T => (hfree T _).imp fun _ h => ⟨h.1, h.2.symm⟩)
    (fun {_ _} hf {T} hT Y => Φ hf T hT Y) (fun {_ _} hf {T} hT => hnat hf T hT)
    (fun {n f W} hW hf {T T'} hT hT' K Y x =>
      (hvalue hf hf (𝟙 f) T hT T' hT' W hW K Y x).trans
        (by rw [cobordismValue_id, Category.comp_id]))
  refine isExtendedTheory_of_hasStateSumValue D Ψ hcircle hP hΨnat fun n f f' η => ?_
  have hone : ∀ (n : ℕ)
      (f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n),
      HasStateSumValue D Ψ (𝟙 f) := fun n f => by
    obtain ⟨f₀, -, i, hi, hi'⟩ := hiso f
    exact i.inv_hom_id ▸ hasStateSumValue_comp_of_chordFree r D Ψ hD₀ hexists hagree hfree
      (fun h h' h'' => hcomp h h' h'') hproj hi' hi
  obtain ⟨f₀, hf₀, i, hi, hi'⟩ := hiso f
  obtain ⟨f₀', hf₀', i', hi₀, -⟩ := hiso f'
  have he : η = i.inv ≫ (i.hom ≫ η ≫ i'.inv) ≫ i'.hom := by simp
  rw [he]
  refine hasStateSumValue_comp_of_chordFree r D Ψ hD₀ hexists hagree hfree
    (fun h h' h'' => hcomp h h' h'') hproj hi'
    (hasStateSumValue_comp_of_chordFree r D Ψ hD₀ hexists hagree hfree
      (fun h h' h'' => hcomp h h' h'') hproj ?_ hi₀)
  exact hasStateSumValue_of_isClassMorphism hD₀ hexists hagree hfree hcomp hproj hone
    (fun T hT Y => hΨext hf₀ hT Y) (fun T hT Y => hΨext hf₀' hT Y) (hvalue hf₀ hf₀' _)

end ShortProofs.TuraevViroExtended

end
