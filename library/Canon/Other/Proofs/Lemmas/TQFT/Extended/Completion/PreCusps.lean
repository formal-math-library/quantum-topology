import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EndUnit.Shuffle
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.FromGenerators
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.PastingInverse
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Completion.Precoherent
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.Generated

/-!
# Cusps in the presentation of precoherent data

The generators form precoherent data in the bicategory they present. Its cusps are invertible, so
isomorphisms of sentences pasted from coherence cells and cusps in the oriented presentation exist
here as well.

## Main definitions

* `Bord2.Oriented.Pre.cusps`, `Bord2.Oriented.Pre.data`.
* `Bord2.Oriented.Pre.CuspCoherence`: pastings between powers of the circle are shuffles.

## Main results

* `Bord2.Oriented.Pre.exists_iso_of_presented`: pasted isomorphisms carry over.
-/

namespace Canon.Bord2.Oriented.Pre

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free SymmetricMonoidalBicategory

/-- The bicategory presented by the generators and the relations of precoherent data. -/
abbrev PreFree : Type := prePresentation.Free

/-- The cusps as a class of generators. -/
abbrev cusps : GeneratorClass prePresentation := IsCusp

/-- The positive point. -/
abbrev posPt : PreFree := ⟨plusWord⟩

/-- The negative point. -/
abbrev negPt : PreFree := ⟨minusWord⟩

/-- The pair of points. -/
abbrev pair : PreFree := ⟨.tensor plusWord minusWord⟩

/-- The evaluation. -/
abbrev evHom : pair ⟶ unit := Free.ofHom (P := prePresentation) Elbow.ev

/-- The coevaluation. -/
abbrev coevHom : (unit : PreFree) ⟶ pair := Free.ofHom (P := prePresentation) Elbow.coev

/-- The circle. -/
abbrev circle : (unit : PreFree) ⟶ unit := coevHom ≫ evHom

/-- A generator as a 2-morphism. -/
abbrev genCell {x y : PreFree} {f g : x ⟶ y} (η : Cell f g) : f ⟶ g :=
  Free.ofHom₂ (P := prePresentation) η

/-- The generators as cell data. -/
abbrev data : CellData PreFree where
  plus := posPt
  minus := negPt
  ev := evHom
  coev := coevHom
  saddle := ⟨genCell .saddle, genCell .saddle'⟩
  cup := genCell .circleBirth
  cap := genCell .circleDeath
  cuspPlus := ⟨genCell .cuspPlusDeath, genCell .cuspPlusBirth⟩
  cuspMinus := ⟨genCell .cuspMinusDeath, genCell .cuspMinusBirth⟩

/-- The relations hold between the cells read in the presented bicategory. -/
theorem pre_eq {x y : Gen} {f g : x ⟶ y} {η θ : f ⟶ g} (h : PreRelation η θ) :
    toPresented (R := fun η θ => PreRelation η θ) η = toPresented θ :=
  toPresented_eq h

/-- The generators are precoherent. -/
theorem isPrecoherent_data : data.IsPrecoherent where
  cupSaddle := pre_eq (.morse .cupSaddle)
  cupSaddleEv := pre_eq (.morse .cupSaddleEv)
  saddleCap := pre_eq (.morse .saddleCap)
  saddleCapEv := pre_eq (.morse .saddleCapEv)
  swallowtail := pre_eq .swallowtail
  swallowtailRev := pre_eq .swallowtailRev
  cuspFlipPlus := pre_eq .cuspFlip
  cuspPlus_hom_inv := pre_eq .cuspInversionPlus
  cuspPlus_inv_hom := pre_eq .cuspInversionPlus'
  cuspMinus_hom_inv := pre_eq .cuspInversionMinus
  cuspMinus_inv_hom := pre_eq .cuspInversionMinus'

/-- A cusp has an inverse cusp. -/
theorem exists_isPastingIso_cusp {a b : PreFree} {f g : a ⟶ b}
    {η : prePresentation.Hom₂ f g} (h : cusps η) :
    ∃ i : f ≅ g, i.hom = Free.ofHom₂ η ∧ IsPastingIso cusps i := by
  obtain ⟨v⟩ := a
  obtain ⟨w⟩ := b
  cases h with
  | plusDeath =>
    exact ⟨⟨_, genCell .cuspPlusBirth, isPrecoherent_data.cuspPlus_hom_inv,
      isPrecoherent_data.cuspPlus_inv_hom⟩, rfl, .of .plusDeath, .of .plusBirth⟩
  | plusBirth =>
    exact ⟨⟨_, genCell .cuspPlusDeath, isPrecoherent_data.cuspPlus_inv_hom,
      isPrecoherent_data.cuspPlus_hom_inv⟩, rfl, .of .plusBirth, .of .plusDeath⟩
  | minusDeath =>
    exact ⟨⟨_, genCell .cuspMinusBirth, isPrecoherent_data.cuspMinus_hom_inv,
      isPrecoherent_data.cuspMinus_inv_hom⟩, rfl, .of .minusDeath, .of .minusBirth⟩
  | minusBirth =>
    exact ⟨⟨_, genCell .cuspMinusDeath, isPrecoherent_data.cuspMinus_inv_hom,
      isPrecoherent_data.cuspMinus_hom_inv⟩, rfl, .of .minusBirth, .of .minusDeath⟩

/-- Pastings of coherence cells and cusps are pasted isomorphisms. -/
theorem exists_iso_eq {a b : PreFree} {f g : a ⟶ b} {η : f ⟶ g} (h : IsPastingOf cusps η) :
    ∃ i : f ≅ g, i.hom = η ∧ IsPastingIso cusps i :=
  h.exists_iso exists_isPastingIso_cusp

/-- A sentence of the oriented presentation, read here. -/
abbrev read {a b : presentation.Free} (f : a ⟶ b) : (⟨a.word⟩ : PreFree) ⟶ ⟨b.word⟩ := f

/-- A pasting in the oriented presentation gives one here, between the same sentences. -/
theorem exists_iso_of_presented {a b : presentation.Free} {f g : a ⟶ b} {η : f ⟶ g}
    (h : IsPastingOf Oriented.cusps η) :
    ∃ i : read f ≅ read g, IsPastingIso cusps i := by
  induction h with
  | of h =>
    obtain ⟨i, -, hi⟩ := exists_isPastingIso_cusp (a := ⟨_⟩) (b := ⟨_⟩) h
    exact ⟨i, hi⟩
  | @coh a b f g c =>
    exact ⟨cohIso (P := prePresentation) (a := ⟨a.word⟩) (b := ⟨b.word⟩) c,
      isPastingIso_cohIso (P := prePresentation) (a := ⟨a.word⟩) (b := ⟨b.word⟩) c⟩
  | @cohInv a b f g c =>
    exact ⟨(cohIso (P := prePresentation) (a := ⟨a.word⟩) (b := ⟨b.word⟩) c).symm,
      (isPastingIso_cohIso (P := prePresentation) (a := ⟨a.word⟩) (b := ⟨b.word⟩) c).symm⟩
  | id f => exact ⟨Iso.refl _, .refl _⟩
  | comp _ _ ihη ihθ =>
    obtain ⟨i, hi⟩ := ihη
    obtain ⟨j, hj⟩ := ihθ
    exact ⟨i ≪≫ j, hi.trans hj⟩
  | whiskerLeft k _ ih =>
    obtain ⟨i, hi⟩ := ih
    exact ⟨whiskerLeftIso (read k) i, hi.whiskerLeft (read k)⟩
  | whiskerRight _ k ih =>
    obtain ⟨i, hi⟩ := ih
    exact ⟨whiskerRightIso i (read k), hi.whiskerRight (read k)⟩
  | tensor _ _ ihη ihθ =>
    obtain ⟨i, hi⟩ := ihη
    obtain ⟨j, hj⟩ := ihθ
    exact ⟨tensorIso i j, hi.tensor hj⟩

/-- Sentences with equal classes among cusps in the oriented presentation are isomorphic by
pastings here. -/
theorem exists_iso_of_classOf {a b : presentation.Free} {f g : a ⟶ b}
    (h : classOf Oriented.cusps f = classOf Oriented.cusps g) :
    ∃ i : read f ≅ read g, IsPastingIso cusps i :=
  let ⟨_, hi⟩ := exists_isPastingIso_of_cls h
  exists_iso_of_presented hi.hom

/-- A closed sentence is a power of the circle, by pastings. -/
theorem exists_iso_endoPow (z : (unit : PreFree) ⟶ unit) :
    ∃ (n : ℕ) (i : z ≅ endoPow circle n), IsPastingIso cusps i := by
  obtain ⟨n, _, hi⟩ := Oriented.exists_isPastingIso_endoPow z
  obtain ⟨i, hi⟩ := exists_iso_of_presented hi.hom
  have e : ∀ n, read (endoPow (Oriented.coevHom ≫ Oriented.evHom) n) = endoPow circle n :=
      fun n => by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (Sentence.comp · (.comp coevSentence evSentence)) ih
  exact ⟨n, i ≪≫ eqToIso (e n), hi.trans (by
    generalize e n = h
    revert h
    generalize endoPow circle n = z'
    rintro rfl
    exact .refl _)⟩

/-- Pastings of coherence cells and cusps between powers of the circle are shuffles. -/
abbrev CuspCoherence : Prop :=
  ∀ {a b : ℕ} (θ : endoPow circle a ⟶ endoPow circle b), IsPastingOf cusps θ →
    ∃ (e : a = b) (σ : endoPow circle a ≅ endoPow circle a),
      IsShuffle circle σ ∧ θ = σ.hom ≫ eqToHom (congrArg (endoPow circle) e)

end Canon.Bord2.Oriented.Pre
