/-
Whiskerings keep invertible pointings and unit pointings.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.FoldClosed
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointedIsos

/-!
# Whiskerings of pointed morphisms

Let a Segal diagram of categories be read in pointed objects at `⟨1⟩` and `⟨2⟩`, compatibly with
the Segal maps and the fold, the two Segal maps being a pair which is an equivalence on categories
of 1-morphisms. Then the morphisms with invertible pointings and the unit pointed ones are closed
under folding, hence under whiskering.

* `BraidedDualizability.FFT.FoldReading`: the readings.
* `FoldReading.hasIsoPointing_whiskerRight`, `FoldReading.isUnitPointed_whiskerRight`.
-/

universe u v v'

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open BraidedDualizability.FramedPart

noncomputable section

namespace BraidedDualizability.FFT

variable {W W₁ : SimplicialObject (SimplicialObject SSet.{u})} {S S₁ : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {σ₁ : W₁ _⦋0⦌ ⟶ discreteSpace S₁} {h₂ : IsMarked σ}
  {h₁ : IsMarked σ₁} (a₂ : MarkedBicat h₂) {a₁ : MarkedBicat h₁}
  {P : SegalGamma ⥤ Cat.{v, v'}}

/-- Readings at `⟨2⟩` of a reading at `⟨1⟩` along the Segal maps and the fold. -/
structure FoldReading (Φ₁ : gammaLevel P 1 ⥤ PointedObj a₁) where
  /-- The reading at `⟨2⟩`. -/
  two : gammaLevel P 2 ⥤ PointedObj a₂
  /-- The map of marked spaces of a map to `⟨1⟩`. -/
  markMap : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ) → MarkMap h₂ h₁
  obj_base : ∀ χ, (markMap χ).obj a₂ = a₁
  /-- The readings commute with the images. -/
  iso : ∀ χ, two ⋙ mapPointed (markMap χ) (obj_base χ) ≅ gammaPr P χ ⋙ Φ₁
  pair : ∀ b c : MarkedBicat h₂,
    (((markMap (SegalGamma.segalMorphism 2 0)).pseudofunctor.mapFunctor b c).prod'
      ((markMap (SegalGamma.segalMorphism 2 1)).pseudofunctor.mapFunctor b c)).IsEquivalence

namespace FoldReading

open PointedObj

variable {a₂} {Φ₁ : gammaLevel P 1 ⥤ PointedObj a₁} (F : FoldReading a₂ Φ₁)

/-- A property of pointed morphisms kept by composing with isomorphisms passes between the two
readings of an image. -/
theorem iso_iff {Q : ∀ {b c : PointedObj a₁}, (b ⟶ c) → Prop}
    (hQ : ∀ {b c d : PointedObj a₁} (φ : b ⟶ c) (ψ : c ⟶ d), Q φ → Q ψ → Q (φ ≫ ψ))
    (hi : ∀ {b c : PointedObj a₁} (φ : b ⟶ c), IsIso φ → Q φ)
    (χ : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)) {X Y : gammaLevel P 2} (φ : X ⟶ Y) :
    Q (Φ₁.map ((gammaPr P χ).map φ)) ↔
      Q ((mapPointed (F.markMap χ) (F.obj_base χ)).map (F.two.map φ)) := by
  constructor <;> intro hφ
  · have e : (mapPointed (F.markMap χ) (F.obj_base χ)).map (F.two.map φ) =
        (F.iso χ).hom.app X ≫ Φ₁.map ((gammaPr P χ).map φ) ≫ (F.iso χ).inv.app Y := by
      have h := NatIso.naturality_2 (F.iso χ) φ
      simp only [Functor.comp_map] at h
      exact h.symm
    rw [e]
    exact hQ _ _ (hi _ inferInstance) (hQ _ _ hφ (hi _ inferInstance))
  · have e : Φ₁.map ((gammaPr P χ).map φ) = (F.iso χ).inv.app X ≫
        (mapPointed (F.markMap χ) (F.obj_base χ)).map (F.two.map φ) ≫ (F.iso χ).hom.app Y := by
      have h := NatIso.naturality_1 (F.iso χ) φ
      simp only [Functor.comp_map] at h
      exact h.symm
    rw [e]
    exact hQ _ _ (hi _ inferInstance) (hQ _ _ hφ (hi _ inferInstance))

variable (hP : SegalDiagram P)

/-- A property of pointed morphisms containing the isomorphisms, closed under composition, kept by
the fold and detected by the Segal maps is kept by whiskering. -/
theorem whiskerRight_mem {Q : ∀ {b c : PointedObj a₁}, (b ⟶ c) → Prop}
    {Q₂ : ∀ {b c : PointedObj a₂}, (b ⟶ c) → Prop}
    (hQ : ∀ {b c d : PointedObj a₁} (φ : b ⟶ c) (ψ : c ⟶ d), Q φ → Q ψ → Q (φ ≫ ψ))
    (hi : ∀ {b c : PointedObj a₁} (φ : b ⟶ c), IsIso φ → Q φ)
    (hm : ∀ {b c : PointedObj a₂} (φ : b ⟶ c) χ, Q₂ φ →
      Q ((mapPointed (F.markMap χ) (F.obj_base χ)).map φ))
    (hd : ∀ {b c : PointedObj a₂} (φ : b ⟶ c),
      Q ((mapPointed (F.markMap (SegalGamma.segalMorphism 2 0)) (F.obj_base _)).map φ) →
      Q ((mapPointed (F.markMap (SegalGamma.segalMorphism 2 1)) (F.obj_base _)).map φ) → Q₂ φ)
    {x y : gammaLevel P 1} {f : x ⟶ y} (hf : Q (Φ₁.map f)) (z : gammaLevel P 1) :
    letI := hP.monoidalCategory
    Q (Φ₁.map (f ▷ z)) := by
  let M : MorphismProperty (gammaLevel P 1) := fun _ _ g => Q (Φ₁.map g)
  have : M.RespectsIso := MorphismProperty.RespectsIso.mk _
    (fun e g hg => by
      change Q (Φ₁.map (e.hom ≫ g))
      rw [Φ₁.map_comp]
      exact hQ _ _ (hi _ inferInstance) hg)
    (fun e g hg => by
      change Q (Φ₁.map (g ≫ e.hom))
      rw [Φ₁.map_comp]
      exact hQ _ _ hg (hi _ inferInstance))
  have : M.ContainsIdentities := ⟨fun x => hi _ (by rw [Φ₁.map_id]; infer_instance)⟩
  exact whiskerRight_mem_of_fold hP M (fun φ h₀ h₁ => (F.iso_iff hQ hi gammaFold φ).2
    (hm _ _ (hd _ ((F.iso_iff hQ hi _ φ).1 h₀) ((F.iso_iff hQ hi _ φ).1 h₁)))) hf z

include F in
/-- Whiskerings keep invertible pointings. -/
theorem hasIsoPointing_whiskerRight {x y : gammaLevel P 1} {f : x ⟶ y}
    (hf : HasIsoPointing (Φ₁.map f)) (z : gammaLevel P 1) :
    letI := hP.monoidalCategory
    HasIsoPointing (Φ₁.map (f ▷ z)) :=
  F.whiskerRight_mem hP (fun _ _ => HasIsoPointing.comp) (fun φ _ => HasIsoPointing.of_isIso φ)
    (fun _ _ h => h.map _ _) (fun _ => HasIsoPointing.of_map_pair _ _ _ _ F.pair) hf z

include F in
/-- Whiskerings keep unit pointed morphisms. -/
theorem isUnitPointed_whiskerRight {x y : gammaLevel P 1} {f : x ⟶ y}
    (hf : IsUnitPointed (Φ₁.map f)) (z : gammaLevel P 1) :
    letI := hP.monoidalCategory
    IsUnitPointed (Φ₁.map (f ▷ z)) :=
  F.whiskerRight_mem hP (fun _ _ => IsUnitPointed.comp) (fun φ _ => IsUnitPointed.of_isIso φ)
    (fun _ _ h => h.map _ _) (fun _ => IsUnitPointed.of_map_pair _ _ _ _ F.pair) hf z

end FoldReading

end BraidedDualizability.FFT

end
