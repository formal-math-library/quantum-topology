/-
Morphisms of pointed objects whose pointing is the unit of an adjunction.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointedCategory
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.UnitPointing

/-!
# Unit pointed morphisms

A morphism of pointed objects is unit pointed when its pointing is a unit pointing: this does not
depend on the representative. The invertible morphisms are unit pointed; composites and images of
unit pointed morphisms are; a pair of maps of marked spaces which is an equivalence on categories
of 1-morphisms detects them. An endomorphism with an invertible 1-morphism which fixes a unit
pointed morphism is invertible.

* `BraidedDualizability.FFT.PointedObj.IsUnitPointed`, `isUnitPointed_homMk_iff`
* `IsUnitPointed.of_isIso`, `IsUnitPointed.comp`, `IsUnitPointed.map`
* `IsUnitPointed.of_map_pair`, `IsUnitPointed.isIso_of_comp`
-/

universe u

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace BraidedDualizability.FFT

variable {W W₁ W₂ : SimplicialObject (SimplicialObject SSet.{u})} {S S₁ S₂ : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {σ₁ : W₁ _⦋0⦌ ⟶ discreteSpace S₁}
  {σ₂ : W₂ _⦋0⦌ ⟶ discreteSpace S₂} {h : IsMarked σ} {h₁ : IsMarked σ₁} {h₂ : IsMarked σ₂}
  {a : MarkedBicat h} {a₁ : MarkedBicat h₁} {a₂ : MarkedBicat h₂}

namespace PointedObj

variable {P Q R : PointedObj a}

/-- A morphism whose pointing is a unit pointing. -/
def IsUnitPointed (φ : P ⟶ Q) : Prop :=
  ∃ (f : MarkedArr h P.obj Q.obj) (π : Pointing P.point Q.point f), homMk f π = φ ∧
    IsUnitPointing (B := MarkedBicat h) (r := Q.point) (q := P.point) (g := f) π

/-- A morphism is unit pointed exactly when any of its pointings is a unit pointing. -/
theorem isUnitPointed_homMk_iff {f : MarkedArr h P.obj Q.obj}
    {π : Pointing P.point Q.point f} :
    IsUnitPointed (homMk f π) ↔
      IsUnitPointing (B := MarkedBicat h) (r := Q.point) (q := P.point) (g := f) π := by
  refine ⟨fun ⟨f', π', e, hu⟩ => ?_, fun hu => ⟨f, π, rfl, hu⟩⟩
  obtain ⟨φ, rfl⟩ := homMk_eq_homMk_iff.1 e
  exact hu.comp_iso (isoOfCell φ)

namespace IsUnitPointed

variable {φ : P ⟶ Q} {ψ : Q ⟶ R}

/-- Invertible morphisms are unit pointed. -/
theorem of_isIso (φ : P ⟶ Q) [IsIso φ] : IsUnitPointed φ := by
  obtain ⟨f, π, rfl⟩ := homMk_surjective φ
  obtain ⟨hf, hπ⟩ := isIso_homMk_iff.1 ‹_›
  exact ⟨f, π, rfl, @IsUnitPointing.of_isInvertible (MarkedBicat h) _ _ _ _ _ _ _ π hf
    (isoOfCell (asIso π)).isIso_hom⟩

/-- Composites of unit pointed morphisms are unit pointed. -/
theorem comp (hφ : IsUnitPointed φ) (hψ : IsUnitPointed ψ) : IsUnitPointed (φ ≫ ψ) := by
  obtain ⟨f, π, rfl, hu⟩ := hφ
  obtain ⟨g, π', rfl, hu'⟩ := hψ
  exact ⟨compArr f g, compPointing π π', (homMk_comp f π g π').symm, hu.comp hu'⟩

/-- Images of unit pointed morphisms are unit pointed. -/
theorem map (hφ : IsUnitPointed φ) (F : MarkMap h h₁) (ha : F.obj a = a₁) :
    IsUnitPointed ((mapPointed F ha).map φ) := by
  subst ha
  obtain ⟨f, π, rfl, hu⟩ := hφ
  exact ⟨F.arr f, mapPointing F π, rfl, hu.map F.pseudofunctor⟩

/-- A pair of maps which is an equivalence on categories of 1-morphisms detects unit pointed
morphisms. -/
theorem of_map_pair (F : MarkMap h h₁) (ha : F.obj a = a₁) (G : MarkMap h h₂)
    (hb : G.obj a = a₂)
    (hp : ∀ b c : MarkedBicat h,
      ((F.pseudofunctor.mapFunctor b c).prod' (G.pseudofunctor.mapFunctor b c)).IsEquivalence)
    (k₁ : IsUnitPointed ((mapPointed F ha).map φ))
    (k₂ : IsUnitPointed ((mapPointed G hb).map φ)) : IsUnitPointed φ := by
  subst ha hb
  obtain ⟨f, π, rfl⟩ := homMk_surjective φ
  exact ⟨f, π, rfl, IsUnitPointing.of_map_pair F.pseudofunctor G.pseudofunctor hp
    (isUnitPointed_homMk_iff.1 k₁) (isUnitPointed_homMk_iff.1 k₂)⟩

/-- An endomorphism with an invertible 1-morphism which fixes a unit pointed morphism is
invertible. -/
theorem isIso_of_comp {b : MarkedArr h P.obj P.obj} {μ : Pointing P.point P.point b}
    (hb : IsInvertible (a := P.obj) (b := P.obj) b) (hφ : IsUnitPointed φ)
    (e : homMk b μ ≫ φ = φ) : IsIso (homMk b μ) := by
  obtain ⟨g, π, rfl, hu⟩ := hφ
  obtain ⟨θ, hθ⟩ := homMk_eq_homMk_iff.1 ((homMk_comp b μ g π).symm.trans e)
  have hθ' : compPointing μ π = moveTo π θ.inv := by
    have := (congrArg (moveTo · θ.inv) hθ).symm
    rwa [moveTo_moveTo, θ.hom_inv_id, moveTo_id, eq_comm] at this
  obtain ⟨v, e₁, e₂⟩ := hu.isIso_of_comp hb (isoOfCell θ.symm) hθ'
  exact isIso_homMk_iff.2 ⟨hb, ⟨⟨v, e₁, e₂⟩⟩⟩

end IsUnitPointed

end PointedObj

end BraidedDualizability.FFT

end
