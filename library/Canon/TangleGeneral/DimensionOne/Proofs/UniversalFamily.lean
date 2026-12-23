import Canon.Lemmas.HigherCat.SegalComposition
import Canon.TangleGeneral.Values.Proofs.Pointed.Components

/-!
# The family of universal caps over the labels of the extrema

Configurations of two points labelled through the labels `T` of the extrema are fibred over `T`
and their values at the two points, and map to the boundaries of the cell.  Together with a cap on
their boundary they form the capped configurations, of which the universal ones are chosen
components.  These are, by either value, the pairs of a label and an endomorphism, as soon as
this holds at one label in each component, where the points are aligned and the universal caps
are units of adjunctions.  They are the middle family of the gluing of the regular labels.

## Main definitions

* `TangleGeneral.DimensionOne.capped`: configurations with a cap on their boundary.
* `TangleGeneral.DimensionOne.universalFamily`, `familyLabel`, `familyFst`, `familySnd`: the
  chosen components, with their label and two values.

## Main results

* `TangleGeneral.DimensionOne.rlp_universalFamily_fst`, `rlp_universalFamily_snd`: trivial
  fibrations over the labels and either value.
-/

open CategoryTheory Simplicial Opposite Limits MonoidalCategory HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen
open Canon (componentsSubcomplex)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {T E Y B K : SSet.{0}} (π : Y ⟶ T) (p q : Y ⟶ E) (β : Y ⟶ B) (κ : K ⟶ B)

/-- The configurations with a cap on their boundary. -/
abbrev capped : SSet.{0} :=
  pullback β κ

variable (P : Set (SSet.π₀ (capped β κ)))

/-- The universal capped configurations: chosen components. -/
abbrev universalFamily : SSet.{0} :=
  componentsSubcomplex (capped β κ) P

/-- The label of a universal capped configuration. -/
abbrev familyLabel : universalFamily β κ P ⟶ T :=
  (componentsSubcomplex (capped β κ) P).ι ≫ pullback.fst β κ ≫ π

/-- Its value at the first point. -/
abbrev familyFst : universalFamily β κ P ⟶ E :=
  (componentsSubcomplex (capped β κ) P).ι ≫ pullback.fst β κ ≫ p

/-- Its value at the second point. -/
abbrev familySnd : universalFamily β κ P ⟶ E :=
  (componentsSubcomplex (capped β κ) P).ι ≫ pullback.fst β κ ≫ q

variable {π p q β κ}

/-- Configurations are fibred over their label and first value. -/
theorem fibration_lift_fst [SSet.KanComplex E] [Fibration (lift π (lift p q))] :
    Fibration (lift π p) := by
  have := HigherCat.fibration_fst E E
  have := HigherCat.fibration_whiskerLeft T (fst E E)
  have e : lift π (lift p q) ≫ T ◁ fst E E = lift π p := by simp
  exact e ▸ inferInstance

/-- **Universal capped configurations are a label and the first value**, if at some label in each
component of the labels they are the first value. -/
theorem rlp_universalFamily_fst [SSet.KanComplex T] [SSet.KanComplex E]
    [Fibration (lift π (lift p q))] [Fibration κ]
    (h : ∀ t : T _⦋0⦌, ∃ a : T _⦋0⦌, SSet.π₀.mk t = SSet.π₀.mk a ∧
      Canon.IsWeakEquivalence ((componentsSubcomplex _
        (SSet.mapπ₀ (pullback.fst (pullback.fst β κ ≫ π) (SSet.const (X := Δ[0]) a)) ⁻¹' P)).ι ≫
          pullback.fst (pullback.fst β κ ≫ π) (SSet.const (X := Δ[0]) a) ≫
            pullback.fst β κ ≫ p)) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      (lift (familyLabel π β κ P) (familyFst p β κ P)) := by
  have := fibration_lift_fst (π := π) (p := p) (q := q)
  have := Canon.fibration_pullback_fst β κ
  have := Canon.fibration_componentsSubcomplex_ι (capped β κ) P
  have hf : Fibration (lift (pullback.fst β κ ≫ π) (pullback.fst β κ ≫ p)) := by
    rw [← CartesianMonoidalCategory.comp_lift]
    infer_instance
  have := HigherCat.kanComplex_tensor T E
  have hw := Values.isWeakEquivalence_components_of_aligned _ _ P h
  rw [CartesianMonoidalCategory.comp_lift] at hw
  have : Fibration (lift (familyLabel π β κ P) (familyFst p β κ P)) := by
    simp only [familyLabel, familyFst, ← CartesianMonoidalCategory.comp_lift]
    infer_instance
  exact hw.rlp_of_fibration

/-- **Universal capped configurations are a label and the second value**, if at some label in
each component of the labels they are the second value. -/
theorem rlp_universalFamily_snd [SSet.KanComplex T] [SSet.KanComplex E]
    [Fibration (lift π (lift p q))] [Fibration κ]
    (h : ∀ t : T _⦋0⦌, ∃ a : T _⦋0⦌, SSet.π₀.mk t = SSet.π₀.mk a ∧
      Canon.IsWeakEquivalence ((componentsSubcomplex _
        (SSet.mapπ₀ (pullback.fst (pullback.fst β κ ≫ π) (SSet.const (X := Δ[0]) a)) ⁻¹' P)).ι ≫
          pullback.fst (pullback.fst β κ ≫ π) (SSet.const (X := Δ[0]) a) ≫
            pullback.fst β κ ≫ q)) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      (lift (familyLabel π β κ P) (familySnd q β κ P)) := by
  have : Fibration (lift π (lift q p)) := by
    have e : lift π (lift p q) ≫ T ◁ (β_ E E).hom = lift π (lift q p) := by
      rw [CartesianMonoidalCategory.lift_whiskerLeft, CartesianMonoidalCategory.lift_braiding_hom]
    exact e ▸ inferInstance
  exact rlp_universalFamily_fst (q := p) P h

end TangleGeneral.DimensionOne
