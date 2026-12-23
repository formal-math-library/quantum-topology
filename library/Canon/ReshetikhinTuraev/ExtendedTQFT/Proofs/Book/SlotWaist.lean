/-
The map of the plane which draws the twist at the waist of the pair of pants.
-/
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.SlotBraid
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.SlotLegs
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.SlotRing
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.SlotWord

/-!
# The twist at the waist

By the balance law the twist at the waist of the pair of pants is the twist of the two legs followed
by the double braiding.  So it is drawn by a full turn about each of the two slots and two half
turns of the slots about each other.

## Main results

* `PlanarBook.isReflectedCell_fullTwist`: the full twist of the syllepsis carries reflection to
  reflection.
* `PlanarBook.draws_waist`: the map which draws the twist at the waist.
-/

open Set Filter Function CategoryTheory Bicategory
open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat
open BordismPresentation.Model DefectTQFT.SurgeryHQFT.OpenBook
open scoped ComplexConjugate

noncomputable section

namespace FurtherProofs.PlanarBook

/-- **The full twist of the syllepsis carries reflection to reflection.** -/
theorem isReflectedCell_fullTwist {k : ℕ} (A : CobBicat k) {ρ : A.as.carrier → A.as.carrier}
    (h : Involutive ρ) :
    IsReflectedCell ((CobBicat.syllepsis k).fullTwistIso A A).hom (Sum.map ρ ρ) (Sum.map ρ ρ)
      (mapGlue (cylinderReflection (sum A A).as (Sum.map ρ ρ))
        (cylinderReflection (sum A A).as (Sum.map ρ ρ)))
      (cylinderReflection (sum A A).as (Sum.map ρ ρ)) := by
  obtain ⟨e, he⟩ := exists_fullTwist_hom_eq A
  have hc : ∀ x, (Tight.sumComm A A).1 (Sum.map ρ ρ x) = Sum.map ρ ρ ((Tight.sumComm A A).1 x) := by
    rintro (x | x) <;> rfl
  have hr := isReflection_companion (Tight.sumComm A A) (involutive_sumMap h h) hc
  rw [he, companionComp_hom]
  refine (isReflectedCell_outUnit hr (Tight.sumComm A A) hc).comp ?_
  have key : ∀ {φ ψ : Tight (sum A A) (sum A A)} (e : φ = ψ),
      (∀ x, φ.1 (Sum.map ρ ρ x) = Sum.map ρ ρ (φ.1 x)) →
      IsReflectedCell (eqToHom (congrArg companion e)) (Sum.map ρ ρ) (Sum.map ρ ρ)
        (cylinderReflection (sum A A).as (Sum.map ρ ρ))
        (cylinderReflection (sum A A).as (Sum.map ρ ρ)) := by
    rintro φ _ rfl hφ
    exact isReflectedCell_id (isReflection_companion φ (involutive_sumMap h h) hφ)
  exact key e fun x => by rw [e]; rfl

variable {m : CobBicat.sum (CobBicat.of circle) (CobBicat.of circle) ⟶ CobBicat.of circle}
  {ι : BordismB.carrier m → ℂ} {σ : BordismB.carrier m → BordismB.carrier m}

/-- **The twist at the waist of the pair of pants.** -/
theorem draws_waist (hs : IsStandardPants m ι) (hσ : ∀ p, ι (σ p) = conj (ι p))
    {β : m ≅ companion legSwap ≫ m}
    (hβ : (BordismBicat.monoidalCells 1).IsCircleBraiding (A := CobBicat.of circle) m ι β.hom)
    {θ : 𝟙 (CobBicat.of circle) ≅ 𝟙 (CobBicat.of circle)}
    (hθ : Class.IsDehnTwist (M := circle) θ.hom)
    (hb : BalancedPseudomonoid.BalanceLaw (BordismBicat 1).symmetric.syllepsis m β θ) :
    Draws (pantsSlots hs hσ) (pantsSlots hs hσ) ((ρ_ m).inv ≫ m ◁ θ.hom ≫ (ρ_ m).hom)
      fun p => letterTurn (n := 2) (0, true) 1 (letterTurn (n := 2) (0, true) 1
        (firstTurn (1 + firstTurn (p - 1)))) := by
  have hr := isReflection_pants hs hσ
  let L := ringSlots.legs hs hσ ringSlots
  have h₁ : Draws (pantsSlots hs hσ) L ((λ_ m).symm ≪≫ whiskerRightIso
      ((tensorAssociator 1).tensorIdIso (CobBicat.of circle) (CobBicat.of circle)).symm m).hom
      id :=
    draws_of_isReflectedCell ((isReflectedCell_leftUnitor_inv hr).comp
      (isReflectedCell_whiskerRight hr
        (isReflectedCell_tensorIdIso involutive_circleConj involutive_circleConj).inv)) rfl rfl
  have h₂ : Draws L L (((tensorAssociator 1).tensorHomIso θ θ).hom ▷ m)
      fun p => firstTurn (1 + firstTurn (p - 1)) := by
    have h := Draws.legs hs hσ (e₁ := θ) (e₂ := θ) (draws_twist hθ) (draws_twist hθ) rfl rfl
      isSlotMap_firstTurn isSlotMap_firstTurn
    rwa [show (ringSlots.num : ℂ) = 1 from Nat.cast_one] at h
  have h₃ := draws_braid hs hσ hβ
  have h₄ : Draws (((pantsSlots hs hσ).behind legMark).behind legMark) (pantsSlots hs hσ)
      ((α_ (companion legSwap) (companion legSwap) m).inv ≫
        ((BordismBicat 1).symmetric.syllepsis.fullTwistIso (CobBicat.of circle)
          (CobBicat.of circle)).hom ▷ m ≫ (λ_ m).hom) id := by
    have hc := legMark.isReflectedCell.1
    refine draws_of_isReflectedCell ((isReflectedCell_associator_inv hc hc hr).comp
      ((isReflectedCell_whiskerRight hr (isReflectedCell_fullTwist _ involutive_circleConj)).comp
        (isReflectedCell_leftUnitor hr))) ?_ ?_ <;>
      exact funext fun y => by rcases y with y | y <;> rfl
  refine (congrArg (fun c => Draws (pantsSlots hs hσ) (pantsSlots hs hσ) c _) (hb.trans ?_)).mpr
    (h₁.comp (h₂.comp ((h₁.inv (H := id) fun _ => rfl).comp
      (h₃.comp ((h₃.whiskerLeft legMark).comp h₄)))))
  rfl

end FurtherProofs.PlanarBook
