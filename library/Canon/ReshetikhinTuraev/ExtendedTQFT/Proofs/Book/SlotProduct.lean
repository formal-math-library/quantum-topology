/-
The slots of the product of circles and the maps which draw the twists of the factors.
-/
import Canon.Lemmas.BordismPresentation.Model.Build
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.SlotLegs
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.SlotRing
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.SlotWord

/-!
# The slots of the product

For the data of the circle the product of `n` factors is the sphere with `n` holes on one side and
one hole on the other.  It has `n` slots.

## Main definitions

* `PlanarBook.CircleModel I`: standard models of the pair of pants and the disc of the data, with
  their reflections.
* `PlanarBook.CircleModel.slots`: the slots of the product.

## Main results

* `PlanarBook.CircleModel.draws_factorTwist`: the twist of a factor is drawn by a turn about its
  slot.
-/

open Set Filter Function CategoryTheory Bicategory
open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat
open BordismPresentation.Model ReshetikhinTuraev.BookValue
open scoped ComplexConjugate

noncomputable section

namespace FurtherProofs.PlanarBook

/-- Standard models of the pair of pants and the disc, with the reflections which are conjugation
in them, for which the cells are cells of the circle. -/
structure CircleModel (I : BuildInput) where
  /-- The model of the pair of pants. -/
  pants : BordismB.carrier I.mul → ℂ
  /-- The reflection of the pair of pants. -/
  pantsRefl : BordismB.carrier I.mul → BordismB.carrier I.mul
  /-- The model of the disc. -/
  disc : BordismB.carrier I.unit → ℂ
  /-- The reflection of the disc. -/
  discRefl : BordismB.carrier I.unit → BordismB.carrier I.unit
  /-- The model of the pair of pants is standard. -/
  isStandardPants : IsStandardPants I.mul pants
  /-- The reflection is conjugation. -/
  pants_conj : ∀ p, pants (pantsRefl p) = conj (pants p)
  /-- The model of the disc is standard. -/
  isStandardDisc : IsStandardDisc I.unit disc
  /-- The reflection is conjugation. -/
  disc_conj : ∀ p, disc (discRefl p) = conj (disc p)
  /-- The associator commutes with the reflections. -/
  isReflectedCell_assoc : IsReflectedCell I.assoc.hom
    (Sum.map (Sum.map circleConj circleConj) circleConj) circleConj
    (mapGlue (Sum.map pantsRefl (cylinderReflection circle circleConj)) pantsRefl)
    (mapGlue (cylinderReflection ((circle.sum circle).sum circle)
        (Sum.map (Sum.map circleConj circleConj) circleConj))
      (mapGlue (Sum.map (cylinderReflection circle circleConj) pantsRefl) pantsRefl))
  /-- The braiding is the clockwise half twist. -/
  isCircleBraiding : (BordismBicat.monoidalCells 1).IsCircleBraiding (A := circleObj) I.mul pants
    I.braid.hom
  /-- The twist is the positive Dehn twist. -/
  isDehnTwist : Class.IsDehnTwist (M := circle) I.twist.hom

/-- The data of the circle have such models. -/
theorem nonempty_circleModel {I : BuildInput} (hI : I.IsCircleInput) :
    Nonempty (CircleModel I) := by
  obtain ⟨ι, κ, ⟨-, -, W, ι₀, hW, hWW, hιι⟩, ⟨-, -, D, κ₀, hD, hDD, hκκ⟩, σ, δ, hσ, hδ, hα, -, -,
    hβ, hθ⟩ := hI.circleCells
  obtain rfl := eq_of_heq hWW
  obtain rfl := eq_of_heq hιι
  obtain rfl := eq_of_heq hDD
  obtain rfl := eq_of_heq hκκ
  exact ⟨⟨ι, σ, κ, δ, hW, hσ, hD, hδ, isReflectedCell_of_isAssociatorClass hW hσ hα, hβ, hθ⟩⟩

namespace CircleModel

variable {I : BuildInput} (c : CircleModel I)

/-- The reflection of the power of the circle. -/
def powerConj : ∀ n, (power I.data n).as.carrier → (power I.data n).as.carrier
  | 0 => id
  | n + 1 => Sum.map circleConj (powerConj n)

/-- **The slots of the product.** -/
def slots : ∀ n, Slotted (product I.data n) (powerConj (I := I) n)
  | 0 => discSlots c.isStandardDisc c.disc_conj
  | n + 1 => ringSlots.legs c.isStandardPants c.pants_conj (slots n)

/-- The product of `n` factors has `n` slots. -/
theorem num_slots : ∀ n, (c.slots n).num = n
  | 0 => rfl
  | n + 1 => (congrArg (1 + ·) (num_slots n)).trans (add_comm 1 n)

/-- Each slot belongs to a circle. -/
theorem exists_slot : ∀ {n k : ℕ}, k < n → ∃ y, (c.slots n).slot y = k
  | _ + 1, 0, _ => ⟨Sum.inl (1 : Circle), rfl⟩
  | _ + 1, k + 1, h =>
    let ⟨y, hy⟩ := exists_slot (Nat.lt_of_succ_lt_succ h)
    ⟨Sum.inr y, (congrArg (1 + ·) hy).trans (add_comm 1 k)⟩

/-- A 2-cell with one more factor in front is drawn by the shifted map. -/
theorem draws_lift {n : ℕ} {b : product I.data n ≅ product I.data n} {G : ℂ → ℂ}
    (h : Draws (c.slots n) (c.slots n) b.hom G) (hG : IsSlotMap n G) :
    Draws (c.slots (n + 1)) (c.slots (n + 1)) (lift I.data b).hom fun p => 1 + G (p - 1) :=
  (Draws.legs c.isStandardPants c.pants_conj (e₁ := Iso.refl (𝟙 (CobBicat.of circle)))
    (draws_id ringSlots) h rfl rfl (isSlotMap_id _) ((c.num_slots n).symm ▸ hG)).congr fun p => by
      rw [id, show ringSlots.num = 1 from rfl, Nat.cast_one]

/-- **The twist of a factor is drawn by the turn about its slot.** -/
theorem draws_factorTwist :
    ∀ (n : ℕ) (i : Fin n), Draws (c.slots n) (c.slots n) (factorTwist I.data n i).hom
      (holeTurn (Pi.single i 1) 1)
  | n + 1, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · refine (Draws.legs c.isStandardPants c.pants_conj (e₂ := Iso.refl (product I.data n))
        (draws_twist c.isDehnTwist) (draws_id (c.slots n)) rfl rfl isSlotMap_firstTurn
        (isSlotMap_id _)).congr fun p => ?_
      rw [id, add_sub_cancel, holeTurn_single_zero]
    · exact (c.draws_lift (draws_factorTwist n j) (isSlotMap_holeTurn _)).congr fun p =>
        (holeTurn_single_succ j p).symm

end CircleModel

end FurtherProofs.PlanarBook
