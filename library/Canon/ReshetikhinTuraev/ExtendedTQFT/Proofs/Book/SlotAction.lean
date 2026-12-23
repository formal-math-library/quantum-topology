/-
The maps of the plane which draw the monodromies of the product of circles.
-/
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.SlotHalfTwist
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.SlotWaist

/-!
# Monodromies in the pictures

The action of a framed pure braid on the product of circles is drawn by its map of the page: the
page is turned about its holes and then moved along the braid.

## Main results

* `PlanarBook.CircleModel.draws_monodromy`: the map which draws the action.
* `PlanarBook.exists_slotted_product`: the slots in which all actions are drawn.
-/

open Set Filter Function CategoryTheory Bicategory
open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat
open BordismPresentation.Model DefectTQFT.SurgeryHQFT.OpenBook ReshetikhinTuraev.BookValue

noncomputable section

namespace FurtherProofs.PlanarBook.CircleModel

open Monodromy

variable {I : BuildInput} (c : CircleModel I) (hI : I.IsCircleInput)

/-- The map of the page of two neighbours with one more slot in front. -/
theorem move_pair_succ {n : ℕ} (j : Fin n) (p : ℂ) :
    move (pair j.succ) p = 1 + move (pair j) (p - 1) := by
  rw [move_pair, move_pair, holeTurn_add, holeTurn_add, ← Fin.succ_castSucc, holeTurn_single_succ,
    holeTurn_single_succ, letterTurn_succ, letterTurn_succ]
  simp only [add_sub_cancel_left]

/-- The map of the page of the first two neighbours. -/
theorem move_pair_zero {n : ℕ} (p : ℂ) : move (pair (0 : Fin (n + 1))) p =
    letterTurn (n := 2) (0, true) 1 (letterTurn (n := 2) (0, true) 1
      (firstTurn (1 + firstTurn (p - 1)))) := by
  rw [move_pair, holeTurn_add, holeTurn_single_succ, Fin.castSucc_zero, holeTurn_single_zero,
    holeTurn_single_zero]
  rfl

include hI

/-- **The twist of the product of two neighbours is drawn by its map of the page.** -/
theorem draws_pairTwist : ∀ n (i : Fin n),
    Draws (c.slots (n + 1)) (c.slots (n + 1)) (pairTwist I.data n i).hom (move (pair i))
  | n + 1, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · have h₁ := c.draws_ungroup (c.slots n) (involutive_powerConj n)
      have h₂ := Draws.legs c.isStandardPants c.pants_conj
        (e₁ := ((ρ_ I.data.mul).symm ≪≫ whiskerLeftIso I.data.mul I.data.twist ≪≫ ρ_ I.data.mul :
          I.data.mul ≅ I.data.mul))
        (e₂ := Iso.refl (product I.data n))
        (draws_waist c.isStandardPants c.pants_conj c.isCircleBraiding c.isDehnTwist hI.balanceLaw)
        (draws_id (c.slots n)) rfl rfl (funext (move_pair_zero (n := 0)) ▸
          isSlotMap_framedMonodromy (pair (0 : Fin 1)).word (pair (0 : Fin 1)).framing :
            IsSlotMap 2 _) (isSlotMap_id _)
      refine (h₁.comp ((h₂.whiskerLeft (assocInvMark (involutive_powerConj n))).comp
        (h₁.inv (H := id) fun _ => rfl))).congr fun p => ?_
      exact Eq.trans (congrArg (fun q => letterTurn (n := 2) (0, true) 1
        (letterTurn (n := 2) (0, true) 1 (firstTurn (1 + firstTurn (q - 1)))))
          (add_sub_cancel _ p)) (move_pair_zero p).symm
    · exact (c.draws_lift (draws_pairTwist n j) (isSlotMap_framedMonodromy _ _)).congr fun p =>
        (move_pair_succ j p).symm

/-- **The action of a framed pure braid is drawn by its map of the page.** -/
theorem draws_monodromy {n : ℕ} (b : Monodromy n) :
    Draws (c.slots (n + 1)) (c.slots (n + 1)) (b.cell I.data).hom (move b) := by
  induction b with
  | twist i => exact c.draws_factorTwist (n + 1) i
  | pair i => exact c.draws_pairTwist hI n i
  | comp b b' hb hb' => exact (hb.comp hb').congr fun p => (move_comp b b' p).symm
  | inv b hb => exact hb.inv (move_inv b)
  | conj i b hb =>
    have h := c.draws_halfTwist n i
    refine (h.comp ((hb.whiskerLeft (swapMark n i)).comp
      (h.inv (letterTurn_not (n := n + 1) i true)))).congr fun p => ?_
    exact (congrArg (letterTurn (letter i false) 1) (move_conj b i p).symm).trans
      (letterTurn_not (n := n + 1) i true _)

end FurtherProofs.PlanarBook.CircleModel

namespace FurtherProofs.PlanarBook

/-- **The product of the circle has slots in which all monodromies are drawn by their maps of the
page.** -/
theorem exists_slotted_product {I : BuildInput} (hI : I.IsCircleInput) (n : ℕ) :
    ∃ ρ, ∃ s : Slotted (product I.data (n + 1)) ρ, s.num = n + 1 ∧
      (∀ k < n + 1, ∃ y, s.slot y = k) ∧ ∀ b : Monodromy n,
        Draws s s (b.cell I.data).hom (framedMonodromy b.word b.framing) := by
  obtain ⟨c⟩ := nonempty_circleModel hI
  exact ⟨_, c.slots (n + 1), c.num_slots (n + 1), fun _ => c.exists_slot, c.draws_monodromy hI⟩

end FurtherProofs.PlanarBook
