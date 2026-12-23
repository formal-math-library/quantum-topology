import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.ClosedBraid.Levels
import Canon.Soergel.Singular.Hochschild.ColouredClosure

/-!
# Tests of the closure of a coloured braid

* The strands have the given colours where the braid is closed. So every labelling of the components
  of the closure of a braid comes from exactly one closable coloured braid.
* If all colours are one, then the diagram is the uncoloured closure.
* The closure of a full twist of two strands is the diagram of a Hopf link whose components have the
  two colours. One crossing of strands of different colours is not closable.
-/

namespace WebsterWilliamson.colouredClosure.Sanity

open Soergel.Singular

variable {n : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)}

/-- The strand that starts at the place `s` has the colour `μ s`. -/
theorem label_start (h : endColours w μ = μ) (s : Fin n) :
    (colouredClosure w h).label ((0 : Fin (w.length + 1)), s) = μ s :=
  rfl

/-- **Every labelling** of the components of the closure comes from exactly one closable coloured
braid. -/
theorem existsUnique_closedBraid_eq
    (i : Quotient (Equiv.Perm.SameCycle.setoid (nextEdge w)) → ℕ) :
    ∃! μ : Fin n → ℕ, ∃ h : endColours w μ = μ, closedBraid w i = colouredClosure w h := by
  have h : endColours w (levelLabels i 0) = levelLabels i 0 := by
    have h := endColours_take i (Fin.last w.length)
    rwa [Fin.val_last, List.take_length, levelLabels_last] at h
  refine ⟨_, ⟨h, congrArg (closedBraid w) (funext fun e ↦ ?_)⟩, ?_⟩
  · induction e using Quotient.inductionOn with
    | h e => exact (congrFun (endColours_take i e.1) e.2).symm
  · rintro μ ⟨h', e⟩
    exact funext fun s ↦ (congrFun (eq_of_heq (LabelledDiagram.mk.inj e).2.1) (0, s)).symm

/-- If all colours are one, then the diagram is the uncoloured closure. -/
theorem eq_uncolouredClosure (h : endColours w 1 = 1) :
    colouredClosure w h = uncolouredClosure w := by
  obtain ⟨μ, ⟨h', e⟩, -⟩ := existsUnique_closedBraid_eq (w := w) 1
  obtain rfl : μ = 1 :=
    funext fun s ↦ (congrFun (eq_of_heq (LabelledDiagram.mk.inj e).2.1) (0, s)).symm
  exact e.symm

/-- The crossings are positive for the generators and negative for their inverses. -/
theorem isPositive_iff (h : endColours w μ = μ) (c : Fin w.length) :
    (colouredClosure w h).IsPositive c ↔ (w.get c).2 = true :=
  .rfl

/-- The full twist of two strands. -/
abbrev fullTwist : List (Fin (2 - 1) × Bool) := [(0, true), (0, true)]

/-- The closure of a full twist of two strands is the diagram of a Hopf link. The component with the
colour `a` is the upper one at the first crossing, and the one with the colour `b` at the second. -/
theorem label_fullTwist (a b : ℕ) : ∃ h : endColours fullTwist ![a, b] = ![a, b], ∀ c s : Fin 2,
    (colouredClosure fullTwist h).label ((colouredClosure fullTwist h).ending (.inr (c, s))) =
      ![a, b] (c + s) := by
  refine ⟨?_, fun c s ↦ ?_⟩
  · ext s
    fin_cases s <;> rfl
  · fin_cases c <;> fin_cases s <;> rfl

/-- One crossing of two strands is closable only if they have the same colour. -/
theorem endColours_crossing_iff (a b : ℕ) (s : Bool) :
    endColours [((0 : Fin (2 - 1)), s)] ![a, b] = ![a, b] ↔ a = b := by
  refine ⟨fun h ↦ congrFun h 1, ?_⟩
  rintro rfl
  ext s
  fin_cases s <;> rfl

end WebsterWilliamson.colouredClosure.Sanity
