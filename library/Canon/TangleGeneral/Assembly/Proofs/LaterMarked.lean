import Canon.TangleGeneral.Higher.Proofs.Meets.Normalise

/-!
# The later steps of the marked generators

Consider the steps above the axes after the first.  At each of them suppose that every meet of
slope classes can be normalised, and that the meets with the identity attach pairs restricted from
one family of old data whose members every map into a target puts over unit data, as it does the
members of exchanges.  Then the meets of the later steps have pairs over all maps, so that these
steps do not change the maps into the target.

## Main results

* `TangleGeneral.Higher.hasPairs_later_of_forced`: **the meets of the later steps.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CobordismGeneral.Generation (cubeOld)
open TangleGeneral.Local (Diagram classesOver)
open TangleGeneral.Continuous (markedSub_le_joinMeet)
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Values (shape cubeUnitClasses)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Higher

variable {k m : ℕ} {C : Diagram (k + (m + 2))} (hC : IsTangleTarget k C)

/-- **The meets of the later steps have pairs over all maps** when at the step above each axis
after the first they are normalisable and those with the identity attach pairs restricted from one
family with forced members. -/
theorem hasPairs_later_of_forced
    (h : ∀ p : Fin (m + 2), 1 ≤ (p : ℕ) → IsNormalisable hC ((p : ℕ) + 1) ∧
      ∃ (B₁ : SSet.{0}) (u₁ : (shape (cubeOld (k + m))).toDiagram ⋙ tensorRight B₁ ⟶
        (markedPart k (m + 1) ((p : ℕ) + 1)).toDiagram),
        (∀ a : B₁ _⦋0⦌, ∃ (a' : B₁ _⦋0⦌) (w : (shape (cubeOld (k + m))).toDiagram ⟶
            (markedPart k (m + 1) ((p : ℕ) + 1)).toDiagram),
          SSet.π₀.mk a' = SSet.π₀.mk a ∧
          mapSpace.ofHom w = (Local.member _ _ B₁).app (op ⦋0⦌) (a', mapSpace.ofHom u₁) ∧
          classesOver (Canon.InjectiveReplacement.obj C) w
            (cubeUnitClasses (j := k + m)
              (Values.plane_replacement hC (Nat.le_add_right k (m + 1))).1) = Set.univ) ∧
        HasAlignedPairs u₁)
    (l : ℕ) (h₂ : 2 ≤ l) (hl : l < m + 3)
    (g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ) (hg : ∀ i, 0 < (g i).det)
    (v : Finset ℕ) (hv : v.Nonempty) :
    HasPairs (j := k + m) hC (Nat.le_add_right k (m + 1)) Set.univ
      (markedSub_le_joinMeet (G₀ := filtrationCondition k (m + 1) l)
        (Gs := fun i ↦ slopeCondition k (m + 1) (g i) l) (baseMap 0 k (m + 2))
        (fun _ ↦ rfl) {v}) := by
  obtain ⟨p, rfl⟩ : ∃ p : Fin (m + 2), (p : ℕ) + 1 = l :=
    ⟨⟨l - 1, by omega⟩, Nat.sub_add_cancel (by omega)⟩
  obtain ⟨ht, _, _, hmem, hu⟩ := h p (by omega)
  exact hasPairs_slopeMeet_of_normalised_forced hC hg ht hmem hu v hv

end TangleGeneral.Higher

end
