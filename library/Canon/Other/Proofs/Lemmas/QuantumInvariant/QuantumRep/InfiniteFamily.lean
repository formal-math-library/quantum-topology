import Canon.Other.Proofs.Lemmas.QuantumInvariant.ForgetPuncture
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.WordSlide

/-!
# A family of marked classes with distinct turns

The turns of the words of twists in the handles are taken in arithmetic progressions that share
their least term, so that the sets of turns are distinct, and all exceed the genus. Without the
marked points the class of such a word followed by the slide is that of the word.

## Main definitions

* `Canon.QuantumRep.familyTurns`: the turns.

## Main results

* `Canon.QuantumRep.eq_of_range_familyTurns`: the sets of turns are distinct;
* `Canon.QuantumRep.forgetPointsClass_wordSlide`: the class without marked points.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.QuantumRep

open HandlebodyProfile StandardSurface

variable {g : ℕ}

/-- The turns of the `t`-th word: `2g + 1` in the first handle, then in steps of `t + 1`. -/
def familyTurns (g t j : ℕ) : ℤ := ((2 * g + 1 + j * (t + 1) : ℕ) : ℤ)

/-- The turns are different in different handles. -/
theorem familyTurns_injective (g t : ℕ) : Injective (familyTurns g t) := fun _ _ h =>
  Nat.eq_of_mul_eq_mul_right t.succ_pos
    (Nat.add_left_cancel (n := 2 * g + 1) (Nat.cast_inj.1 h))

/-- The turns are larger than the genus. -/
theorem lt_familyTurns (g t j : ℕ) : (g : ℤ) < familyTurns g t j := by
  simp only [familyTurns, Nat.cast_lt]
  nlinarith

/-- Two words with the same set of turns are the same. -/
theorem eq_of_range_familyTurns {g : ℕ} (hg : 2 ≤ g) {t s : ℕ}
    (h : range (fun j : Fin g => familyTurns g t j) = range fun j : Fin g => familyTurns g s j) :
    t = s := by
  have key : ∀ t s : ℕ, range (fun j : Fin g => familyTurns g t j) ⊆
      range (fun j : Fin g => familyTurns g s j) → s ≤ t := fun t s h => by
    obtain ⟨j, hj⟩ := h ⟨⟨1, hg⟩, rfl⟩
    simp only [familyTurns, Nat.cast_inj, one_mul] at hj
    have : 1 ≤ (j : ℕ) := Nat.one_le_iff_ne_zero.2 fun h0 => by rw [h0] at hj; omega
    nlinarith
  exact le_antisymm (key s t h.symm.subset) (key t s h.subset)

/-- Without the marked points the composite of the twists and the slide is the word of twists. -/
theorem forgetPointsClass_wordSlide (hg : 2 ≤ g) (n : ℕ) (k : ℕ → ℤ) :
    forgetPointsClass (StandardCollar.orientation g)
      (MappingClassGroup.mk _ (slidePoints (g := g) (by omega) n : Set (Surface g))
        (wordSlide hg n k)) = MappingClassGroup.mk _ _ (unmarkedWord k) :=
  mk_wordSlide hg n k (forgetPointsDiffeo _ (wordSlide hg n k)) rfl

end Canon.QuantumRep

end
