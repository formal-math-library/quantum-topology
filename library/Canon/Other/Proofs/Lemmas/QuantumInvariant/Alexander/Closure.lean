import Canon.Other.Proofs.Lemmas.Braid.Closure.Linking
import Canon.Other.Proofs.Lemmas.KnotPolynomial.PotentialNumerator
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Alexander.StateSum

/-!
# The invariant at `r = 2` of a labelled closed braid

Read from the other side, a word with a labelled closure is a coloured closed braid whose invariant
at `r = 2` is `-2i` times a power of `i` given by the linking matrix, times the numerator of the
Alexander–Conway function over `t - t⁻¹` for the variable of the last position.

## Main results

* `Canon.BraidGroup.IsLabelledClosure.adoInvariant_two`
-/

noncomputable section

open Complex

namespace Canon.BraidWord

open BraidGroup

variable {n : ℕ}

/-- The passage of labels is the permutation of the braid. -/
theorem labelThrough_eq_comp_toPerm {A : Type*} : ∀ (w : BraidWord n) (v : Fin n → A),
    labelThrough w v = v ∘ toPerm (ofWord w)
  | [], v => by simp [labelThrough]
  | (i, b) :: w, v => by
    rw [labelThrough, labelThrough_eq_comp_toPerm w]
    funext p
    cases b <;> simp [labelBelow, Equiv.Perm.inv_def]

/-- The colours on top of the turned word are the labels at the bottom of the word, turned. -/
theorem topColours_turnedWord {A : Type*} : ∀ (w : BraidWord (n + 1)) (v : Fin (n + 1) → A),
    topColours (v ∘ Fin.rev) (ADO.turnedWord w) = labelThrough w v ∘ Fin.rev
  | [], v => rfl
  | (i, b) :: w, v => by
    rw [ADO.turnedWord, List.map_cons, topColours_cons, ← ADO.turnedWord, labelThrough,
      ← topColours_turnedWord w]
    congr 1
    funext q
    obtain ⟨p, rfl⟩ := Fin.rev_surjective (n := n) i
    simp only [coloursAbove, labelBelow, Function.comp_apply, ADO.left_rev, ADO.right_rev,
      Prod.map_apply, id, Fin.rev_rev, Equiv.swap_apply_def, Fin.rev_eq_iff]
    split_ifs <;> simp_all

/-- The phase of the turned word is a symmetric sum over crossings. -/
theorem crossingPhase_turnedWord : ∀ (w : BraidWord (n + 1)) (v : Fin (n + 1) → ℂ),
    ADO.crossingPhase (v ∘ Fin.rev) (ADO.turnedWord w) =
      crossingLabelSum (fun x y => (x * y - 1) / 2) w v
  | [], v => rfl
  | (i, b) :: w, v => by
    have hc : coloursAbove (v ∘ Fin.rev) (Fin.rev i) = labelBelow (i, b) v ∘ Fin.rev := by
      obtain ⟨p, rfl⟩ := Fin.rev_surjective (n := n) i
      funext q
      simp only [coloursAbove, labelBelow, Function.comp_apply, ADO.left_rev, ADO.right_rev,
        Fin.rev_rev, Equiv.swap_apply_def, Fin.rev_eq_iff]
      split_ifs <;> simp_all
    rw [ADO.turnedWord, List.map_cons, ADO.crossingPhase, ← ADO.turnedWord, Prod.map_apply, id,
      hc, crossingPhase_turnedWord w, crossingLabelSum]
    obtain ⟨p, rfl⟩ := Fin.rev_surjective (n := n) i
    rw [Function.comp_apply, Function.comp_apply, Fin.rev_rev, ← ADO.left_rev p,
      ← ADO.right_rev p]
    cases b <;> simp <;> ring

theorem turnedWord_turnedWord (w : BraidWord (n + 1)) :
    ADO.turnedWord (ADO.turnedWord w) = w := by
  induction w with
  | nil => rfl
  | cons l w ih => exact congrArg₂ List.cons (Prod.ext (Fin.rev_rev l.1) rfl) ih

end Canon.BraidWord

namespace Canon.BraidGroup

open BraidWord

variable {n : ℕ} {F : SpatialFramedLink}

/-- On a labelled closure the colours come back on top of the turned word. -/
theorem IsLabelledClosure.topColours_eq {A : Type*} {w : BraidWord (n + 1)}
    {f : Fin (n + 1) → Fin F.numComponents} (h : IsLabelledClosure (ofWord w) F f)
    (α : Fin F.numComponents → A) :
    topColours (α ∘ f ∘ Fin.rev) (ADO.turnedWord w) = α ∘ f ∘ Fin.rev := by
  rw [← Function.comp_assoc, topColours_turnedWord, labelThrough_eq_comp_toPerm]
  funext p
  exact congrArg α ((h.apply_eq_iff _ _).2 (Equiv.Perm.SameCycle.refl _ _).apply_left)

/-- **A labelled closed braid at `r = 2`.** -/
theorem IsLabelledClosure.adoInvariant_two {w : BraidWord (n + 1)}
    {f : Fin (n + 1) → Fin F.numComponents} (h : IsLabelledClosure (ofWord w) F f)
    {α : Fin F.numComponents → ℂ} (hα : ∀ j, ∀ k : ℤ, α j ≠ 2 * k + 1) :
    ADO.adoInvariant 2 (α ∘ f ∘ Fin.rev) (ADO.turnedWord w) = -2 * I *
      exp (Real.pi * I / 2 * ∑ j, ∑ k, (α j * α k - 1) / 2 * (F.linkingMatrix j k : ℂ)) *
      w.potentialNumerator (fun p => ADO.alexanderLog (α (f p))) /
        (exp (ADO.alexanderLog (α (f (Fin.last n)))) -
          exp (-ADO.alexanderLog (α (f (Fin.last n))))) := by
  have hc : ∀ j, ADO.alexanderVar (α j) ^ 2 ≠ 1 := fun j hj => by
    rw [ADO.alexanderVar, ← qPow_nat_mul, qPow_eq_one_iff two_ne_zero] at hj
    obtain ⟨k, hk⟩ := hj
    push_cast at hk
    exact hα j (-k) (by push_cast; linear_combination (-1 / 2 : ℂ) * hk)
  have hphase : ADO.crossingPhase (α ∘ f ∘ Fin.rev) (ADO.turnedWord w) =
      ∑ j, ∑ k, (α j * α k - 1) / 2 * (F.linkingMatrix j k : ℂ) := by
    rw [← Function.comp_assoc, crossingPhase_turnedWord,
      h.crossingLabelSum_eq fun x y => by ring]
    simp [zsmul_eq_mul, mul_comm]
  rw [ADO.adoInvariant_two (h.topColours_eq α) (fun p => hc _), hphase, turnedWord_turnedWord,
    Function.comp_apply, Function.comp_apply, Fin.rev_zero, ← ADO.exp_alexanderLog, exp_neg]
  simp only [Function.comp_apply, Fin.rev_rev, qPow]
  push_cast
  ring_nf

end Canon.BraidGroup
