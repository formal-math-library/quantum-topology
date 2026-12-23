/-
The framed monodromy of an expression of a framed pure braid.
-/
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.Word
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.BookValue.FramedQuotient

/-!
# The framed monodromy of an expression

The map of the page which belongs to the word and the framings of an expression of a framed pure
braid follows the expression: composites, inverses and conjugates by a half turn of two neighbours
go to composites, inverses and conjugates of maps.

## Main definitions

* `PlanarBook.Monodromy.move b`: the map of the page.

## Main results

* `PlanarBook.Monodromy.move_comp`, `PlanarBook.Monodromy.move_inv`,
  `PlanarBook.Monodromy.move_conj`: the operations.
* `PlanarBook.Monodromy.move_pair`: two neighbours which turn as one ribbon.
-/

open Complex (normSq I)
open Braid DefectTQFT.SurgeryHQFT.OpenBook ReshetikhinTuraev.BookValue

noncomputable section

namespace FurtherProofs.PlanarBook

/-! ### Half turns -/

theorem rot_injective (c : ℂ) (a b φ : ℝ) : Function.Injective (rot c a b φ) :=
  Function.LeftInverse.injective fun p => rot_neg_rot c p a b φ

/-- A half turn carries the turn of a small disc to the turn of the opposite disc. -/
theorem rot_rot_of_exp_eq {c x : ℂ} {a b u v φ : ℝ} (hab : a < b) (hφ : Complex.exp (φ * I) = -1)
    (hx : ∀ q : ℂ, normSq (q - x) ≤ v → normSq (q - c) ≤ a) (huv : u < v) (ψ : ℝ) (q : ℂ) :
    rot c a b φ (rot x u v ψ q) = rot (2 * c - x) u v ψ (rot c a b φ q) := by
  have hc : ∀ q : ℂ, normSq (q - x) ≤ v → rot c a b φ q = 2 * c - q := fun q hq => by
    rw [rot_of_le φ hab (hx q hq), hφ]
    ring
  have hn : ∀ q : ℂ, normSq (2 * c - q - (2 * c - x)) = normSq (q - x) := fun q => by
    rw [← Complex.normSq_neg]
    congr 1
    ring
  by_cases h : normSq (q - x) ≤ v
  · have h' : normSq (rot x u v ψ q - x) ≤ v := by
      rwa [rot, add_sub_cancel_left, Complex.normSq_mul, Complex.normSq_eq_norm_sq,
        Complex.norm_exp_ofReal_mul_I, one_pow, one_mul]
    rw [hc _ h', hc _ h, rot, rot, hn]
    ring
  · rw [rot_of_ge ψ huv (not_le.1 h).le, rot_of_ge ψ huv]
    by_contra hr
    have h₁ : normSq (2 * c - rot c a b φ q - x) < v := by
      rw [← hn]
      simpa using not_le.1 hr
    have h₂ := hc _ h₁.le
    rw [sub_sub_cancel] at h₂
    rw [rot_injective c a b φ h₂] at h₁
    exact h h₁.le

variable {n : ℕ}

theorem turnAngle_not (e : Bool) (s : ℝ) : turnAngle (!e) s = -turnAngle e s := by
  cases e <;> simp [turnAngle]

theorem exp_turnAngle_one (e : Bool) : Complex.exp (turnAngle e 1 * I) = -1 := by
  cases e <;> simp [turnAngle, Complex.exp_neg]

/-- The letter with the other sign turns back. -/
theorem letterTurn_not (i : Fin (n - 1)) (e : Bool) (p : ℂ) :
    letterTurn (i, !e) 1 (letterTurn (i, e) 1 p) = p := by
  have hab : (5 / 8 : ℝ) ^ 2 < (7 / 8) ^ 2 := by norm_num
  have huv : (1 / 10 : ℝ) ^ 2 < (1 / 8) ^ 2 := by norm_num
  have h (x : ℂ) (hx : ‖x - centre (i, e)‖ = 1 / 2) (q : ℂ)
      (hq : normSq (q - x) ≤ (1 / 8 : ℝ) ^ 2) :
      normSq (q - centre (i, e)) ≤ (5 / 8 : ℝ) ^ 2 := by
    rw [Complex.normSq_eq_norm_sq] at hq ⊢
    have h₁ := abs_le_of_sq_le_sq hq (by norm_num)
    have h₂ := norm_add_le (q - x) (x - centre (i, e))
    rw [sub_add_sub_cancel] at h₂
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith [abs_le.1 h₁]) 2
  have h₀ := rot_rot_of_exp_eq hab (exp_turnAngle_one e)
    (h (i.val : ℂ) (by rw [centre]; norm_num)) huv (turnAngle e 1)
  have h₁ := rot_rot_of_exp_eq hab (exp_turnAngle_one e)
    (h ((i.val + 1 : ℕ) : ℂ) (by rw [centre]; push_cast; norm_num)) huv (turnAngle e 1)
  have e₀ : 2 * centre (i, e) - (i.val : ℂ) = ((i.val + 1 : ℕ) : ℂ) := by
    rw [centre]; push_cast; ring
  have e₁ : 2 * centre (i, e) - ((i.val + 1 : ℕ) : ℂ) = (i.val : ℂ) := by
    rw [centre]; push_cast; ring
  rw [e₀] at h₀
  rw [e₁] at h₁
  have hneg (c q : ℂ) (u v φ : ℝ) : rot c u v φ (rot c u v (-φ) q) = q := by
    simpa using rot_neg_rot c q u v (-φ)
  simp only [letterTurn, turnAngle_not, neg_neg]
  change rot (centre (i, e)) _ _ _ _ = p
  rw [← h₀, hneg, ← h₁, hneg, rot_neg_rot]

/-! ### Words -/

theorem monodromy_cons (a : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) (p : ℂ) :
    monodromy (a :: w) p = monodromy w (letterTurn a 1 p) := by
  have h : (w.length : ℝ) ≤ (a :: w).length - 1 := by simp
  rw [monodromy, turn, turn_of_length_le w h, monodromy]
  simp only [letterTurn, turnAngle_of_one_le a.2 (s := (a :: w).length) (by simp)]

theorem monodromy_append : ∀ (w w' : List (Fin (n - 1) × Bool)) (p : ℂ),
    monodromy (w ++ w') p = monodromy w' (monodromy w p)
  | [], _, _ => rfl
  | a :: w, w', p => by
    rw [List.cons_append, monodromy_cons, monodromy_append w, monodromy_cons]

theorem monodromy_invRev : ∀ (w : List (Fin (n - 1) × Bool)) (p : ℂ),
    monodromy (FreeGroup.invRev w) (monodromy w p) = p
  | [], _ => rfl
  | a :: w, p => by
    rw [FreeGroup.invRev_cons, monodromy_append, monodromy_cons a w, monodromy_invRev w]
    exact (monodromy_cons (a.1, !a.2) [] _).trans (letterTurn_not a.1 a.2 p)

/-- The holes turn before the braid as after it. -/
theorem holeTurn_monodromy (κ : Fin n → ℤ) (w : List (Fin (n - 1) × Bool)) (p : ℂ) :
    holeTurn κ 1 (monodromy w p) = monodromy w (holeTurn (κ ∘ strandPerm w) 1 p) := by
  by_cases h : ∃ k : Fin n, ‖p - k.val‖ < 1 / 12
  · obtain ⟨k, hk⟩ := h
    have hk' : ‖p - k.val‖ ≤ 1 / 10 := by linarith
    have e := turn_length_sub_slot (w := w) hk'
    have e' : ‖monodromy w p - (strandPerm w k).val‖ = ‖p - k.val‖ := by
      rw [e, add_sub_cancel_left]
    rw [holeTurn_of_near κ (k := strandPerm w k) (by linarith), e',
      turn_length_sub_slot (k := k) ((norm_holeTurn_sub _ (by linarith)).trans_le hk'),
      holeTurn_of_near _ (k := k) (by linarith), e]
    simp [turnFactor]
  · push Not at h
    rw [holeTurn_of_far _ h, holeTurn_of_far κ fun j => ?_]
    by_contra hj
    have := exists_slot_of_monodromy_near (w := w) (p := p) (j := j) (by linarith)
    linarith [h ((strandPerm w).symm j)]

/-- Turning the holes twice. -/
theorem holeTurn_add (κ κ' : Fin n → ℤ) (p : ℂ) :
    holeTurn (κ + κ') 1 p = holeTurn κ 1 (holeTurn κ' 1 p) := by
  by_cases h : ∃ k : Fin n, ‖p - k.val‖ < 1 / 12
  · obtain ⟨k, hk⟩ := h
    have e := norm_holeTurn_sub κ' (t := 1) (p := p) (k := k) (by linarith)
    rw [holeTurn_of_near κ (k := k) (by linarith), e, holeTurn_of_near κ' (k := k) (by linarith),
      holeTurn_of_near _ (k := k) (by linarith), add_sub_cancel_left, ← mul_assoc]
    congr 2
    rw [turnFactor, turnFactor, turnFactor, ← Complex.exp_add]
    congr 1
    push_cast [Pi.add_apply]
    ring
  · push Not at h
    rw [holeTurn_of_far _ h, holeTurn_of_far κ' h, holeTurn_of_far κ h]

/-! ### Expressions -/

namespace Monodromy

variable {n : ℕ} (b c : Monodromy n) (i : Fin n) (p : ℂ)

/-- The map of the page which belongs to an expression. -/
abbrev move : ℂ → ℂ :=
  framedMonodromy b.word b.framing

/-- The map of the page of two neighbours which turn as one ribbon. -/
theorem move_pair : move (pair i) p = letterTurn (letter i true) 1 (letterTurn (letter i true) 1
    (holeTurn (Pi.single i.castSucc 1 + Pi.single i.succ 1) 1 p)) :=
  (monodromy_cons _ _ _).trans (monodromy_cons _ _ _)

/-- The map of the page of a composite. -/
theorem move_comp : move (comp b c) p = move c (move b p) := by
  have h := holeTurn_monodromy c.framing b.word (holeTurn b.framing 1 p)
  rw [strandPerm_word] at h
  change monodromy (b.word ++ c.word) (holeTurn (b.framing + c.framing) 1 p) =
    monodromy c.word (holeTurn c.framing 1 (monodromy b.word (holeTurn b.framing 1 p)))
  rw [h, monodromy_append, add_comm b.framing, holeTurn_add]
  rfl

/-- The map of the page of an inverse. -/
theorem move_inv : Function.LeftInverse (move (inv b)) (move b) := fun p => by
  rw [← move_comp]
  change monodromy (b.word ++ FreeGroup.invRev b.word) (holeTurn (b.framing + -b.framing) 1 p) = p
  rw [monodromy_append, monodromy_invRev, add_neg_cancel]
  simp [holeTurn, turnFactor]

/-- The map of the page of a conjugate by a half turn. -/
theorem move_conj : letterTurn (letter i true) 1 (move (conj i b) p) =
    move b (letterTurn (letter i true) 1 p) := by
  have h := holeTurn_monodromy b.framing [letter i true] p
  rw [monodromy_cons, monodromy_cons, strandPerm_cons, strandPerm_nil, one_mul] at h
  change letterTurn (letter i true) 1 (monodromy (letter i true :: (b.word ++ [letter i false]))
    (holeTurn (b.framing ∘ Equiv.swap i.castSucc i.succ) 1 p)) =
      monodromy b.word (holeTurn b.framing 1 (letterTurn (letter i true) 1 p))
  rw [monodromy_cons, monodromy_append, monodromy_cons]
  exact (letterTurn_not (n := n + 1) i false _).trans (congrArg (monodromy b.word) h.symm)

end Monodromy

end FurtherProofs.PlanarBook
