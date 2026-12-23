import Canon.Published.Computability.WhileProgram
import Mathlib.Logic.Basic
import Mathlib.Tactic.Ring

/-!
# Tests for WHILE programs

The result and the running time of a program are determined by the state in which it starts.
Sequencing is associative, and the empty program is neutral.  A loop is the same as its unfolding,
with the same running time, and it never ends if its test always succeeds.  Addition by counting is
an example with a known running time.
-/

namespace Published.Computability.WhileProgramSanity

open WhileProgram (Run)

variable {I T S : Type*} {exec : I → S → Option S} {test : T → S → Option Bool}

/-- The final state and the running time are determined by the initial state. -/
theorem result_unique {p : WhileProgram I T} {s s₁ s₂ : S} {t₁ t₂ : ℕ}
    (h₁ : Run exec test p s t₁ s₁) (h₂ : Run exec test p s t₂ s₂) : t₁ = t₂ ∧ s₁ = s₂ := by
  induction h₁ generalizing t₂ s₂ with
  | skip s => cases h₂; exact ⟨rfl, rfl⟩
  | instr h =>
    cases h₂ with
    | instr h' => exact ⟨rfl, Option.some.inj (h.symm.trans h')⟩
  | seq hp hq ihp ihq =>
    cases h₂ with
    | seq hp' hq' =>
      obtain ⟨rfl, rfl⟩ := ihp hp'
      obtain ⟨rfl, rfl⟩ := ihq hq'
      exact ⟨rfl, rfl⟩
  | iteTrue hb hp ih =>
    cases h₂ with
    | iteTrue hb' hp' =>
      obtain ⟨rfl, rfl⟩ := ih hp'
      exact ⟨rfl, rfl⟩
    | iteFalse hb' hp' => rw [hb] at hb'; cases hb'
  | iteFalse hb hp ih =>
    cases h₂ with
    | iteTrue hb' hp' => rw [hb] at hb'; cases hb'
    | iteFalse hb' hp' =>
      obtain ⟨rfl, rfl⟩ := ih hp'
      exact ⟨rfl, rfl⟩
  | loopFalse hb =>
    cases h₂ with
    | loopFalse hb' => exact ⟨rfl, rfl⟩
    | loopTrue hb' hp' hl' => rw [hb] at hb'; cases hb'
  | loopTrue hb hp hl ihp ihl =>
    cases h₂ with
    | loopFalse hb' => rw [hb] at hb'; cases hb'
    | loopTrue hb' hp' hl' =>
      obtain ⟨rfl, rfl⟩ := ihp hp'
      obtain ⟨rfl, rfl⟩ := ihl hl'
      exact ⟨rfl, rfl⟩

/-- A loop is the conditional that runs the body and the loop again if the test succeeds. -/
theorem loop_iff {b : T} {p : WhileProgram I T} {s s' : S} {t : ℕ} :
    Run exec test (.loop b p) s t s' ↔ Run exec test (.ite b (.seq p (.loop b p)) .skip) s t s' := by
  constructor
  · intro h
    cases h with
    | loopFalse hb => exact .iteFalse hb (.skip s)
    | loopTrue hb hp hl => rw [Nat.add_assoc]; exact .iteTrue hb (.seq hp hl)
  · intro h
    cases h with
    | iteTrue hb hp =>
      cases hp with
      | seq hp hl => rw [← Nat.add_assoc]; exact .loopTrue hb hp hl
    | iteFalse hb hq => cases hq; exact .loopFalse hb

/-- Sequencing is associative. -/
theorem seq_assoc {p q r : WhileProgram I T} {s s' : S} {t : ℕ} :
    Run exec test (.seq (.seq p q) r) s t s' ↔ Run exec test (.seq p (.seq q r)) s t s' := by
  constructor
  · intro h
    cases h with
    | seq h hr =>
      cases h with
      | seq hp hq => rw [Nat.add_assoc]; exact .seq hp (.seq hq hr)
  · intro h
    cases h with
    | seq hp h =>
      cases h with
      | seq hq hr => rw [← Nat.add_assoc]; exact .seq (.seq hp hq) hr

/-- The empty program is neutral for sequencing from the left. -/
theorem skip_seq {p : WhileProgram I T} {s s' : S} {t : ℕ} :
    Run exec test (.seq .skip p) s t s' ↔ Run exec test p s t s' := by
  constructor
  · intro h
    cases h with
    | seq h hp => cases h; rwa [Nat.zero_add]
  · intro h
    rw [← Nat.zero_add t]
    exact .seq (.skip s) h

/-- The empty program is neutral for sequencing from the right. -/
theorem seq_skip {p : WhileProgram I T} {s s' : S} {t : ℕ} :
    Run exec test (.seq p .skip) s t s' ↔ Run exec test p s t s' := by
  constructor
  · intro h
    cases h with
    | seq hp h => cases h; exact hp
  · exact fun h => .seq h (.skip s')

/-- After a loop its test fails. -/
theorem test_of_run_loop {b : T} {p : WhileProgram I T} {s s' : S} {t : ℕ}
    (h : Run exec test (.loop b p) s t s') : test b s' = some false := by
  generalize hq : WhileProgram.loop b p = q at h
  induction h with
  | loopFalse hb => cases hq; exact hb
  | loopTrue hb hp hl ihp ihl => exact ihl hq
  | _ => cases hq

/-- The program `while true do p` has no result. -/
theorem not_run_loop {b : T} (hb : ∀ s, test b s = some true) (p : WhileProgram I T) (s s' : S)
    (t : ℕ) : ¬ Run exec test (.loop b p) s t s' := by
  intro h
  have h1 := test_of_run_loop h
  rw [hb] at h1
  cases h1

/-- A program breaks off at an instruction that is undefined. -/
theorem not_run_seq {i : I} {s : S} (h : exec i s = none) (p : WhileProgram I T) (s' : S) (t : ℕ) :
    ¬ Run exec test (.seq (.instr i) p) s t s' := by
  intro h1
  cases h1 with
  | seq h1 h2 =>
    cases h1 with
    | instr h1 => rw [h] at h1; cases h1

/-- The assignments `x := 0`, `x := y + 1` and `x := y - 1` to registers. -/
inductive Assignment
  | zero (x : ℕ)
  | succ (x y : ℕ)
  | pred (x y : ℕ)

/-- The effect of an assignment on the registers. -/
def assign : Assignment → (ℕ → ℕ) → Option (ℕ → ℕ)
  | .zero x, s => some (Function.update s x 0)
  | .succ x y, s => some (Function.update s x (s y + 1))
  | .pred x y, s => some (Function.update s x (s y - 1))

/-- The test `x ≠ y` for two registers. -/
def differ (b : ℕ × ℕ) (s : ℕ → ℕ) : Option Bool := some (s b.1 ≠ s b.2)

/-- Example. In the language of Kfoury, Moll and Arbib the program
`z := 0; while y ≠ z do (x := x + 1; y := y - 1)` adds `y` to `x` in `3 y + 2` units of time. -/
theorem add_run (s : ℕ → ℕ) :
    Run assign differ
      (.seq (.instr (.zero 2)) (.loop (1, 2) (.seq (.instr (.succ 0 0)) (.instr (.pred 1 1)))))
      s (3 * s 1 + 2) (fun i => if i = 0 then s 0 + s 1 else if i = 1 ∨ i = 2 then 0 else s i) := by
  have loop (y : ℕ) (s : ℕ → ℕ) (h1 : s 1 = y) (h2 : s 2 = 0) : Run assign differ
      (.loop (1, 2) (.seq (.instr (.succ 0 0)) (.instr (.pred 1 1)))) s (3 * y + 1)
      (fun i => if i = 0 then s 0 + y else if i = 1 then 0 else s i) := by
    induction y generalizing s with
    | zero =>
      have h : (fun i => if i = 0 then s 0 + 0 else if i = 1 then 0 else s i) = s := by
        funext i
        split_ifs with h h'
        · rw [h, Nat.add_zero]
        · rw [h', h1]
        · rfl
      rw [h]
      exact .loopFalse (by simp [differ, h1, h2])
    | succ y ih =>
      let s' := Function.update (Function.update s 0 (s 0 + 1)) 1 y
      have h := ih s' rfl h2
      have h' : (fun i => if i = 0 then s' 0 + y else if i = 1 then 0 else s' i) =
          fun i => if i = 0 then s 0 + (y + 1) else if i = 1 then 0 else s i := by
        funext i
        by_cases h0 : i = 0
        · simp [s', h0, Nat.add_assoc, Nat.add_comm 1]
        · by_cases h1 : i = 1
          · simp [h1]
          · simp [s', h0, h1]
      rw [h'] at h
      rw [show 3 * (y + 1) + 1 = 1 + (1 + 1) + (3 * y + 1) by ring]
      exact .loopTrue (by simp [differ, h1, h2])
        (.seq (.instr rfl) (.instr (by simp [assign, s', h1]))) h
  have h := loop (s 1) (Function.update s 2 0) rfl rfl
  rw [show 3 * s 1 + 2 = 1 + (3 * s 1 + 1) by ring]
  refine .seq (.instr rfl) ?_
  convert h using 2 with i
  by_cases h2 : i = 2 <;> simp [h2, Function.update]

end Published.Computability.WhileProgramSanity
