import Canon.Published.Computability.WordRAM
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# Tests for structured programs on a word RAM

A program that adds up the entries of an array is an example with a known running time.  The numbers
in the memory never exceed the bound, and a larger memory does not change the result.  There is no
result after a division by zero, an access outside an array or an overflow.  The comparisons are
those of the branching instructions of a random access machine.
-/

namespace Published.Computability.WordRAMSanity

open WordRAM Computability.RAM

variable {V A : Type*} [DecidableEq V] [DecidableEq A] {cap : A → ℕ} {B : ℤ} {s : Store V A}

/-- An assignment stores the result of the operation in the cell to which its target refers. -/
theorem assign_eq {γ : Ref V A} {op : ArithOp} {α β : Operand V A} {x y v : ℤ} {c : V ⊕ A × ℕ}
    (hx : value cap s α = some x) (hy : value cap s β = some y) (hv : op.apply x y = some v)
    (hc : cell cap s γ = some c) (hB : |v| ≤ B) :
    assign cap B (γ, op, α, β) s = some (write s c v) := by
  rw [assign, hx, Option.bind_some, hy, Option.bind_some, hv, Option.bind_some, hc,
    Option.bind_some, if_pos hB]

/-- The store with two variables `x` and `i` and one array. -/
def store (x i : ℤ) (a : ℕ → ℤ) : Store Bool Unit := ⟨fun b => cond b x i, fun _ => a⟩

theorem write_x (x i v : ℤ) (a : ℕ → ℤ) : write (store x i a) (.inl true) v = store v i a := by
  ext b
  · cases b <;> rfl
  · rfl

theorem write_i (x i v : ℤ) (a : ℕ → ℤ) : write (store x i a) (.inl false) v = store x v a := by
  ext b
  · cases b <;> rfl
  · rfl

/-- The program `x := 0; i := 0; while i < n do (x := x + a[i]; i := i + 1)`. -/
def sumProgram (n : ℕ) : WhileProgram (Assignment Bool Unit) (Comparison Bool Unit) :=
  .seq (.instr (.inl true, .add, .inl 0, .inl 0)) <|
  .seq (.instr (.inl false, .add, .inl 0, .inl 0)) <|
  .loop (.inr (.inl false), .lt, .inl n) <|
  .seq (.instr (.inl true, .add, .inr (.inl true), .inr (.inr ((), .inr false)))) <|
  .instr (.inl false, .add, .inr (.inl false), .inl 1)

/-- Example. The program adds up the first `n` entries of an array in `3 n + 3` units of time, if
the array is long enough and the partial sums and `n` do not exceed the bound. -/
theorem sumProgram_run {cap : Unit → ℕ} {n : ℕ} (hn : n ≤ cap ()) (hB : n ≤ B) (x i : ℤ)
    (a : ℕ → ℤ) (ha : ∀ m ≤ n, |∑ j ∈ Finset.range m, a j| ≤ B) :
    Run cap B (sumProgram n) (store x i a) (3 * n + 3)
      (store (∑ j ∈ Finset.range n, a j) n a) := by
  have h0 : |(0 : ℤ)| ≤ B := ha 0 (Nat.zero_le n)
  have ht (y m : ℤ) : test cap (.inr (.inl false), .lt, .inl n) (store y m a) =
      some (decide (m < n)) := rfl
  have loop (k m : ℕ) (hm : m + k = n) : Run cap B
      (.loop (.inr (.inl false), .lt, .inl n) <|
        .seq (.instr (.inl true, .add, .inr (.inl true), .inr (.inr ((), .inr false)))) <|
        .instr (.inl false, .add, .inr (.inl false), .inl 1))
      (store (∑ j ∈ Finset.range m, a j) m a) (3 * k + 1)
      (store (∑ j ∈ Finset.range n, a j) n a) := by
    induction k generalizing m with
    | zero =>
      obtain rfl : m = n := hm
      exact .loopFalse (by rw [ht, decide_eq_false (lt_irrefl _)])
    | succ k ih =>
      have hv : value cap (store (∑ j ∈ Finset.range m, a j) m a) (.inr (.inr ((), .inr false))) =
          some (a m) := by
        have h1 : (m : ℤ) < cap () := by omega
        simp [value, cell, store, h1]
      have h1 := assign_eq (B := B) (γ := .inl true) (op := .add) (α := .inr (.inl true))
        (x := ∑ j ∈ Finset.range m, a j) rfl hv rfl rfl
        (by rw [← Finset.sum_range_succ]; exact ha (m + 1) (by omega))
      have h2 := assign_eq (cap := cap) (B := B) (s := store (∑ j ∈ Finset.range (m + 1), a j) m a)
        (γ := .inl false) (op := .add) (α := .inr (.inl false)) (β := .inl 1) (x := m) rfl rfl rfl
        rfl (by rw [abs_of_nonneg] <;> omega)
      rw [write_x, ← Finset.sum_range_succ] at h1
      rw [write_i] at h2
      rw [show 3 * (k + 1) + 1 = 1 + (1 + 1) + (3 * k + 1) by ring]
      exact .loopTrue (by rw [ht, decide_eq_true (by omega)]) (.seq (.instr h1) (.instr h2))
        (ih (m + 1) (by omega))
  have h1 := assign_eq (cap := cap) (B := B) (s := store x i a) (γ := .inl true) (op := .add)
    (α := .inl 0) (β := .inl 0) rfl rfl rfl rfl h0
  have h2 := assign_eq (cap := cap) (B := B) (s := store 0 i a) (γ := .inl false) (op := .add)
    (α := .inl 0) (β := .inl 0) rfl rfl rfl rfl h0
  rw [write_x] at h1
  rw [write_i] at h2
  rw [show 3 * n + 3 = 1 + (1 + (3 * n + 1)) by ring]
  exact .seq (.instr h1) (.seq (.instr h2) (loop n 0 (Nat.zero_add n)))

/-- The program `a[n] := x` stores the value of `x` in the entry `a[n]` and changes nothing else. -/
theorem setEntry_iff {a : A} {n : ℕ} (hn : n < cap a) {x : V} (hx : |s.var x| ≤ B) {t : ℕ}
    {s' : Store V A} :
    Run cap B (.instr (.inr (a, .inl n), .add, .inr (.inl x), .inl 0)) s t s' ↔
      t = 1 ∧ s'.var = s.var ∧ s'.arr a n = s.var x ∧
        ∀ b m, (b, m) ≠ (a, n) → s'.arr b m = s.arr b m := by
  have h : assign cap B (.inr (a, .inl n), .add, .inr (.inl x), .inl 0) s =
      some (write s (.inr (a, n)) (s.var x)) :=
    assign_eq (x := s.var x) (y := 0) rfl rfl (congrArg some (add_zero _)) (by simp [cell, hn]) hx
  have hw : (write s (.inr (a, n)) (s.var x)).arr a n = s.var x := if_pos rfl
  have hw' (b : A) (m : ℕ) (hbm : (b, m) ≠ (a, n)) :
      (write s (.inr (a, n)) (s.var x)).arr b m = s.arr b m :=
    if_neg fun h => hbm (Sum.inr.inj h).symm
  constructor
  · intro hr
    cases hr with
    | instr hs =>
      obtain rfl := Option.some.inj (h.symm.trans hs)
      exact ⟨rfl, rfl, hw, hw'⟩
  · rintro ⟨rfl, h1, h2, h3⟩
    have hs : s' = write s (.inr (a, n)) (s.var x) := by
      refine Store.ext h1 (funext fun b => funext fun m => ?_)
      by_cases hbm : (b, m) = (a, n)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hbm
        exact h2.trans hw.symm
      · exact (h3 b m hbm).trans (hw' b m hbm).symm
    exact .instr (hs ▸ h)

/-- The comparisons are those of the branching instructions of a random access machine: the machine
jumps if the relation holds. -/
theorem step_branch (r : Cmp) (x y : ℤ) (m : ℕ → ℤ) :
    step [.branch r (.const x) (.const y) 2] ⟨0, m⟩ = some ⟨if holds x y r then 2 else 1, m⟩ := by
  cases r <;> rfl

/-- A number that exceeds the bound cannot be stored. -/
theorem assign_eq_none {γ : Ref V A} {op : ArithOp} {α β : Operand V A} {x y v : ℤ}
    (hx : value cap s α = some x) (hy : value cap s β = some y) (hv : op.apply x y = some v)
    (hB : B < |v|) : assign cap B (γ, op, α, β) s = none := by
  rw [assign, hx, Option.bind_some, hy, Option.bind_some, hv, Option.bind_some]
  cases cell cap s γ with
  | none => rfl
  | some c => exact if_neg (not_le.mpr hB)

omit [DecidableEq V] [DecidableEq A] in
/-- An array has no entry beyond its size. -/
theorem value_entry (a : A) (n : ℕ) :
    value cap s (.inr (.inr (a, .inl n))) = if n < cap a then some (s.arr a n) else none := by
  rw [value, cell]
  by_cases h : n < cap a <;> simp [h]

omit [DecidableEq V] [DecidableEq A] in
/-- An array has no entry with a negative index. -/
theorem value_entry_of_neg {a : A} {x : V} (h : s.var x < 0) :
    value cap s (.inr (.inr (a, .inr x))) = none := by
  rw [value, cell]
  exact congrArg _ (if_neg fun h1 => not_lt.mpr h1.1 h)

/-- The program `x := x / 0` breaks off. -/
theorem not_run_div_zero (x : V) (s' : Store V A) (t : ℕ) :
    ¬ Run cap B (.instr (.inl x, .div, .inr (.inl x), .inl 0)) s t s' := by
  intro h
  cases h with
  | instr h => cases h

/-- If all numbers in the store respect the bound, then they still do so after a program. -/
theorem abs_le_of_run {p : WhileProgram (Assignment V A) (Comparison V A)} {s' : Store V A} {t : ℕ}
    (h : Run cap B p s t s') (hs : (∀ x, |s.var x| ≤ B) ∧ ∀ a n, |s.arr a n| ≤ B) :
    (∀ x, |s'.var x| ≤ B) ∧ ∀ a n, |s'.arr a n| ≤ B := by
  induction h with
  | skip s => exact hs
  | @instr i s s' h =>
    simp only [assign, Option.bind_eq_some_iff] at h
    obtain ⟨x, -, y, -, v, -, c, -, h⟩ := h
    split_ifs at h with hv
    obtain rfl := Option.some.inj h
    refine ⟨fun x => ?_, fun a n => ?_⟩
    · change |if c = .inl x then v else s.var x| ≤ B
      split_ifs
      exacts [hv, hs.1 x]
    · change |if c = .inr (a, n) then v else s.arr a n| ≤ B
      split_ifs
      exacts [hv, hs.2 a n]
  | seq hp hq ihp ihq => exact ihq (ihp hs)
  | iteTrue hb hp ih => exact ih hs
  | iteFalse hb hq ih => exact ih hs
  | loopFalse hb => exact hs
  | loopTrue hb hp hl ihp ihl => exact ihl (ihp hs)

omit [DecidableEq V] [DecidableEq A] in
/-- A reference is valid on a machine with larger arrays. -/
theorem cell_mono {cap' : A → ℕ} (hc : ∀ a, cap a ≤ cap' a) {r : Ref V A} {c : V ⊕ A × ℕ}
    (h : cell cap s r = some c) : cell cap' s r = some c := by
  rcases r with x | ⟨a, i⟩
  · exact h
  · rw [cell] at h ⊢
    split_ifs at h with h1
    rwa [if_pos ⟨h1.1, h1.2.trans_le (Int.ofNat_le.mpr (hc a))⟩]

omit [DecidableEq V] [DecidableEq A] in
/-- An operand has the same value on a machine with larger arrays. -/
theorem value_mono {cap' : A → ℕ} (hc : ∀ a, cap a ≤ cap' a) {α : Operand V A} {x : ℤ}
    (h : value cap s α = some x) : value cap' s α = some x := by
  rcases α with c | r
  · exact h
  · obtain ⟨c, h1, h2⟩ := Option.map_eq_some_iff.mp h
    exact Option.map_eq_some_iff.mpr ⟨c, cell_mono hc h1, h2⟩

/-- A program has the same result in the same time on a machine with a larger memory. -/
theorem mono {p : WhileProgram (Assignment V A) (Comparison V A)} {s' : Store V A} {t : ℕ}
    {cap' : A → ℕ} {B' : ℤ} (hc : ∀ a, cap a ≤ cap' a) (hB : B ≤ B') (h : Run cap B p s t s') :
    Run cap' B' p s t s' := by
  have ht {b : Comparison V A} {s : Store V A} {c : Bool} (h : test cap b s = some c) :
      test cap' b s = some c := by
    simp only [WordRAM.test, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
    obtain ⟨x, hx, y, hy, h⟩ := h
    exact ⟨x, value_mono hc hx, y, value_mono hc hy, h⟩
  induction h with
  | skip s => exact .skip s
  | instr h =>
    simp only [assign, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, v, hv, c, h1, h⟩ := h
    split_ifs at h with h2
    obtain rfl := Option.some.inj h
    exact .instr
      (assign_eq (value_mono hc hx) (value_mono hc hy) hv (cell_mono hc h1) (h2.trans hB))
  | seq hp hq ihp ihq => exact .seq ihp ihq
  | iteTrue hb hp ih => exact .iteTrue (ht hb) ih
  | iteFalse hb hq ih => exact .iteFalse (ht hb) ih
  | loopFalse hb => exact .loopFalse (ht hb)
  | loopTrue hb hp hl ihp ihl => exact .loopTrue (ht hb) ihp ihl

end Published.Computability.WordRAMSanity
