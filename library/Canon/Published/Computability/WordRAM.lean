/-
Structured programs for a random access machine with bounded memory.
-/
import Canon.Computability.RandomAccessMachine
import Canon.Published.Computability.Store
import Canon.Published.Computability.WhileProgram

/-!
# Structured programs for a word RAM

The machine has integer variables and integer arrays.  A program is a WHILE program whose elementary
instructions are assignments `γ ← α ∘ β`, where `∘` is an arithmetic operation, and whose tests
compare two operands.  Every array has a given size, and every memory cell holds only integers up
to a given bound.

* `Published.Computability.WordRAM.Run cap B p s t s'`: the program `p`, started on the store `s`,
  ends with the store `s'` after `t` instructions.
-/

namespace Published.Computability.WordRAM

open Computability.RAM (ArithOp Cmp)

variable {V A : Type*}

/-- A reference to a memory cell: a variable `x`, or an entry `a[i]` of an array, where the index `i`
is an integer constant or a variable. -/
abbrev Ref (V A : Type*) := V ⊕ A × (ℤ ⊕ V)

/-- An operand: an integer constant or a memory cell. -/
abbrev Operand (V A : Type*) := ℤ ⊕ Ref V A

/-- An assignment `γ ← α ∘ β`, which consists of the target `γ`, the arithmetic operation `∘` and
the operands `α` and `β`. -/
abbrev Assignment (V A : Type*) := Ref V A × ArithOp × Operand V A × Operand V A

/-- A comparison of two operands. -/
abbrev Comparison (V A : Type*) := Operand V A × Cmp × Operand V A

/-- The memory cell to which a reference leads: a variable, or an array with an index, which must not
be negative and has to be less than the size of the array. -/
def cell (cap : A → ℕ) (s : Store V A) : Ref V A → Option (V ⊕ A × ℕ)
  | .inl x => some (.inl x)
  | .inr (a, i) =>
    let n := i.elim id s.var
    if 0 ≤ n ∧ n < cap a then some (.inr (a, n.toNat)) else none

/-- The value of an operand. -/
def value (cap : A → ℕ) (s : Store V A) : Operand V A → Option ℤ
  | .inl c => some c
  | .inr r => (cell cap s r).map (Sum.elim s.var fun i => s.arr i.1 i.2)

/-- The store with the new value `v` in one memory cell. -/
def write [DecidableEq V] [DecidableEq A] (s : Store V A) (c : V ⊕ A × ℕ) (v : ℤ) : Store V A where
  var x := if c = .inl x then v else s.var x
  arr a n := if c = .inr (a, n) then v else s.arr a n

/-- The effect of an assignment, whose result must not exceed the bound `B` in absolute value. -/
def assign [DecidableEq V] [DecidableEq A] (cap : A → ℕ) (B : ℤ) :
    Assignment V A → Store V A → Option (Store V A)
  | (γ, op, α, β), s => (value cap s α).bind fun x => (value cap s β).bind fun y =>
    (op.apply x y).bind fun v => (cell cap s γ).bind fun c =>
      if |v| ≤ B then some (write s c v) else none

/-- The truth value of a relation between two integers. -/
def holds (x y : ℤ) : Cmp → Bool
  | .eq => x = y
  | .ne => x ≠ y
  | .lt => x < y
  | .gt => x > y
  | .le => x ≤ y
  | .ge => x ≥ y

/-- The truth value of a comparison. -/
def test (cap : A → ℕ) : Comparison V A → Store V A → Option Bool
  | (α, r, β), s => (value cap s α).bind fun x => (value cap s β).map fun y => holds x y r

/-- The natural semantics of structured programs for a *word RAM*, a random access machine with
bounded memory: the program `p`, started on the store `s`, ends with the store `s'` after `t`
instructions.  The array `a` has the entries `a[0], …, a[cap a - 1]`, and a memory cell can store
the integers `v` with `|v| ≤ B`.  A program breaks off without a result when it refers to an entry
outside an array, divides by zero or stores a number that is too large.

See more: standard notion (Cook and Reckhow, Time bounded random access machines)
See more: standard notion (Fredman and Willard, Surpassing the information theoretic bound with fusion trees)
Convention: the programs are structured, with conditionals and loops instead of jumps; each assignment and each comparison is one instruction and takes one unit of time; division is integer division. -/
def Run [DecidableEq V] [DecidableEq A] (cap : A → ℕ) (B : ℤ) :
    WhileProgram (Assignment V A) (Comparison V A) → Store V A → ℕ → Store V A → Prop :=
  WhileProgram.Run (assign cap B) (test cap)

end Published.Computability.WordRAM
