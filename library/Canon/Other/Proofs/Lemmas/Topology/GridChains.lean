import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Finsupp.Notation
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fin.VecNotation

/-!
# Cochains of the cubic lattice and chains of the dual lattice

An edge of the lattice `ℤ³` is a point with an axis. The coboundary of a function on edges is its
sum around each square, a function with no coboundary is a gradient, and the function that puts
the coboundary on the dual segment through each square is the sum of the boundaries of the dual
squares of the edges, so a cycle.
-/

noncomputable section

namespace Canon.GridChains

/-- An edge of the cubic lattice, or of the dual lattice: its lower end and its axis. -/
abbrev Edge : Type := (Fin 3 → ℤ) × Fin 3

/-- The unit step along an axis. -/
def step (i : Fin 3) : Fin 3 → ℤ := Pi.single i 1

variable {A : Type*} [AddCommGroup A]

/-- The sum of a function on edges around the square at `v` that turns from axis `i` to `j`. -/
def squareSum (k : Edge → A) (v : Fin 3 → ℤ) (i j : Fin 3) : A :=
  k (v, i) + k (v + step i, j) - k (v + step j, i) - k (v, j)

/-- The sum around a square changes sign with the sense. -/
theorem squareSum_swap (k : Edge → A) (v : Fin 3 → ℤ) (i j : Fin 3) :
    squareSum k v j i = -squareSum k v i j := by
  unfold squareSum; abel

/-- The sums around the six faces of a cube cancel. -/
theorem cube_squareSum (k : Edge → A) (v : Fin 3 → ℤ) (i j l : Fin 3) :
    squareSum k (v + step l) i j - squareSum k v i j +
      (squareSum k (v + step i) j l - squareSum k v j l) +
      (squareSum k (v + step j) l i - squareSum k v l i) = 0 := by
  unfold squareSum
  simp only [add_assoc, add_comm (step l), add_comm (step j) (step i)]
  abel

/-- A sum function of a function on the integers. -/
def prim (f : ℤ → A) (n : ℤ) : A :=
  ∑ x ∈ Finset.Ico 0 n, f x - ∑ x ∈ Finset.Ico n 0, f x

theorem prim_zero (f : ℤ → A) : prim f 0 = 0 := by simp [prim]

theorem prim_succ (f : ℤ → A) (n : ℤ) : prim f (n + 1) - prim f n = f n := by
  rcases le_or_gt 0 n with h | h
  · rw [prim, prim, Finset.Ico_eq_empty_of_le h, Finset.Ico_eq_empty_of_le (by omega : 0 ≤ n + 1),
      show Finset.Ico 0 (n + 1) = insert n (Finset.Ico 0 n) by ext x; simp; omega,
      Finset.sum_insert (by simp)]
    simp
  · rw [prim, prim, Finset.Ico_eq_empty_of_le h.le,
      Finset.Ico_eq_empty_of_le (by omega : n + 1 ≤ (0 : ℤ)),
      show Finset.Ico n 0 = insert n (Finset.Ico (n + 1) 0) by ext x; simp; omega,
      Finset.sum_insert (by simp)]
    simp

/-- A function with the steps of `f` that vanishes at zero is `prim f`. -/
theorem eq_prim {f g : ℤ → A} (h0 : g 0 = 0) (h : ∀ n, g (n + 1) - g n = f n) (n : ℤ) :
    g n = prim f n := by
  induction n using Int.induction_on with
  | zero => rw [h0, prim_zero]
  | succ n ih =>
    have := h n
    rw [← prim_succ f n, sub_eq_iff_eq_add, ih] at this
    rw [this]; abel
  | pred n ih =>
    have := h (-n - 1)
    rw [← prim_succ f (-n - 1), show -(n : ℤ) - 1 + 1 = -n by ring, ih] at this
    exact sub_right_injective this

/-- A function on edges with no sum around any square is a gradient. -/
theorem exists_potential (k : Edge → A) (h : ∀ v i, squareSum k v i (i + 1) = 0) :
    ∃ φ : (Fin 3 → ℤ) → A, ∀ v i, k (v, i) = φ (v + step i) - φ v := by
  refine ⟨fun v => prim (fun x => k (![x, 0, 0], 0)) (v 0) +
    prim (fun y => k (![v 0, y, 0], 1)) (v 1) + prim (fun z => k (![v 0, v 1, z], 2)) (v 2),
    fun v i => ?_⟩
  obtain ⟨x, y, z, rfl⟩ : ∃ x y z, v = ![x, y, z] :=
    ⟨v 0, v 1, v 2, by funext a; fin_cases a <;> rfl⟩
  have hs0 : ∀ a b c : ℤ, ![a, b, c] + step 0 = ![a + 1, b, c] := fun a b c => by
    funext a'; fin_cases a' <;> simp [step]
  have hs1 : ∀ a b c : ℤ, ![a, b, c] + step 1 = ![a, b + 1, c] := fun a b c => by
    funext a'; fin_cases a' <;> simp [step]
  have hs2 : ∀ a b c : ℤ, ![a, b, c] + step 2 = ![a, b, c + 1] := fun a b c => by
    funext a'; fin_cases a' <;> simp [step]
  have h01 : ∀ a b c, k (![a + 1, b, c], 1) - k (![a, b, c], 1) =
      k (![a, b + 1, c], 0) - k (![a, b, c], 0) := fun a b c => by
    have := h ![a, b, c] 0
    rw [show (0 : Fin 3) + 1 = 1 from rfl, squareSum, hs0, hs1] at this
    rw [← sub_eq_zero, ← this]; abel
  have h12 : ∀ a b c, k (![a, b + 1, c], 2) - k (![a, b, c], 2) =
      k (![a, b, c + 1], 1) - k (![a, b, c], 1) := fun a b c => by
    have := h ![a, b, c] 1
    rw [show (1 : Fin 3) + 1 = 2 from rfl, squareSum, hs1, hs2] at this
    rw [← sub_eq_zero, ← this]; abel
  have h20 : ∀ a b c, k (![a + 1, b, c], 2) - k (![a, b, c], 2) =
      k (![a, b, c + 1], 0) - k (![a, b, c], 0) := fun a b c => by
    have := h ![a, b, c] 2
    rw [show (2 : Fin 3) + 1 = 0 from rfl, squareSum, hs0, hs2] at this
    rw [← sub_eq_zero, ← neg_eq_zero.2 this]; abel
  fin_cases i
  · show k (![x, y, z], 0) = _
    have e1 := eq_prim (f := fun b => k (![x, b + 1, 0], 0) - k (![x, b, 0], 0))
      (g := fun b => k (![x, b, 0], 0) - k (![x, 0, 0], 0)) (by simp) (fun n => by abel) y
    have e1' := eq_prim (f := fun b => k (![x, b + 1, 0], 0) - k (![x, b, 0], 0))
      (g := fun b => prim (fun b => k (![x + 1, b, 0], 1)) b - prim (fun b => k (![x, b, 0], 1)) b)
      (by simp [prim_zero]) (fun n => by
        rw [← h01, ← prim_succ (fun b => k (![x + 1, b, 0], 1)) n,
          ← prim_succ (fun b => k (![x, b, 0], 1)) n]
        abel) y
    have e2 := eq_prim (f := fun c => k (![x, y, c + 1], 0) - k (![x, y, c], 0))
      (g := fun c => k (![x, y, c], 0) - k (![x, y, 0], 0)) (by simp) (fun n => by abel) z
    have e2' := eq_prim (f := fun c => k (![x, y, c + 1], 0) - k (![x, y, c], 0))
      (g := fun c => prim (fun c => k (![x + 1, y, c], 2)) c - prim (fun c => k (![x, y, c], 2)) c)
      (by simp [prim_zero]) (fun n => by
        rw [← h20, ← prim_succ (fun c => k (![x + 1, y, c], 2)) n,
          ← prim_succ (fun c => k (![x, y, c], 2)) n]
        abel) z
    simp only [Fin.zero_eta, hs0]
    simp only [Matrix.cons_val]
    have e0 := prim_succ (fun a => k (![a, 0, 0], 0)) x
    rw [← e1'] at e1
    rw [← e2'] at e2
    rw [sub_eq_iff_eq_add] at e0 e1 e2
    rw [e0, e2, e1]
    abel
  · show k (![x, y, z], 1) = _
    have e2 := eq_prim (f := fun c => k (![x, y, c + 1], 1) - k (![x, y, c], 1))
      (g := fun c => k (![x, y, c], 1) - k (![x, y, 0], 1)) (by simp) (fun n => by abel) z
    have e2' := eq_prim (f := fun c => k (![x, y, c + 1], 1) - k (![x, y, c], 1))
      (g := fun c => prim (fun c => k (![x, y + 1, c], 2)) c - prim (fun c => k (![x, y, c], 2)) c)
      (by simp [prim_zero]) (fun n => by
        rw [← h12, ← prim_succ (fun c => k (![x, y + 1, c], 2)) n,
          ← prim_succ (fun c => k (![x, y, c], 2)) n]
        abel) z
    simp only [Fin.mk_one, hs1]
    simp only [Matrix.cons_val]
    have e1 := prim_succ (fun b => k (![x, b, 0], 1)) y
    rw [← e2'] at e2
    rw [sub_eq_iff_eq_add] at e1 e2
    rw [e1, e2]
    abel
  · show k (![x, y, z], 2) = _
    simp only [show (⟨2, by omega⟩ : Fin 3) = 2 from rfl, hs2]
    simp only [Matrix.cons_val]
    have e2 := prim_succ (fun c => k (![x, y, c], 2)) z
    rw [sub_eq_iff_eq_add] at e2
    rw [e2]
    abel

/-- The boundary of the dual square of an edge, as a chain of dual segments; dual points are
named by the lattice points below them. -/
def dualBoundary (e : Edge) : Edge →₀ ℤ :=
  Finsupp.single (e.1 - step (e.2 + 1) - step (e.2 + 2), e.2 + 1) 1 +
    Finsupp.single (e.1 - step (e.2 + 2), e.2 + 2) 1 -
    Finsupp.single (e.1 - step (e.2 + 1), e.2 + 1) 1 -
    Finsupp.single (e.1 - step (e.2 + 1) - step (e.2 + 2), e.2 + 2) 1

/-- The sum of the boundaries of the dual squares, with the values of a function on edges as
coefficients. -/
def dualCycle (k : Edge →₀ ℤ) : Edge →₀ ℤ := k.sum fun e n => n • dualBoundary e

/-- On the segment through a square the dual cycle is the sum around the square. -/
theorem dualCycle_apply (k : Edge →₀ ℤ) (c : Fin 3 → ℤ) (a : Fin 3) :
    dualCycle k (c, a) = squareSum k (c + step a) (a + 1) (a + 2) := by
  induction k using Finsupp.induction_linear with
  | zero => simp [dualCycle, squareSum]
  | add f g hf hg =>
    rw [dualCycle, Finsupp.sum_add_index' (by simp) (by simp [add_smul]), Finsupp.add_apply,
      ← dualCycle, ← dualCycle, hf, hg]
    simp only [squareSum, Finsupp.add_apply]
    ring
  | single e n =>
    obtain ⟨v, i⟩ := e
    rw [dualCycle, Finsupp.sum_single_index (by simp)]
    have ha : ∀ b : Fin 3, b + 2 + 1 = b ∧ b + 1 + 2 = b ∧ b + 1 + 1 = b + 2 ∧ b + 2 + 2 = b +
        1 := by
      decide
    obtain ⟨q1, q2, -, q4⟩ := ha a
    obtain ⟨r1, r2, r3, r4⟩ := ha i
    have s1 : (v - step (i + 1) - step (i + 2), i + 1) = (c, a) ↔
        (v, i) = (c + step a + step (a + 1), a + 2) :=
      ⟨fun h => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        rw [r3, r2]; congr 1; abel,
      fun h => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        rw [q1, q4]; congr 1; abel⟩
    have s2 : (v - step (i + 2), i + 2) = (c, a) ↔ (v, i) = (c + step a, a + 1) :=
      ⟨fun h => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        rw [r1]; congr 1; abel,
      fun h => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        rw [q2]; congr 1; abel⟩
    have s3 : (v - step (i + 1), i + 1) = (c, a) ↔ (v, i) = (c + step a, a + 2) :=
      ⟨fun h => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        rw [r2]; congr 1; abel,
      fun h => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        rw [q1]; congr 1; abel⟩
    have s4 : (v - step (i + 1) - step (i + 2), i + 2) = (c, a) ↔
        (v, i) = (c + step a + step (a + 2), a + 1) :=
      ⟨fun h => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        rw [r1, r4]; congr 1; abel,
      fun h => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        rw [q2, ha a |>.2.2.1]; congr 1; abel⟩
    classical
    simp only [dualBoundary, squareSum, Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.add_apply,
      Finsupp.single_apply, smul_eq_mul, s1, s2, s3, s4]
    split_ifs <;> ring

/-- The ends of a dual cycle cancel against every function on dual points. -/
theorem dualCycle_sum_ends (k : Edge →₀ ℤ) (P : (Fin 3 → ℤ) → A) :
    ((dualCycle k).sum fun s n => n • (P (s.1 + step s.2) - P s.1)) = 0 := by
  let Φ : (Edge →₀ ℤ) →ₗ[ℤ] A :=
    Finsupp.lsum ℕ fun s => LinearMap.toSpanSingleton ℤ A (P (s.1 + step s.2) - P s.1)
  have hΦ : ∀ N : Edge →₀ ℤ, Φ N = N.sum fun s n => n • (P (s.1 + step s.2) - P s.1) := fun N => rfl
  have h1 : ∀ s : Edge, Φ (Finsupp.single s 1) = P (s.1 + step s.2) - P s.1 := fun s => by
    rw [hΦ, Finsupp.sum_single_index (by exact zero_smul ℤ _), one_smul]
  rw [← hΦ, dualCycle, map_finsuppSum]
  refine Finset.sum_eq_zero fun e _ => ?_
  simp only [map_smul, dualBoundary, map_sub, map_add, h1]
  rw [show e.1 - step (e.2 + 1) - step (e.2 + 2) + step (e.2 + 1) = e.1 - step (e.2 + 2) by abel,
    show e.1 - step (e.2 + 2) + step (e.2 + 2) = e.1 by abel,
    show e.1 - step (e.2 + 1) + step (e.2 + 1) = e.1 by abel,
    show e.1 - step (e.2 + 1) - step (e.2 + 2) + step (e.2 + 2) = e.1 - step (e.2 + 1) by abel]
  simp

end Canon.GridChains
