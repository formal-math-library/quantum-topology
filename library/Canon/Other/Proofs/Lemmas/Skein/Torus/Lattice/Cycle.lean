import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Lattice cycles on the torus

A crossingless rectilinear diagram on the torus is a family of cycles of the square lattice
`ℤ × ℤ`, read modulo the periods `N`. A cycle is given by one lift of its vertices, which repeats
up to the translation `shift` after `length` steps.
-/

namespace Canon.Skein.Torus.Lattice

/-- Congruence of lattice points modulo the periods `N` of the two coordinates. -/
def Cong (N p q : ℤ × ℤ) : Prop := N.1 ∣ p.1 - q.1 ∧ N.2 ∣ p.2 - q.2

namespace Cong

variable {N p q r p' q' : ℤ × ℤ}

/-- Congruence is reflexive. -/
@[refl] lemma refl (p : ℤ × ℤ) : Cong N p p := ⟨by simp, by simp⟩

/-- Congruence is symmetric. -/
@[symm] lemma symm (h : Cong N p q) : Cong N q p := by
  constructor
  · simpa using h.1.neg_right
  · simpa using h.2.neg_right

/-- Congruence is transitive. -/
@[trans] lemma trans (h : Cong N p q) (h' : Cong N q r) : Cong N p r := by
  constructor
  · simpa using dvd_add h.1 h'.1
  · simpa using dvd_add h.2 h'.2

/-- Congruences add. -/
lemma add (h : Cong N p q) (h' : Cong N p' q') : Cong N (p + p') (q + q') := by
  constructor
  · simpa [add_sub_add_comm] using dvd_add h.1 h'.1
  · simpa [add_sub_add_comm] using dvd_add h.2 h'.2

/-- Congruences subtract. -/
lemma sub (h : Cong N p q) (h' : Cong N p' q') : Cong N (p - p') (q - q') := by
  constructor
  · simpa [sub_sub_sub_comm] using dvd_sub h.1 h'.1
  · simpa [sub_sub_sub_comm] using dvd_sub h.2 h'.2

/-- Congruence with the difference. -/
lemma sub_zero_iff : Cong N (p - q) 0 ↔ Cong N p q := by simp [Cong]

end Cong

/-- A unit step of the lattice. -/
def IsStep (d : ℤ × ℤ) : Prop := d = (1, 0) ∨ d = (-1, 0) ∨ d = (0, 1) ∨ d = (0, -1)

/-- Two perpendicular unit steps. -/
def IsFrame (e f : ℤ × ℤ) : Prop := IsStep e ∧ IsStep f ∧ e.1 * f.1 + e.2 * f.2 = 0

/-- The periods leave room for a unit step in both directions: both are at least three. -/
def IsWide (N : ℤ × ℤ) : Prop := 3 ≤ N.1 ∧ 3 ≤ N.2

/-- The negative of a unit step is a unit step. -/
lemma IsStep.neg {d : ℤ × ℤ} (h : IsStep d) : IsStep (-d) := by
  rcases h with rfl | rfl | rfl | rfl <;> simp [IsStep]

/-- A unit step is not zero. -/
lemma IsStep.ne_zero {d : ℤ × ℤ} (h : IsStep d) : d ≠ 0 := by
  rcases h with rfl | rfl | rfl | rfl <;> simp

/-- A unit step is not its own negative. -/
lemma IsStep.ne_neg {d : ℤ × ℤ} (h : IsStep d) : d ≠ -d := by
  rcases h with rfl | rfl | rfl | rfl <;> simp

namespace IsFrame

variable {e f : ℤ × ℤ}

/-- The first vector of a frame may be turned round. -/
lemma neg_left (h : IsFrame e f) : IsFrame (-e) f :=
  ⟨h.1.neg, h.2.1, by have := h.2.2; simp only [Prod.fst_neg, Prod.snd_neg, neg_mul]; omega⟩

/-- The second vector of a frame may be turned round. -/
lemma neg_right (h : IsFrame e f) : IsFrame e (-f) :=
  ⟨h.1, h.2.1.neg, by have := h.2.2; simp only [Prod.fst_neg, Prod.snd_neg, mul_neg]; omega⟩

/-- The two vectors of a frame may be exchanged. -/
lemma swap (h : IsFrame e f) : IsFrame f e :=
  ⟨h.2.1, h.1, by have := h.2.2; simp only [mul_comm f.1, mul_comm f.2]; omega⟩

/-- A unit step is one of the four vectors of a frame. -/
lemma step_eq (h : IsFrame e f) {d : ℤ × ℤ} (hd : IsStep d) :
    d = e ∨ d = -e ∨ d = f ∨ d = -f := by
  obtain ⟨he, hf, h0⟩ := h
  rcases he with rfl | rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl | rfl <;>
    first
    | (exfalso; simp at h0; done)
    | (rcases hd with rfl | rfl | rfl | rfl <;> simp)

/-- Every unit step completes to a frame. -/
lemma exists_frame {f : ℤ × ℤ} (hf : IsStep f) : ∃ e, IsFrame e f :=
  ⟨(f.2, f.1), by rcases hf with rfl | rfl | rfl | rfl <;> simp [IsStep],
    hf, by rcases hf with rfl | rfl | rfl | rfl <;> simp⟩

/-- Wide periods separate congruent unit steps. -/
lemma eq_of_cong {N d d' : ℤ × ℤ} (hN : IsWide N) (hd : IsStep d) (hd' : IsStep d')
    (h : Cong N d d') : d = d' := by
  have aux : ∀ {n D : ℤ}, 3 ≤ n → n ∣ D → -2 ≤ D → D ≤ 2 → D = 0 := fun hn h ha hb =>
    Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 ⟨by omega, by omega⟩)
  have h1 := aux hN.1 h.1
  have h2 := aux hN.2 h.2
  rcases hd with rfl | rfl | rfl | rfl <;> rcases hd' with rfl | rfl | rfl | rfl <;>
    simp only [Prod.ext_iff] at * <;> omega

/-- Wide periods: the sum of the vectors of a frame is not congruent to zero. -/
lemma not_cong_add {N : ℤ × ℤ} (hN : IsWide N) (h : IsFrame e f) : ¬Cong N (e + f) 0 := by
  intro hc
  have h' := eq_of_cong hN h.1 h.2.1.neg (Cong.sub_zero_iff.1 (by simpa using hc))
  have := h.2.2
  subst h'
  rcases h.2.1 with rfl | rfl | rfl | rfl <;> simp at this

end IsFrame

/-- A cycle of the lattice modulo `N`: unit steps without turning back, with no vertex met twice.
-/
@[ext]
structure Cycle (N : ℤ × ℤ) where
  /-- The number of steps after which the cycle closes. -/
  length : ℕ
  /-- The vertices of one lift. -/
  point : ℤ → ℤ × ℤ
  /-- The translation by which the lift repeats. -/
  shift : ℤ × ℤ
  length_pos : 0 < length
  shift_cong : Cong N shift 0
  periodic : ∀ i, point (i + length) = point i + shift
  step : ∀ i, IsStep (point (i + 1) - point i)
  injective : ∀ i j, Cong N (point i) (point j) → ∃ k : ℤ, i = j + k * length
  no_backtrack : ∀ i, point (i + 2) ≠ point i

namespace Cycle

variable {N : ℤ × ℤ} (C : Cycle N)

/-- The lift repeats after every multiple of the length. -/
lemma point_add_mul (i k : ℤ) : C.point (i + k * C.length) = C.point i + k • C.shift := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show i + ((k : ℤ) + 1) * C.length = i + (k : ℤ) * C.length + C.length by ring,
      C.periodic, ih, add_smul, one_smul, add_assoc]
  | pred k ih =>
    have := C.periodic (i + (-(k : ℤ) - 1) * C.length)
    rw [show i + (-(k : ℤ) - 1) * C.length + C.length = i + -(k : ℤ) * C.length by ring, ih] at this
    rw [sub_smul, one_smul, ← add_sub_assoc, this, add_sub_cancel_right]

/-- Congruent vertices of a cycle differ by a multiple of the shift, and so do their successors. -/
lemma sub_eq_of_cong {i j : ℤ} (h : Cong N (C.point i) (C.point j)) (m : ℤ) :
    ∃ k : ℤ, i = j + k * C.length ∧ C.point (i + m) = C.point (j + m) + k • C.shift := by
  obtain ⟨k, rfl⟩ := C.injective i j h
  exact ⟨k, rfl, by rw [← C.point_add_mul]; congr 1; ring⟩

/-- A translate of a vertex is congruent to it. -/
lemma cong_add_smul (p : ℤ × ℤ) (k : ℤ) : Cong N (p + k • C.shift) p := by
  have h := C.shift_cong
  constructor <;> simp
  · exact (by simpa using h.1 : N.1 ∣ C.shift.1).mul_left k
  · exact (by simpa using h.2 : N.2 ∣ C.shift.2).mul_left k

/-- Congruent vertices have congruent neighbours. -/
lemma cong_succ {i j : ℤ} (h : Cong N (C.point i) (C.point j)) (m : ℤ) :
    Cong N (C.point (i + m)) (C.point (j + m)) := by
  obtain ⟨k, -, hk⟩ := C.sub_eq_of_cong h m
  rw [hk]
  exact C.cong_add_smul _ k

/-- Congruent vertices are left by equal steps. -/
lemma step_congr {i j : ℤ} (h : Cong N (C.point i) (C.point j)) (m : ℤ) :
    C.point (i + m) - C.point i = C.point (j + m) - C.point j := by
  obtain ⟨k, hk₀, hk⟩ := C.sub_eq_of_cong h m
  rw [hk, hk₀, C.point_add_mul]
  abel

/-- Steps repeat. -/
lemma step_add_mul (i k m : ℤ) :
    C.point (i + k * C.length + m) - C.point (i + k * C.length) = C.point (i + m) - C.point i := by
  rw [show i + k * C.length + m = i + m + k * C.length by ring, C.point_add_mul, C.point_add_mul]
  abel

/-- A cycle is a square: four steps and no translation. -/
def IsSquare : Prop := C.length = 4 ∧ C.shift = 0

/-- A cycle is a staircase: its steps take only two perpendicular values. -/
def IsStaircase : Prop :=
  ∃ a b, IsFrame a b ∧ ∀ i, C.point (i + 1) - C.point i = a ∨ C.point (i + 1) - C.point i = b

/-- The doubled midpoint `m` is that of an edge of the cycle. -/
def HasSide (m : ℤ × ℤ) : Prop := ∃ i, Cong (N + N) (C.point i + C.point (i + 1)) m

/-- A turn round: a step `-f`, then `L` steps `e`, then a step `f`. The base is the run of `L`
steps; the strip is the row of `L` unit squares on the side `f` of it. -/
structure IsTurn (j : ℤ) (e f : ℤ × ℤ) (L : ℕ) : Prop where
  frame : IsFrame e f
  pos : 0 < L
  base : ∀ k : ℕ, k ≤ L → C.point (j + 1 + k) = C.point j - f + (k : ℤ) • e
  last : C.point (j + L + 2) = C.point j + (L : ℤ) • e

/-- No vertex of the cycle lies strictly inside the row that closes the strip of a turn. -/
def IsFree (j : ℤ) (e : ℤ × ℤ) (L : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → k < L → ∀ i, ¬Cong N (C.point i) (C.point j + (k : ℤ) • e)

/-- The doubled centre of the square number `k` in the strip of a turn. -/
def stripCentre (j : ℤ) (e f : ℤ × ℤ) (k : ℕ) : ℤ × ℤ :=
  C.point j + C.point j - f + (2 * (k : ℤ) + 1) • e

end Cycle

/-- A square, given by its doubled centre, contains one of the holes. -/
def Blocked (N : ℤ × ℤ) (H : Set (ℤ × ℤ)) (c : ℤ × ℤ) : Prop := ∃ h ∈ H, Cong (N + N) h c

/-- A corner is flipped across the square that it spans, to a free point, when no hole lies in
that square. -/
def Flips {N : ℤ × ℤ} (H : Set (ℤ × ℤ)) (C C' : Cycle N) : Prop :=
  ∃ i₀ : ℤ, C.point (i₀ + 1) - C.point i₀ ≠ C.point i₀ - C.point (i₀ - 1) ∧
    (∀ i, ¬Cong N (C.point i) (C.point (i₀ - 1) + C.point (i₀ + 1) - C.point i₀)) ∧
    ¬Blocked N H (C.point (i₀ - 1) + C.point (i₀ + 1)) ∧
    C'.length = C.length ∧ C'.shift = C.shift ∧
    (∀ i, (C.length : ℤ) ∣ i - i₀ →
      C'.point i = C.point (i - 1) + C.point (i + 1) - C.point i) ∧
    ∀ i, ¬(C.length : ℤ) ∣ i - i₀ → C'.point i = C.point i

/-- A turn of one step round a square without a hole is pulled straight, which shortens the cycle
by two. -/
def Reduces {N : ℤ × ℤ} (H : Set (ℤ × ℤ)) (C C' : Cycle N) : Prop :=
  ∃ j e f, C.IsTurn j e f 1 ∧ ¬Blocked N H (C.stripCentre j e f 0) ∧
    C'.length + 2 = C.length ∧ C'.shift = C.shift ∧ C'.point 0 = C.point j ∧
    ∀ k : ℕ, 0 < k → k ≤ C'.length → C'.point k = C.point (j + k + 2)

/-- A move of cycles across one square without a hole. -/
def Moves {N : ℤ × ℤ} (H : Set (ℤ × ℤ)) (C C' : Cycle N) : Prop := Flips H C C' ∨ Reduces H C C'

end Canon.Skein.Torus.Lattice
