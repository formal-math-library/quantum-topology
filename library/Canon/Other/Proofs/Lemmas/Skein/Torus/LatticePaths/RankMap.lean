import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Integer coordinates that keep an order of angles

Finitely many angles, read modulo `2π`, are sent monotonically to the integers, so that a full
turn becomes `N` steps and the angles become distinct modulo `N`, while the angle `π` stays
strictly between them.
-/

noncomputable section

open Real Set

namespace Canon.Skein.Torus.Lattice

variable (S : Finset ℝ)

/-- The weighted count of the angles of `S`, and `pad` times the angle `π`, up to `x`, read with
their translates by `2π`. -/
def angleRank (pad : ℕ) (x : ℝ) : ℤ :=
  ∑ v ∈ S, ⌊(x - v) / (2 * π)⌋ + pad * ⌊(x - π) / (2 * π)⌋

variable {S} {pad : ℕ}

/-- Adding turns adds multiples of the number of steps in a turn. -/
lemma angleRank_add_turns (x : ℝ) (j : ℤ) :
    angleRank S pad (x + j * (2 * π)) = angleRank S pad x + j * (S.card + pad) := by
  have key : ∀ v : ℝ, ⌊(x + j * (2 * π) - v) / (2 * π)⌋ = ⌊(x - v) / (2 * π)⌋ + j := fun v => by
    rw [show (x + j * (2 * π) - v) / (2 * π) = (x - v) / (2 * π) + j by
      field_simp; ring, Int.floor_add_intCast]
  simp only [angleRank, key, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

/-- The count jumps at a translate of an angle of `S`. -/
lemma angleRank_lt {v x : ℝ} (hv : v ∈ S) {j : ℤ} (h : x < v + j * (2 * π)) :
    angleRank S pad x < angleRank S pad (v + j * (2 * π)) := by
  have key : ∀ w : ℝ, ⌊(x - w) / (2 * π)⌋ ≤ ⌊(v + j * (2 * π) - w) / (2 * π)⌋ := fun w => by
    gcongr
  refine add_lt_add_of_lt_of_le (Finset.sum_lt_sum (fun w _ => key w) ⟨v, hv, ?_⟩)
    (mul_le_mul_of_nonneg_left (key π) (Int.natCast_nonneg pad))
  rw [show (v + j * (2 * π) - v) / (2 * π) = ((j : ℤ) : ℝ) by field_simp; ring, Int.floor_intCast]
  refine Int.floor_lt.2 ?_
  rw [div_lt_iff₀ two_pi_pos]
  linarith

/-- The count jumps by at least `pad` at the angle `π`. -/
lemma angleRank_add_le {x : ℝ} {j : ℤ} (h : x < π + j * (2 * π)) :
    angleRank S pad x + pad ≤ angleRank S pad (π + j * (2 * π)) := by
  have key : ∀ w : ℝ, ⌊(x - w) / (2 * π)⌋ ≤ ⌊(π + j * (2 * π) - w) / (2 * π)⌋ := fun w => by
    gcongr
  have h1 : ⌊(x - π) / (2 * π)⌋ + 1 ≤ j := by
    have : ⌊(x - π) / (2 * π)⌋ < j := Int.floor_lt.2 (by
      rw [div_lt_iff₀ two_pi_pos]; linarith)
    omega
  have h2 : (pad : ℤ) * (⌊(x - π) / (2 * π)⌋ + 1) ≤ pad * j :=
    mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg pad)
  simp only [angleRank]
  rw [show (π + j * (2 * π) - π) / (2 * π) = ((j : ℤ) : ℝ) by field_simp; ring,
    Int.floor_intCast]
  have := Finset.sum_le_sum fun w (_ : w ∈ S) => key w
  linarith

/-- A translate of an angle of `S`. -/
def IsMarkedAngle (S : Finset ℝ) (x : ℝ) : Prop := ∃ v ∈ S, ∃ j : ℤ, x = v + j * (2 * π)

/-- Turning a marked angle gives a marked angle. -/
lemma IsMarkedAngle.add_turns {x : ℝ} (h : IsMarkedAngle S x) (l : ℤ) :
    IsMarkedAngle S (x + l * (2 * π)) := by
  obtain ⟨v, hv, j, rfl⟩ := h
  exact ⟨v, hv, j + l, by push_cast; ring⟩

variable (S) in
/-- The integer coordinate of an angle for `2 * M + 1` steps in a turn. -/
def latticeCoord (M : ℕ) (x : ℝ) : ℤ :=
  angleRank S (2 * M + 1 - S.card) x - angleRank S (2 * M + 1 - S.card) π + M

variable {M : ℕ}

/-- A turn is `2 * M + 1` steps. -/
lemma latticeCoord_add_turns (hM : S.card ≤ 2 * M) (x : ℝ) (j : ℤ) :
    latticeCoord S M (x + j * (2 * π)) = latticeCoord S M x + j * (2 * M + 1 : ℕ) := by
  have hc : (S.card : ℤ) + ((2 * M + 1 - S.card : ℕ) : ℤ) = ((2 * M + 1 : ℕ) : ℤ) := by omega
  rw [latticeCoord, latticeCoord, angleRank_add_turns, hc]
  ring

/-- A marked angle has a larger coordinate than every smaller angle. -/
lemma latticeCoord_lt {x y : ℝ} (hy : IsMarkedAngle S y) (h : x < y) :
    latticeCoord S M x < latticeCoord S M y := by
  obtain ⟨v, hv, j, rfl⟩ := hy
  unfold latticeCoord
  linarith [angleRank_lt (pad := 2 * M + 1 - S.card) hv h]

/-- Marked angles have equal coordinates only when they are equal. -/
lemma latticeCoord_inj {x y : ℝ} (hx : IsMarkedAngle S x) (hy : IsMarkedAngle S y)
    (h : latticeCoord S M x = latticeCoord S M y) : x = y := by
  rcases lt_trichotomy x y with hl | hl | hl
  exacts [absurd h (latticeCoord_lt hy hl).ne, hl, absurd h (latticeCoord_lt hx hl).ne']

/-- Marked angles with congruent coordinates differ by turns. -/
lemma eq_add_turns_of_latticeCoord (hM : S.card ≤ 2 * M) {x y : ℝ} (hx : IsMarkedAngle S x)
    (hy : IsMarkedAngle S y) {j : ℤ}
    (h : latticeCoord S M x = latticeCoord S M y + j * (2 * M + 1 : ℕ)) :
    x = y + j * (2 * π) :=
  latticeCoord_inj hx (hy.add_turns j) (h.trans (latticeCoord_add_turns hM y j).symm)

/-- Marked angles less than a turn apart have coordinates less than a turn apart. -/
lemma latticeCoord_sub_lt (hM : S.card ≤ 2 * M) {x y : ℝ} (hy : IsMarkedAngle S y)
    (h : x < y + 2 * π) : latticeCoord S M x < latticeCoord S M y + (2 * M + 1 : ℕ) := by
  have h1 := latticeCoord_lt (M := M) (hy.add_turns 1) (x := x) (by push_cast; linarith)
  rw [latticeCoord_add_turns hM, one_mul] at h1
  exact h1

/-- Angles below `π` plus turns have coordinates below the centre of that turn. -/
lemma latticeCoord_lt_centre (hM : S.card ≤ 2 * M) {x : ℝ} {j : ℤ} (h : x < π + j * (2 * π)) :
    latticeCoord S M x < (M : ℤ) + j * (2 * M + 1 : ℕ) := by
  have hc : (S.card : ℤ) + ((2 * M + 1 - S.card : ℕ) : ℤ) = ((2 * M + 1 : ℕ) : ℤ) := by omega
  have hp : (1 : ℤ) ≤ ((2 * M + 1 - S.card : ℕ) : ℤ) := by omega
  have h1 := angleRank_add_le (S := S) (pad := 2 * M + 1 - S.card) h
  rw [angleRank_add_turns, hc] at h1
  unfold latticeCoord
  linarith

/-- Marked angles above `π` plus turns have coordinates above the centre of that turn. -/
lemma centre_lt_latticeCoord (hM : S.card ≤ 2 * M) {x : ℝ} (hx : IsMarkedAngle S x) {j : ℤ}
    (h : π + j * (2 * π) < x) : (M : ℤ) + j * (2 * M + 1 : ℕ) < latticeCoord S M x := by
  have h1 := latticeCoord_lt (M := M) hx h
  rw [latticeCoord_add_turns hM] at h1
  simpa [latticeCoord] using h1

end Canon.Skein.Torus.Lattice

end
