import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Layered

/-!
# Ramps, vertical strands and short rows

Functions of the height that rise smoothly from zero to one between two heights, the strands at a
constant place, and rows of few strands.

## Main definitions

* `Canon.Skein.heightRamp`: the ramp.
* `Canon.Skein.StepStrand.vertical`: a strand at a constant place.
-/

noncomputable section

open Set Real
open scoped ContDiff

namespace Canon.Skein

universe u

/-- The smooth rise from zero to one between the heights `a` and `b`. -/
def heightRamp (a b y : ℝ) : ℝ := smoothTransition ((y - a) / (b - a))

variable {a b y : ℝ}

/-- A ramp is smooth. -/
@[fun_prop]
lemma contDiff_heightRamp (a b : ℝ) : ContDiff ℝ ∞ (heightRamp a b) :=
  smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

/-- A ramp lies between zero and one. -/
lemma heightRamp_mem (a b y : ℝ) : heightRamp a b y ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- Below its bottom a ramp is zero. -/
lemma heightRamp_of_le (hab : a < b) (h : y ≤ a) : heightRamp a b y = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- Above its top a ramp is one. -/
lemma heightRamp_of_ge (hab : a < b) (h : b ≤ y) : heightRamp a b y = 1 :=
  smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

/-- In the middle a ramp is a half. -/
lemma heightRamp_middle (hab : a < b) : heightRamp a b ((a + b) / 2) = 1 / 2 := by
  have : b - a ≠ 0 := (sub_pos.2 hab).ne'
  rw [heightRamp, show ((a + b) / 2 - a) / (b - a) = 1 / 2 by field_simp; ring,
    Canon.smoothTransition_half]

/-- Below the middle a ramp is less than a half. -/
lemma heightRamp_lt_half (hab : a < b) (h : y < (a + b) / 2) : heightRamp a b y < 1 / 2 :=
  Canon.smoothTransition_lt_half ((div_lt_iff₀ (sub_pos.2 hab)).2 (by linarith))

/-- Above the middle a ramp is more than a half. -/
lemma half_lt_heightRamp (hab : a < b) (h : (a + b) / 2 < y) : 1 / 2 < heightRamp a b y := by
  set x := (y - a) / (b - a) with hx
  have h1 : 1 - x < 1 / 2 := by
    have : 1 / 2 < x := (lt_div_iff₀ (sub_pos.2 hab)).2 (by linarith)
    linarith
  have h2 := Canon.smoothTransition_lt_half h1
  have h3 : smoothTransition (1 - x) = 1 - smoothTransition x := by
    have h' := (smoothTransition.pos_denom x).ne'
    simp only [smoothTransition, sub_sub_cancel]
    rw [one_sub_div h', add_comm (expNegInvGlue (1 - x))]
    ring_nf
  show 1 / 2 < smoothTransition x
  linarith

/-- Outside its interval a ramp is flat. -/
lemma deriv_heightRamp (hab : a < b) (h : y ≤ a ∨ b ≤ y) : deriv (heightRamp a b) y = 0 := by
  have hd := (sub_pos.2 hab)
  have h1 : deriv smoothTransition ((y - a) / (b - a)) = 0 :=
    Canon.deriv_smoothTransition_eq_zero (h.imp
      (fun h => div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)
      fun h => (one_le_div hd).2 (by linarith))
  have h2 := ((smoothTransition.contDiff (n := 1)).differentiable (by simp)
    ((y - a) / (b - a))).hasDerivAt.comp y (((hasDerivAt_id' y).sub_const a).div_const (b - a))
  refine h2.deriv.trans ?_
  rw [h1, zero_mul]

/-- A constant and two ramps, with factors. -/
def twoRamps (c d a b e a' b' y : ℝ) : ℝ := c + d * heightRamp a b y + e * heightRamp a' b' y

/-- Two ramps make a smooth function. -/
lemma contDiff_twoRamps (c d a b e a' b' : ℝ) : ContDiff ℝ ∞ (twoRamps c d a b e a' b') :=
  (contDiff_const.add (contDiff_const.mul (contDiff_heightRamp a b))).add
    (contDiff_const.mul (contDiff_heightRamp a' b'))

/-- Outside the intervals of both ramps the function is flat. -/
lemma deriv_twoRamps {c d e a' b' : ℝ} (hab : a < b) (hab' : a' < b') (h : y ≤ a ∨ b ≤ y)
    (h' : y ≤ a' ∨ b' ≤ y) : deriv (twoRamps c d a b e a' b') y = 0 := by
  have h₁ := (((contDiff_heightRamp a b).differentiable (by simp) y).hasDerivAt.const_mul d)
  have h₂ := (((contDiff_heightRamp a' b').differentiable (by simp) y).hasDerivAt.const_mul e)
  refine ((h₁.const_add c).fun_add h₂).deriv.trans ?_
  rw [deriv_heightRamp hab h, deriv_heightRamp hab' h', mul_zero, mul_zero, add_zero]

variable {κ : Type u}

/-- The strand at the place `c` from the height `lo` to the height `hi`. -/
def StepStrand.vertical (e : TangleEnd κ) {ν : ℝ} (hν : 0 < ν) (c : ℝ) {lo hi : ℝ}
    (h : lo < hi) : StepStrand κ where
  colour := e.1
  up := e.2
  lo := lo
  hi := hi
  width := ν
  x _ := c
  w _ := 0
  lo_lt_hi := h
  width_pos := hν
  smooth_x := contDiff_const
  smooth_w := contDiff_const
  flat_lo := ⟨deriv_const _ _, deriv_const _ _⟩
  flat_hi := ⟨deriv_const _ _, deriv_const _ _⟩

variable {ι : Type*} {S : ι → StepStrand κ}

/-- The empty row. -/
lemma isRow_nil (k : Fin ([] : List (TangleEnd κ)).length → ι) (a b : ℝ) :
    IsRow S ([] : List (TangleEnd κ)).get k a b :=
  ⟨fun i => i.elim0, fun i => i.elim0⟩

/-- A row with a strand added on its left. -/
lemma IsRow.cons {e : TangleEnd κ} {l : List (TangleEnd κ)} {k : Fin l.length → ι} {a b : ℝ}
    {i : ι} (hk : IsRow S l.get k a b) (hi : (S i).tip = e ∧ (S i).lo ≤ a ∧ b ≤ (S i).hi)
    (hlt : ∀ j, ∀ y ∈ Icc a b, (S i).x y < (S (k j)).x y) :
    IsRow S (e :: l).get (Fin.cons i k : Fin (l.length + 1) → ι) a b := by
  refine ⟨Fin.cases hi hk.1, Fin.cases (Fin.cases (fun h => absurd h (lt_irrefl _))
    fun j _ y hy => hlt j y hy) fun j => Fin.cases (fun h => absurd h (Fin.not_lt_zero _))
      fun j' h y hy => hk.2 j j' (Fin.succ_lt_succ_iff.1 h) y hy⟩

end Canon.Skein

end
