import Canon.TangleGeneral.Generation.Proofs.Pair.Crossing
import Canon.TangleGeneral.Generation.Proofs.Pair.DataDeform
import Canon.TangleGeneral.Generation.Proofs.Pair.Standard
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# The centre and the excess of pair data

Pair data have a centre, the horizontal position at time `0`, in their cell, and an excess, the
sum of the inverse distances of the two outer crossings from `0`. Both are smooth, depend on the
data up to agreement and commute with maps of vertices; the half width of the standard cubic for
them ends before both crossings.

## Main definitions

* `TangleGeneral.Generation.PairData.centre`, `excess`.
* `TangleGeneral.Generation.PairData.velocityMarked`: the data marked by the velocities.

## Main results

* `TangleGeneral.Generation.PairData.halfWidth_le_crossings`: the bound.
-/

open Set Filter HigherBord
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Generation.PairData

variable {k l m : ℕ} {kk : Fin (k + 1) → ℕ} {c : ∀ i, Fin (kk i)} (D : PairData kk c l)

/-- The horizontal position at time `0`. -/
def centre (s : ExtSimplex l) : Fin k → ℝ :=
  fun i ↦ D.arc.path (0, s.1) i.castSucc

/-- The crossing of the middle level below the gap. -/
def leftCrossing (s : ExtSimplex l) : ℝ :=
  D.arc.leftMark (botLevel D.I) (fun s ↦ gapLo D.I c s (Fin.last k)) s

/-- The crossing of the middle level above the gap. -/
def rightCrossing (s : ExtSimplex l) : ℝ :=
  D.arc.rightMark (fun s ↦ gapHi D.I c s (Fin.last k)) (topLevel D.I) s

/-- The sum of the inverse distances of the two crossings from `0`. -/
def excess (s : ExtSimplex l) : ℝ :=
  (-D.leftCrossing s)⁻¹ + (D.rightCrossing s)⁻¹

/-- The centre is in the cell. -/
theorem inCell_centre (s : ExtSimplex l) : InCell D.I c D.centre s :=
  D.cell s 0 (D.arc.zero_mem s)

/-- The gap of the last direction is not empty. -/
theorem gapLo_lt_gapHi (s : ExtSimplex l) :
    gapLo D.I c s (Fin.last k) < gapHi D.I c s (Fin.last k) :=
  ((D.profile s).above 0 (D.arc.zero_mem s) le_rfl).trans
    ((D.profile s).below 0 (D.arc.zero_mem s) le_rfl)

/-- The left crossing is a time before `0` at its level. -/
theorem leftCrossing_spec (s : ExtSimplex l) :
    D.leftCrossing s ∈ D.arc.times s ∧ D.leftCrossing s < 0 ∧ D.arc.height s (D.leftCrossing s) =
      (botLevel D.I s + gapLo D.I c s (Fin.last k)) / 2 :=
  D.arc.leftMark_spec (hi := fun s ↦ gapHi D.I c s (Fin.last k)) (top := topLevel D.I) D.profile
    (fun _ ↦ levels_lt.1) s

/-- The right crossing is a time after `0` at its level. -/
theorem rightCrossing_spec (s : ExtSimplex l) :
    D.rightCrossing s ∈ D.arc.times s ∧ 0 < D.rightCrossing s ∧
      D.arc.height s (D.rightCrossing s) =
        (gapHi D.I c s (Fin.last k) + topLevel D.I s) / 2 :=
  D.arc.rightMark_spec (bot := botLevel D.I) (lo := fun s ↦ gapLo D.I c s (Fin.last k)) D.profile
    (fun _ ↦ levels_lt.2) s

/-- The crossings are in the boxes. -/
theorem crossings_mem_boxedTimes (s : ExtSimplex l) :
    D.leftCrossing s ∈ D.boxedTimes s ∧ D.rightCrossing s ∈ D.boxedTimes s := by
  obtain ⟨h₁, -, e₁⟩ := D.leftCrossing_spec s
  obtain ⟨h₂, -, e₂⟩ := D.rightCrossing_spec s
  obtain ⟨hl, hh⟩ := levels_lt (I := D.I) (c := c) (s := s)
  have hg := D.gapLo_lt_gapHi s
  refine ⟨D.mem_boxedTimes_iff.2 ⟨h₁, ?_, ?_⟩, D.mem_boxedTimes_iff.2 ⟨h₂, ?_, ?_⟩⟩ <;>
    simp only [e₁, e₂] <;> simp only [botLevel, topLevel] at * <;> linarith

/-- The excess is positive. -/
theorem excess_pos (s : ExtSimplex l) : 0 < D.excess s :=
  add_pos (inv_pos.2 (neg_pos.2 (D.leftCrossing_spec s).2.1))
    (inv_pos.2 (D.rightCrossing_spec s).2.1)

/-- **The half width ends before the crossings.** -/
theorem halfWidth_le_crossings (s : ExtSimplex l) :
    D.leftCrossing s ≤ -halfWidth D.I c D.centre D.excess s ∧
      halfWidth D.I c D.centre D.excess s ≤ D.rightCrossing s := by
  obtain ⟨hd, -, hde⟩ := halfWidth_bounds (D.inCell_centre s) (D.excess_pos s).le
  have hl := neg_pos.2 (D.leftCrossing_spec s).2.1
  have hr := (D.rightCrossing_spec s).2.1
  rw [excess, mul_add] at hde
  refine ⟨le_neg.2 ?_, ?_⟩
  · refine (div_le_one hl).1 ?_
    linarith [mul_nonneg hd.le (inv_nonneg.2 hr.le), div_eq_mul_inv
      (halfWidth D.I c D.centre D.excess s) (-D.leftCrossing s)]
  · refine (div_le_one hr).1 ?_
    linarith [mul_nonneg hd.le (inv_nonneg.2 hl.le), div_eq_mul_inv
      (halfWidth D.I c D.centre D.excess s) (D.rightCrossing s)]

/-- The centre is smooth. -/
theorem isSmooth_centre : ExtSimplex.IsSmooth D.centre := by
  obtain ⟨O, hO, hd, hdom⟩ : ∃ O, IsOpen O ∧ (∀ s : ExtSimplex l, s.1 ∈ O) ∧
      ∀ x ∈ O, ((0, x) : ℝ × (Fin (l + 1) → ℝ)) ∈ D.arc.domain :=
    ⟨_, D.arc.isOpen_domain.preimage (Continuous.prodMk_right 0), D.arc.zero_mem, fun _ hx ↦ hx⟩
  have hs : ContDiff ℝ ∞ fun x ↦ (OpenCurve.simplexPoint (l := l) x).1 :=
    contDiff_comp_simplexPoint (g := Subtype.val) ⟨id, contDiff_id, fun _ ↦ rfl⟩
  refine ⟨fun x i ↦ D.arc.path (0, (OpenCurve.simplexPoint x).1) i.castSucc,
    contDiff_pi.2 fun i ↦ contDiffOn_univ.1
      ((contDiffOn_pi.1 D.arc.smooth i.castSucc).comp (contDiff_const.prodMk hs).contDiffOn
        fun x _ ↦ hdom _ (hd (OpenCurve.simplexPoint x))), fun s ↦ ?_⟩
  dsimp only
  rw [OpenCurve.simplexPoint_val]
  rfl

/-- The excess is smooth. -/
theorem isSmooth_excess : ExtSimplex.IsSmooth D.excess := by
  have h₁ : ExtSimplex.IsSmooth D.leftCrossing :=
    D.arc.isSmooth_leftMark (hi := fun s ↦ gapHi D.I c s (Fin.last k)) (top := topLevel D.I)
      D.profile ((D.I _).smooth_a 0) ((D.I _).smooth_b _) fun _ ↦ levels_lt.1
  have h₂ : ExtSimplex.IsSmooth D.rightCrossing :=
    D.arc.isSmooth_rightMark (bot := botLevel D.I) (lo := fun s ↦ gapLo D.I c s (Fin.last k))
      D.profile ((D.I _).smooth_a _) ((D.I _).smooth_b _) fun _ ↦ levels_lt.2
  refine ⟨fun x ↦ D.excess (OpenCurve.simplexPoint x),
    ((contDiff_comp_simplexPoint h₁).neg.inv fun x ↦
      (neg_pos.2 (D.leftCrossing_spec _).2.1).ne').add ((contDiff_comp_simplexPoint h₂).inv fun x ↦
        (D.rightCrossing_spec _).2.1.ne'), fun s ↦ by simp only [OpenCurve.simplexPoint_val]⟩

/-- The centre commutes with maps of vertices. -/
theorem centre_comap (f : Fin (m + 1) → Fin (l + 1)) (s : ExtSimplex m) :
    (D.comap f).centre s = D.centre (ExtSimplex.map f s) :=
  rfl

/-- The excess commutes with maps of vertices. -/
theorem excess_comap (f : Fin (m + 1) → Fin (l + 1)) (s : ExtSimplex m) :
    (D.comap f).excess s = D.excess (ExtSimplex.map f s) :=
  rfl

/-- The data marked by the velocities. -/
def velocityMarked : PairData kk c l where
  __ := D
  mark p := D.arc.velocity p.2 p.1
  continuousOn_mark := D.arc.continuousOn_velocity
  mark_pos _ _ hv := lt_of_le_of_ne
    (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    fun e ↦ D.arc.velocity_ne_zero hv (dotProduct_self_eq_zero.1 e.symm)

/-- Data with the same intervals, sign, times in the boxes, curves and turns agree when both are
marked by their velocities. -/
theorem agree_velocityMarked {D D' : PairData kk c l} (hI : D.I = D'.I) (hup : D.up = D'.up)
    (htimes : ∀ s, D.boxedTimes s = D'.boxedTimes s)
    (hpath : ∀ s, ∀ v ∈ D.boxedTimes s, D.arc.path (v, s.1) = D'.arc.path (v, s.1))
    (hturn : ∀ s, ∀ v ∈ D.boxedTimes s, ∀ t : unitInterval,
      ∃ a : ℝ, 0 < a ∧ D'.turn (v, s, t) = a • D.turn (v, s, t)) :
    D.velocityMarked.Agree D'.velocityMarked :=
  ⟨hI, hup, htimes, hpath, fun s _ hv ↦
    (eventuallyEq_of_mem ((D.isOpen_boxedTimes s).mem_nhds hv) (hpath s)).deriv_eq, hturn⟩

variable {D} {D' : PairData kk c l} (h : D.Agree D') (s : ExtSimplex l)
include h

/-- Agreeing data have one centre. -/
theorem Agree.centre_eq : D.centre s = D'.centre s :=
  funext fun i ↦ congrFun (h.path_eq s 0 (D.zero_mem_boxedTimes s)) i.castSucc

/-- Agreeing data have one excess. -/
theorem Agree.excess_eq : D.excess s = D'.excess s := by
  obtain ⟨-, -, e₁⟩ := D.leftCrossing_spec s
  obtain ⟨-, -, e₂⟩ := D.rightCrossing_spec s
  obtain ⟨hl, hr⟩ := D.crossings_mem_boxedTimes s
  have hp := fun v hv ↦ congrFun (h.path_eq s v hv) (Fin.last k)
  rw [excess, excess]
  congr 2
  · refine congrArg _ (D'.arc.eq_leftMark (hi := fun s ↦ gapHi D'.I c s (Fin.last k))
      (top := topLevel D'.I) D'.profile (fun _ ↦ levels_lt.1) ((h.times_eq s).subset hl).1
      ((hp _ hl).symm.trans (e₁.trans ?_)))
    simp only [botLevel, gapLo, h.I_eq]
  · refine D'.arc.eq_rightMark (bot := botLevel D'.I) (lo := fun s ↦ gapLo D'.I c s (Fin.last k))
      D'.profile (fun _ ↦ levels_lt.2) ((h.times_eq s).subset hr).1
      ((hp _ hr).symm.trans (e₂.trans ?_))
    simp only [topLevel, gapHi, h.I_eq]

end TangleGeneral.Generation.PairData
