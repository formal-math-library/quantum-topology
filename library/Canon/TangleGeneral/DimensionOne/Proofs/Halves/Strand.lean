import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.EndLabels
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.Minimum

/-!
# Vertical strands with the label of an end

Over a moving point of the space, the vertical line, run through upwards for the end on the side
of the start of a turn and downwards for the other, is a family of curves turned by the vectors of
the label of that end.

## Main definitions

* `TangleGeneral.DimensionOne.strandCurve c B b`: the family of vertical lines.

## Main results

* `TangleGeneral.DimensionOne.isPlaced_strandCurve`: when it is placed.
-/

open Set Function HigherBord HigherTangle TangleGeneral.Generation
open scoped ContDiff

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k l : ℕ} (c : (Fin (l + 1) → ℝ) → Fin k → ℝ) (hc : ContDiff ℝ ∞ c)
  (B : C(ExtSimplex l, Turn 0 k)) (b : Bool)

/-- The box coordinates of the turning vector of an end. -/
def strandLine (q : ℝ × ExtSimplex l × unitInterval) : Fin (k + 1) → ℝ :=
  fun i ↦ endLine ((B q.2.1, b), q.2.2) (Sum.inr i)

include hc in
/-- The vertical line is smooth. -/
theorem contDiff_strandPath : ContDiff ℝ ∞ fun q : ℝ × (Fin (l + 1) → ℝ) ↦
    (Fin.snoc (α := fun _ ↦ ℝ) (c q.2) (signOf b * q.1) : Fin (k + 1) → ℝ) :=
  contDiff_pi.2 fun i ↦ by
    cases i using Fin.lastCases with
    | cast i => simpa [Function.comp_def] using (contDiff_pi.1 hc i).comp contDiff_snd
    | last => simpa using contDiff_const.mul contDiff_fst

/-- **The vertical line** over a moving point, turned by the label of an end. -/
def strandCurve : Generation.Curve k l where
  path q := Fin.snoc (α := fun _ ↦ ℝ) (c q.2) (signOf b * q.1)
  coord p := signOf b * p.1 (Fin.last k)
  velocity _ := signOf b • Pi.single (Fin.last k) 1
  line := strandLine B b
  smooth_path := contDiff_strandPath c hc b
  continuous_coord := continuous_const.mul ((continuous_apply _).comp continuous_fst)
  coord_path τ s := by simp [← mul_assoc, signOf_mul_self]
  fderiv_path τ s := by
    have h : HasFDerivAt (fun q : ℝ × (Fin (l + 1) → ℝ) ↦ (Fin.snoc (α := fun _ ↦ ℝ) (c q.2)
        (signOf b * q.1) : Fin (k + 1) → ℝ)) _ (τ, s.1) :=
      ((contDiff_strandPath c hc b).differentiable (by simp) (τ, s.1)).hasFDerivAt
    refine ((h.comp_hasDerivAt τ ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ s.1))).unique
      (hasDerivAt_pi.2 fun i ↦ ?_))
    cases i using Fin.lastCases with
    | cast i =>
      simpa [Function.comp_def, Fin.castSucc_ne_last] using hasDerivAt_const τ (c s.1 i)
    | last => simpa [Function.comp_def] using (hasDerivAt_id τ).const_mul (signOf b)
  continuous_line := continuous_pi fun i ↦ (PiLp.continuous_apply 2 _ _).comp
    (continuous_endLine.comp (((B.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
      continuous_const).prodMk (continuous_snd.comp continuous_snd)))
  line_ne_zero q e := endLine_ne_zero ((B q.2.1, b), q.2.2) (by
    ext (i | i)
    · exact i.elim0
    · exact congrFun e i)
  line_zero τ s := funext fun i ↦ by
    simp only [strandLine, endLine_zero]
    cases b <;> simp [endSign, upward, signOf, Pi.single_apply] <;> split_ifs <;> simp
  line_one τ s := funext fun i ↦ by
    simp [strandLine, endLine_one, upward, Pi.single_apply]

variable {kk : Fin (k + 1) → ℕ} {I : ∀ i, IntSimplex (kk i) l}

/-- **When the strand is placed**: its moving point avoids the selected intervals. -/
theorem isPlaced_strandCurve (havoid : ∀ (s : ExtSimplex l) (i : Fin k) j,
      c s.1 i < (I i.castSucc).a j s ∨ (I i.castSucc).b j s < c s.1 i) :
    (strandCurve c hc B b).IsPlaced I where
  avoid τ s _ i j hj := by
    simp only [strandCurve, Fin.snoc_castSucc] at hj ⊢
    exact (havoid s i j).resolve_left (not_lt.2 hj)
  transverse τ s _ j _ _ := by simp [strandCurve, signOf_ne_zero]

end TangleGeneral.DimensionOne
