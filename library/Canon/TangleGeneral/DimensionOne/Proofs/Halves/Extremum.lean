import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.Minimum
import Canon.TangleGeneral.Generation.Proofs.Pair.Cubic

/-!
# Extrema of any centre and radius

Scaling all box coordinates of a family of curves by a positive factor keeps its turning
hyperplanes.  The standard extremum, scaled by a radius and moved to a centre, therefore has two
exactly vertical ends half a radius from the centre, framed as those of the standard one, whatever
the radius.  Its horizontal coordinates stay within half a radius of the centre.

## Main definitions

* `TangleGeneral.Generation.Curve.rescale`: scaling a family of curves by a positive factor.
* `TangleGeneral.DimensionOne.extremumAt`: the extremum of a centre and a radius.

## Main results

* `TangleGeneral.DimensionOne.extremumAt_path_castSucc`, `extremumAt_path_last`: its coordinates.
* `TangleGeneral.DimensionOne.isPlaced_extremumAt`: when it is placed.
-/

open Set Function HigherBord HigherTangle TangleGeneral.Generation
open scoped ContDiff

noncomputable section

namespace TangleGeneral

variable {k l : ℕ}

/-- **Scaling a family of curves** by a factor which is positive over the extended simplex. -/
def Generation.Curve.rescale (C : Curve k l) (r : (Fin (l + 1) → ℝ) → ℝ) (hr : ContDiff ℝ ∞ r)
    (hr₀ : ∀ s : ExtSimplex l, 0 < r s.1) : Curve k l where
  path q := r q.2 • C.path q
  coord p := C.coord ((r (Member.flat p.2))⁻¹ • p.1, p.2)
  velocity q := r q.2 • C.velocity q
  line q := ((1 - (q.2.2 : ℝ)) * r q.2.1.1 + q.2.2) • C.line q
  smooth_path := (hr.comp contDiff_snd).smul C.smooth_path
  continuous_coord := C.continuous_coord.comp
    ((((hr.continuous.comp (Member.continuous_flat.comp continuous_snd)).inv₀ fun p ↦
      (hr₀ ⟨Member.flat p.2, Curve.sum_affineChart _⟩).ne').smul continuous_fst).prodMk
        continuous_snd)
  coord_path τ s := by
    simp only [Member.flat, Curve.affineChart_succ, smul_smul, inv_mul_cancel₀ (hr₀ s).ne',
      one_smul]
    exact C.coord_path τ s
  fderiv_path τ s := by
    have h₁ := (C.smooth_path.differentiable (by simp) (τ, s.1)).hasFDerivAt
    have h₂ : HasFDerivAt (fun q : ℝ × (Fin (l + 1) → ℝ) ↦ r q.2)
        ((fderiv ℝ r s.1).comp (ContinuousLinearMap.snd ℝ ℝ _)) (τ, s.1) :=
      (hr.differentiable (by simp) s.1).hasFDerivAt.comp (τ, s.1) hasFDerivAt_snd
    rw [HasFDerivAt.fderiv (f := fun q ↦ r q.2 • C.path q) (h₂.smul h₁)]
    simp [C.fderiv_path]
  continuous_line := by
    have ht : Continuous fun q : ℝ × ExtSimplex l × unitInterval ↦ (q.2.2 : ℝ) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
    exact (((continuous_const.sub ht).mul (hr.continuous.comp
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))).add ht).smul
        C.continuous_line
  line_ne_zero q := smul_ne_zero (by
    rcases eq_or_lt_of_le q.2.2.2.1 with h | h
    · simp [← h, (hr₀ q.2.1).ne']
    · nlinarith [q.2.2.2.2, mul_nonneg (sub_nonneg.2 q.2.2.2.2) (hr₀ q.2.1).le])
    (C.line_ne_zero q)
  line_zero τ s := by simp [C.line_zero]
  line_one τ s := by simp [C.line_one]

namespace DimensionOne

variable (M : Member k l) (up : Bool) (c : (Fin (l + 1) → ℝ) → Fin k → ℝ)
  (hc : ContDiff ℝ ∞ c) (r : (Fin (l + 1) → ℝ) → ℝ) (hr : ContDiff ℝ ∞ r)
  (hr₀ : ∀ s : ExtSimplex l, 0 < r s.1)

/-- **The extremum of a centre and a radius.** -/
def extremumAt : Generation.Curve k l :=
  ((extremumCurve M up).rescale r hr hr₀).translate
    (fun σ ↦ Fin.snoc (α := fun _ ↦ ℝ) (c σ) 0) (contDiff_pi.2 fun i ↦ by
      cases i using Fin.lastCases with
      | cast i => simpa using contDiff_pi.1 hc i
      | last => simpa using contDiff_const)

/-- The horizontal coordinates: the centre moved by the bend. -/
theorem extremumAt_path_castSucc (q : ℝ × (Fin (l + 1) → ℝ)) (i : Fin k) :
    (extremumAt M up c hc r hr hr₀).path q i.castSucc =
      c q.2 i + r q.2 * (bend q.1 * M.dir q.2 i) := by
  simp [extremumAt, Generation.Curve.translate, Generation.Curve.rescale,
    extremumCurve_path_castSucc, add_comm]

/-- The height. -/
theorem extremumAt_path_last (q : ℝ × (Fin (l + 1) → ℝ)) :
    (extremumAt M up c hc r hr hr₀).path q (Fin.last k) =
      r q.2 * (signOf up * (4 * q.1 ^ 2)) := by
  simp [extremumAt, Generation.Curve.translate, Generation.Curve.rescale,
    extremumCurve_path_last]

/-- The horizontal coordinates stay within half a radius of the centre. -/
theorem abs_extremumAt_sub_le (h : ∀ (s : ExtSimplex l) i, |M.dir s.1 i| ≤ 1) (τ : ℝ)
    (s : ExtSimplex l) (i : Fin k) :
    |(extremumAt M up c hc r hr hr₀).path (τ, s.1) i.castSucc - c s.1 i| ≤ r s.1 / 2 := by
  rw [extremumAt_path_castSucc, add_sub_cancel_left, abs_mul, abs_mul, abs_of_pos (hr₀ s)]
  calc r s.1 * (|bend τ| * |M.dir s.1 i|) ≤ r s.1 * (1 / 2 * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (abs_bend_le τ) (h s i) (abs_nonneg _) (by norm_num)) (hr₀ s).le
    _ = r s.1 / 2 := by ring

variable {kk : Fin (k + 1) → ℕ} {I : ∀ i, IntSimplex (kk i) l}

/-- **When the extremum is placed**: the selected intervals keep more than half a radius from the
centre horizontally and away from zero vertically. -/
theorem isPlaced_extremumAt (h : ∀ (s : ExtSimplex l) i, |M.dir s.1 i| ≤ 1)
    (havoid : ∀ (s : ExtSimplex l) (i : Fin k) j, ∀ x : ℝ, |x - c s.1 i| ≤ r s.1 / 2 →
      x < (I i.castSucc).a j s ∨ (I i.castSucc).b j s < x)
    (hlast : ∀ (s : ExtSimplex l) j, 0 < (I (Fin.last k)).a j s ∨ (I (Fin.last k)).b j s < 0) :
    (extremumAt M up c hc r hr hr₀).IsPlaced I where
  avoid τ s _ i j hj :=
    (havoid s i j _ (abs_extremumAt_sub_le M up c hc r hr hr₀ h τ s i)).resolve_left (not_lt.2 hj)
  transverse τ s _ j hj hj' := by
    rw [extremumAt_path_last] at hj hj'
    have hτ : τ ≠ 0 := by
      rintro rfl
      rcases hlast s j with h' | h' <;> simp at hj hj' <;> linarith
    simp [extremumAt, Generation.Curve.translate, Generation.Curve.rescale, extremumCurve, hτ,
      signOf_ne_zero, (hr₀ s).ne']

end DimensionOne

end TangleGeneral
