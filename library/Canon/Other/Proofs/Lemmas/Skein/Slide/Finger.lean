import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The finger across the band

In the chart of a band the side `x = -1` is bent into a finger, the graph over `y` of
`-1 + d * fingerBump y`, which at `d = 1` crosses the side `x = 1` at `y = -1`, in the plane of the
band, and at `y = 1`, raised above it. Near the first crossing the two sides are the two axes of
`squareMap`.
-/

noncomputable section

open Real Set Filter
open scoped Topology ContDiff

namespace Canon.Skein.Slide

/-- One on `[-1.5, 1.5]` and zero outside `(-1.9, 1.9)`. -/
def fingerCutoff (y : ℝ) : ℝ := smoothTransition ((361 / 100 - y ^ 2) / (136 / 100))

/-- The bend of the finger: twice the band's half width exactly at `y = ±1`. -/
def fingerBump (y : ℝ) : ℝ := (2 + (1 - y ^ 2) / 2) * fingerCutoff y

/-- The height of the finger, zero below the middle of the band and `η` at the second crossing. -/
def fingerHeight (η y : ℝ) : ℝ := η * (smoothTransition (2 * y) * fingerCutoff y)

/-- The chart coordinates of the finger, bent by `d`. -/
def fingerCurve (η d y : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-1 + d * fingerBump y, y, fingerHeight η y]

lemma contDiff_fingerCutoff : ContDiff ℝ ∞ fingerCutoff :=
  smoothTransition.contDiff.comp (by fun_prop)

lemma contDiff_fingerBump : ContDiff ℝ ∞ fingerBump :=
  (by fun_prop : ContDiff ℝ ∞ fun y : ℝ => 2 + (1 - y ^ 2) / 2).mul contDiff_fingerCutoff

lemma fingerCutoff_mem (y : ℝ) : fingerCutoff y ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

lemma fingerCutoff_eq_one {y : ℝ} (h : |y| ≤ 3 / 2) : fingerCutoff y = 1 := by
  refine smoothTransition.one_of_one_le ((le_div_iff₀ (by norm_num)).2 ?_)
  nlinarith [sq_abs y, abs_nonneg y]

lemma fingerCutoff_eq_zero {y : ℝ} (h : 19 / 10 ≤ |y|) : fingerCutoff y = 0 := by
  refine smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by norm_num))
  nlinarith [sq_abs y, abs_nonneg y]

lemma fingerBump_eq_zero {y : ℝ} (h : 19 / 10 ≤ |y|) : fingerBump y = 0 := by
  rw [fingerBump, fingerCutoff_eq_zero h, mul_zero]

lemma fingerHeight_eq_zero {η y : ℝ} (h : 19 / 10 ≤ |y|) : fingerHeight η y = 0 := by
  rw [fingerHeight, fingerCutoff_eq_zero h, mul_zero, mul_zero]

lemma fingerHeight_of_nonpos {η y : ℝ} (h : y ≤ 0) : fingerHeight η y = 0 := by
  rw [fingerHeight, smoothTransition.zero_of_nonpos (by linarith), zero_mul, mul_zero]

lemma fingerHeight_one (η : ℝ) : fingerHeight η 1 = η := by
  rw [fingerHeight, smoothTransition.one_of_one_le (by norm_num), fingerCutoff_eq_one (by norm_num),
    mul_one, mul_one]

lemma fingerHeight_mem {η : ℝ} (hη : 0 ≤ η) (y : ℝ) : fingerHeight η y ∈ Icc 0 η := by
  have h := smoothTransition.nonneg (2 * y)
  have h' := smoothTransition.le_one (2 * y)
  obtain ⟨c, c'⟩ := fingerCutoff_mem y
  exact ⟨mul_nonneg hη (mul_nonneg h c), mul_le_of_le_one_right hη (mul_le_one₀ h' c c')⟩

lemma fingerBump_mem (y : ℝ) : fingerBump y ∈ Icc (0 : ℝ) (5 / 2) := by
  obtain ⟨c, c'⟩ := fingerCutoff_mem y
  rcases le_or_gt (19 / 10) |y| with h | h
  · simp only [fingerBump_eq_zero h, mem_Icc]
    norm_num
  · have : y ^ 2 < 361 / 100 := by nlinarith [sq_abs y, abs_nonneg y]
    constructor
    · exact mul_nonneg (by linarith) c
    · rw [fingerBump]
      nlinarith [sq_nonneg y]

/-- The finger reaches the other side of the band exactly at `y = ±1`. -/
lemma fingerBump_eq_two_iff (y : ℝ) : fingerBump y = 2 ↔ y = 1 ∨ y = -1 := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨c, c'⟩ := fingerCutoff_mem y
    rcases le_or_gt |y| (3 / 2) with hy | hy
    · rw [fingerBump, fingerCutoff_eq_one hy, mul_one] at h
      exact sq_eq_one_iff.1 (by linarith)
    · exfalso
      have : 9 / 4 < y ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
      rw [fingerBump] at h
      nlinarith
  · rintro (rfl | rfl) <;> rw [fingerBump, fingerCutoff_eq_one (by norm_num)] <;> norm_num

lemma hasDerivAt_fingerBump {y : ℝ} (h : |y| < 3 / 2) : HasDerivAt fingerBump (-y) y := by
  have hd : HasDerivAt (fun y : ℝ => 2 + (1 - y ^ 2) / 2) (-y) y :=
    ((((hasDerivAt_pow 2 y).const_sub 1).div_const 2).const_add 2).congr_deriv (by norm_num; ring)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds h] with z hz
  rw [fingerBump, fingerCutoff_eq_one (le_of_lt hz), mul_one]

/-- Chart coordinates near the first crossing: the first axis runs down the side `x = 1`, the
second up the finger, the third is the height. -/
def squareMap (q : (ℝ × ℝ) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-1 + fingerBump (-1 + 16 * q.1.2), -1 + 16 * (q.1.2 - q.1.1), q.2]

lemma contDiff_squareMap : ContDiff ℝ ∞ squareMap := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact contDiff_const.add (contDiff_fingerBump.comp
      (contDiff_const.add (contDiff_const.mul (contDiff_snd.comp contDiff_fst))))
  · exact contDiff_const.add (contDiff_const.mul
      ((contDiff_snd.comp contDiff_fst).sub (contDiff_fst.comp contDiff_fst)))
  · exact contDiff_snd

/-- The first axis of the square is the side `x = 1`. -/
lemma squareMap_fst (u : ℝ) : squareMap ((u, 0), 0) = !₂[1, -1 - 16 * u, 0] := by
  ext i
  fin_cases i <;> simp [squareMap, (fingerBump_eq_two_iff (-1)).2 (.inr rfl)] <;> ring

/-- The second axis of the square is the finger. -/
lemma squareMap_snd (η : ℝ) {u : ℝ} (h : u ≤ 1 / 16) :
    squareMap ((0, u), 0) = fingerCurve η 1 (-1 + 16 * u) := by
  ext i
  fin_cases i <;>
    simp [squareMap, fingerCurve, fingerHeight_of_nonpos (show -1 + 16 * u ≤ 0 by linarith)]

/-- The differential of the square map. -/
lemma fderiv_squareMap {q : (ℝ × ℝ) × ℝ} (h : |q.1.2| ≤ 1 / 64) (v : (ℝ × ℝ) × ℝ) :
    fderiv ℝ squareMap q v =
      !₂[16 * (1 - 16 * q.1.2) * v.1.2, 16 * (v.1.2 - v.1.1), v.2] := by
  obtain ⟨a, a'⟩ := abs_le.1 h
  have hl : HasDerivAt (fun t : ℝ => q + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
  have hc := (contDiff_squareMap.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hl (by simp)
  refine PiLp.ext fun i => ?_
  have hi : HasDerivAt (fun t : ℝ => squareMap (q + t • v) i) (fderiv ℝ squareMap q v i) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
  refine hi.unique ?_
  have h2 : HasDerivAt (fun t : ℝ => q.1.2 + t * v.1.2) v.1.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1.2).const_add q.1.2
  fin_cases i
  · have hb := (hasDerivAt_fingerBump (y := -1 + 16 * q.1.2)
      (abs_lt.2 ⟨by linarith, by linarith⟩)).comp_of_eq (0 : ℝ)
      ((h2.const_mul 16).const_add (-1)) (by simp)
    refine ((hb.const_add (-1)).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t => ?_)
    · simp; ring
    · simp [squareMap]
  · have h1 : HasDerivAt (fun t : ℝ => q.1.1 + t * v.1.1) v.1.1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1.1).const_add q.1.1
    refine ((((h2.sub h1).const_mul 16).const_add (-1)).congr_deriv ?_).congr_of_eventuallyEq
      (.of_forall fun t => ?_)
    · simp
    · simp [squareMap]
  · have h3 : HasDerivAt (fun t : ℝ => q.2 + t * v.2) v.2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add q.2
    exact (h3.congr_deriv (by simp)).congr_of_eventuallyEq (.of_forall fun t => by simp [squareMap])

/-- The two axes and the height are a positive frame. -/
lemma det_squareMap_pos {q : (ℝ × ℝ) × ℝ} (h : |q.1.2| ≤ 1 / 64) :
    let D := fderiv ℝ squareMap q
    0 < Matrix.det !![D ((1, 0), 0) 0, D ((0, 1), 0) 0, D ((0, 0), 1) 0;
      D ((1, 0), 0) 1, D ((0, 1), 0) 1, D ((0, 0), 1) 1;
      D ((1, 0), 0) 2, D ((0, 1), 0) 2, D ((0, 0), 1) 2] := by
  obtain ⟨a, a'⟩ := abs_le.1 h
  simp [fderiv_squareMap h, Matrix.det_fin_three]
  linarith

end Canon.Skein.Slide
