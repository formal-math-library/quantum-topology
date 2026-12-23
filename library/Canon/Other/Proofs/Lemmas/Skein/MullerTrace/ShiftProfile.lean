import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransitionSlope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The shear of the half plane that shifts ends off the origin

Inside the square of half side two the half plane `0 < x` is sheared along its vertical lines,
upwards, by an amount that increases with the direction seen from the origin. A curve that leaves
the origin transversely to the edge becomes one that leaves the edge transversely above the origin,
at a place given by its initial direction, the higher the further anticlockwise.
-/

noncomputable section

open Set Real
open scoped ContDiff Topology

namespace Canon.Skein.Shift

/-- A bump on the line: one on `[-1, 1]` and zero outside `(-2, 2)`. -/
def edgeBump (s : ℝ) : ℝ := smoothTransition (2 + s) * smoothTransition (2 - s)

lemma edgeBump_mem (s : ℝ) : edgeBump s ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)⟩

lemma edgeBump_eq_one {s : ℝ} (h : |s| ≤ 1) : edgeBump s = 1 := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  rw [edgeBump, smoothTransition.one_of_one_le (by linarith),
    smoothTransition.one_of_one_le (by linarith), mul_one]

lemma edgeBump_eq_zero {s : ℝ} (h : 2 ≤ |s|) : edgeBump s = 0 := by
  rcases le_abs.1 h with h | h
  · rw [edgeBump, smoothTransition.zero_of_nonpos (show 2 - s ≤ 0 by linarith), mul_zero]
  · rw [edgeBump, smoothTransition.zero_of_nonpos (show 2 + s ≤ 0 by linarith), zero_mul]

lemma contDiff_edgeBump : ContDiff ℝ ∞ edgeBump :=
  (smoothTransition.contDiff.comp (contDiff_const.add contDiff_id)).mul
    (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

/-- The slope of the bump lies between `-2` and `2`. -/
lemma abs_deriv_edgeBump_le (s : ℝ) : |deriv edgeBump s| ≤ 2 := by
  have hd : ∀ y, HasDerivAt smoothTransition (deriv smoothTransition y) y := fun y =>
    ((smoothTransition.contDiff (n := 1)).differentiable (by simp) y).hasDerivAt
  have hb : HasDerivAt edgeBump (deriv smoothTransition (2 + s) * smoothTransition (2 - s) +
      smoothTransition (2 + s) * (deriv smoothTransition (2 - s) * -1)) s := by
    have h1 := (hd (2 + s)).comp s ((hasDerivAt_id s).const_add 2)
    have h2 := (hd (2 - s)).comp s ((hasDerivAt_id s).const_sub 2)
    simp only [mul_one] at h1
    exact h1.mul h2
  have hm : Monotone smoothTransition := smoothTransition.monotone
  have h0 : ∀ y, 0 ≤ deriv smoothTransition y ∧ deriv smoothTransition y ≤ 2 := fun y =>
    ⟨hm.deriv_nonneg, deriv_smoothTransition_le_two y⟩
  have h1 : ∀ y, 0 ≤ smoothTransition y ∧ smoothTransition y ≤ 1 := fun y =>
    ⟨smoothTransition.nonneg y, smoothTransition.le_one y⟩
  rw [hb.deriv, abs_le]
  constructor <;> nlinarith [h0 (2 + s), h0 (2 - s), h1 (2 + s), h1 (2 - s)]

/-- The amount of the shift in the direction of slope `r`. -/
def shiftAngle (r : ℝ) : ℝ := 1 / 10 + arctan r / 20

lemma shiftAngle_mem (r : ℝ) : shiftAngle r ∈ Ioo (0 : ℝ) (1 / 5) := by
  have h := arctan_mem_Ioo r
  have hp := pi_le_four
  constructor <;> (simp only [shiftAngle]; linarith [h.1, h.2])

lemma shiftAngle_strictMono : StrictMono shiftAngle := fun _ _ h => by
  simp only [shiftAngle]
  linarith [arctan_strictMono h]

/-- The sheared height of the point `(x, y)`. -/
def shiftHeight (x y : ℝ) : ℝ := y + edgeBump x * edgeBump y * shiftAngle (y / x)

lemma hasDerivAt_shiftHeight {x : ℝ} (hx : 0 < x) (y : ℝ) :
    ∃ d, 0 < d ∧ HasDerivAt (shiftHeight x) d y := by
  have hB : HasDerivAt edgeBump (deriv edgeBump y) y :=
    (contDiff_edgeBump.differentiable (by simp) y).hasDerivAt
  have hA : HasDerivAt (fun y => shiftAngle (y / x)) (1 / (1 + (y / x) ^ 2) * (1 / x) / 20) y :=
    ((((hasDerivAt_arctan (y / x)).comp y ((hasDerivAt_id y).div_const x))).div_const
      20).const_add (1 / 10)
  refine ⟨_, ?_, (hasDerivAt_id y).add ((hB.const_mul (edgeBump x)).mul hA)⟩
  have h1 := edgeBump_mem x
  have h2 := edgeBump_mem y
  have h3 := shiftAngle_mem (y / x)
  obtain ⟨h4, h5⟩ := abs_le.1 (abs_deriv_edgeBump_le y)
  have hpos : 0 ≤ 1 / (1 + (y / x) ^ 2) * (1 / x) / 20 := by positivity
  have h6 : -2 ≤ edgeBump x * deriv edgeBump y := by nlinarith [h1.1, h1.2]
  nlinarith [mul_nonneg (mul_nonneg h1.1 h2.1) hpos, h3.1, h3.2,
    mul_nonneg (show 0 ≤ edgeBump x * deriv edgeBump y + 2 by linarith) h3.1.le]

lemma shiftHeight_strictMono {x : ℝ} (hx : 0 < x) : StrictMono (shiftHeight x) := by
  refine strictMono_of_deriv_pos fun y => ?_
  obtain ⟨d, hd, h⟩ := hasDerivAt_shiftHeight hx y
  rwa [h.deriv]

/-- The shear of the plane, used on the half plane `0 < x`. -/
def shiftPlane (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[v 0, shiftHeight (v 0) (v 1)]

@[simp] lemma shiftPlane_zero (v : EuclideanSpace ℝ (Fin 2)) : shiftPlane v 0 = v 0 := rfl

@[simp] lemma shiftPlane_one (v : EuclideanSpace ℝ (Fin 2)) :
    shiftPlane v 1 = shiftHeight (v 0) (v 1) := rfl

/-- Outside the square nothing moves. -/
lemma shiftPlane_eq_self {v : EuclideanSpace ℝ (Fin 2)} (h : ∃ i, 2 ≤ |v i|) :
    shiftPlane v = v := by
  obtain ⟨i, hi⟩ := h
  ext j
  fin_cases j
  · rfl
  · show shiftHeight (v 0) (v 1) = v 1
    have e : edgeBump (v 0) * edgeBump (v 1) = 0 := by
      fin_cases i
      · exact mul_eq_zero_of_left (edgeBump_eq_zero hi) _
      · exact mul_eq_zero_of_right _ (edgeBump_eq_zero hi)
    rw [shiftHeight, e, zero_mul, add_zero]

lemma contDiffOn_shiftPlane : ContDiffOn ℝ ∞ shiftPlane {v | 0 < v 0} := by
  intro v hv
  refine (ContDiffAt.contDiffWithinAt ?_)
  refine contDiffAt_euclidean.2 fun i => ?_
  have h0 : ∀ i, ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) => v i) v := fun i =>
    (contDiff_piLp_apply 2).contDiffAt
  fin_cases i
  · exact h0 0
  · show ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) => shiftHeight (v 0) (v 1)) v
    exact (h0 1).add (((contDiff_edgeBump.contDiffAt.comp v (h0 0)).mul
      (contDiff_edgeBump.contDiffAt.comp v (h0 1))).mul (contDiffAt_const.add
        (((Real.contDiff_arctan).contDiffAt.comp v ((h0 1).div (h0 0) (ne_of_gt hv))).div_const _)))

lemma injOn_shiftPlane : InjOn shiftPlane {v | 0 < v 0} := by
  intro v hv w _ h
  have h0 : v 0 = w 0 := by
    simpa using congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) h
  have h1 : shiftHeight (v 0) (v 1) = shiftHeight (w 0) (w 1) := by
    simpa using congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) h
  ext i
  fin_cases i
  · exact h0
  · exact (shiftHeight_strictMono (show 0 < v 0 from hv)).injective (h1.trans (by rw [h0]; rfl))

/-- The part of the square in the half plane is kept. -/
lemma shiftPlane_mem_square {v : EuclideanSpace ℝ (Fin 2)} (h0 : 0 < v 0)
    (h : ∀ i, |v i| < 2) : ∀ i, |shiftPlane v i| < 2 := by
  intro i
  fin_cases i
  · exact h 0
  · obtain ⟨h1, h2⟩ := abs_lt.1 (h 1)
    have hm := shiftHeight_strictMono h0
    have e : ∀ y : ℝ, 2 ≤ |y| → shiftHeight (v 0) y = y := fun y hy => by
      simp [shiftHeight, edgeBump_eq_zero hy]
    exact abs_lt.2 ⟨by simpa [e (-2) (by norm_num)] using hm h1,
      by simpa [e 2 (by norm_num)] using hm h2⟩

/-- The differential of the shear multiplies areas by a positive number. -/
lemma exists_pos_fderiv_shiftPlane {v : EuclideanSpace ℝ (Fin 2)} (hv : 0 < v 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ a b : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ shiftPlane v a 0 * fderiv ℝ shiftPlane v b 1 -
          fderiv ℝ shiftPlane v b 0 * fderiv ℝ shiftPlane v a 1 =
        d * (a 0 * b 1 - b 0 * a 1) := by
  set T := fderiv ℝ shiftPlane v with hTdef
  have hd : HasFDerivAt shiftPlane T v :=
    ((contDiffOn_shiftPlane.contDiffAt ((isOpen_lt continuous_const
      (PiLp.continuous_apply 2 _ 0)).mem_nhds hv)).differentiableAt (by simp)).hasFDerivAt
  have hT0 : ∀ a, T a 0 = a 0 := by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt).comp v hd
    have h2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) => w 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) v :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    have h3 := h1.unique h2
    exact fun a => congrArg (fun L : _ →L[ℝ] ℝ => L a) h3
  obtain ⟨d, hdpos, hdy⟩ := hasDerivAt_shiftHeight hv (v 1)
  have hT11 : T (EuclideanSpace.single 1 1) 1 = d := by
    have hline : HasDerivAt (fun t : ℝ => v + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        (EuclideanSpace.single 1 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add v
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt).comp_hasDerivAt (0 : ℝ)
      (hd.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp))
    have h2 : HasDerivAt (fun t : ℝ => shiftHeight (v 0) (v 1 + t)) d 0 := by
      have h3 := hdy.comp_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (v 1)) (by simp)
      rw [mul_one] at h3
      exact h3
    refine h1.unique (h2.congr_of_eventuallyEq (.of_forall fun t => ?_))
    show shiftPlane (v + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = _
    simp
  refine ⟨d, hdpos, fun a b => ?_⟩
  have e : ∀ a : EuclideanSpace ℝ (Fin 2),
      T a 1 = a 0 * T (EuclideanSpace.single 0 1) 1 + a 1 * d := fun a => by
    conv_lhs => rw [show a = a 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      a 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) by ext i; fin_cases i <;> simp]
    rw [map_add, map_smul, map_smul]
    simp [hT11]
  rw [hT0, hT0, e a, e b]
  ring

/-- The sheared image of the point at time `t` of a curve that leaves the origin, written as
`t` times its slope vector. -/
def shiftGerm (t : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[t * w 0, t * w 1 + edgeBump (t * w 0) * edgeBump (t * w 1) * shiftAngle (w 1 / w 0)]

/-- Off the origin the germ is the shear. -/
lemma shiftGerm_eq {t : ℝ} (ht : t ≠ 0) (w : EuclideanSpace ℝ (Fin 2)) :
    shiftGerm t w = shiftPlane (t • w) := by
  ext i
  fin_cases i
  · simp [shiftGerm, shiftPlane]
  · simp [shiftGerm, shiftPlane, shiftHeight, mul_div_mul_left _ _ ht]

/-- At the origin the germ lies on the edge, at the place of the direction. -/
lemma shiftGerm_zero (w : EuclideanSpace ℝ (Fin 2)) :
    shiftGerm 0 w = !₂[0, shiftAngle (w 1 / w 0)] := by
  simp [shiftGerm, edgeBump_eq_one]

lemma contDiffOn_shiftGerm : ContDiffOn ℝ ∞
    (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => shiftGerm p.1 p.2) {p | p.2 0 ≠ 0} := by
  intro p hp
  refine ContDiffAt.contDiffWithinAt (contDiffAt_euclidean.2 fun i => ?_)
  have h0 : ∀ i, ContDiffAt ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.2 i) p := fun i =>
    ((contDiff_piLp_apply 2).comp contDiff_snd).contDiffAt
  have hm : ∀ i, ContDiffAt ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.1 * p.2 i) p :=
    fun i => contDiffAt_fst.mul (h0 i)
  fin_cases i
  · exact hm 0
  · exact (hm 1).add (((contDiff_edgeBump.contDiffAt.comp p (hm 0)).mul
      (contDiff_edgeBump.contDiffAt.comp p (hm 1))).mul (contDiffAt_const.add
        (((Real.contDiff_arctan).contDiffAt.comp p ((h0 1).div (h0 0) hp)).div_const _)))

end Canon.Skein.Shift
