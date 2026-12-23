import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.FamilyWindows
import Canon.Other.Proofs.Lemmas.Skein.Positivity.CurvePlaces
import Canon.Other.Proofs.Lemmas.Skein.Positivity.DeformationValues
import Canon.Other.Proofs.Lemmas.Skein.Positivity.Trails
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Turning at a crossing

A window at a crossing shows the two strands as its axes, read through `p ↦ s + ρ arctan p`. A
rounded corner in it runs exactly along one strand up to near the crossing, and then exactly along
the other one. It meets no point of the diagram in between, and has the value in the fundamental
group of the free points of the two half strands.

## Main definitions

* `Canon.MarkedSurface.CurveDiagram.IsStrandWindow`;
* `Canon.MarkedSurface.cornerPath`.

## Main results

* `Canon.MarkedSurface.CurveDiagram.exists_strandWindow`,
  `Canon.MarkedSurface.CurveDiagram.IsStrandWindow.exists_turn`.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology Real

namespace Canon.MarkedSurface

/-- A smooth ramp: zero up to `0`, positive and increasing after, the identity from `η` on. -/
def cornerRamp (η x : ℝ) : ℝ := x * Real.smoothTransition (x / η)

section Ramp

variable {η x y : ℝ}

lemma contDiff_cornerRamp (η : ℝ) : ContDiff ℝ ∞ (cornerRamp η) :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_id.div_const η))

lemma cornerRamp_of_nonpos (hη : 0 < η) (hx : x ≤ 0) : cornerRamp η x = 0 := by
  simp [cornerRamp,
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hx hη.le)]

lemma cornerRamp_of_le (hη : 0 < η) (hx : η ≤ x) : cornerRamp η x = x := by
  simp [cornerRamp, Real.smoothTransition.one_of_one_le ((one_le_div hη).2 hx)]

lemma cornerRamp_pos (hη : 0 < η) (hx : 0 < x) : 0 < cornerRamp η x :=
  mul_pos hx (Real.smoothTransition.pos_of_pos (div_pos hx hη))

lemma abs_cornerRamp_le : |cornerRamp η x| ≤ |x| := by
  rw [cornerRamp, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (by rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _)

lemma cornerRamp_lt (hη : 0 < η) (hx : 0 < x) (hxy : x < y) :
    cornerRamp η x < cornerRamp η y := by
  calc x * Real.smoothTransition (x / η) < y * Real.smoothTransition (x / η) :=
        mul_lt_mul_of_pos_right hxy (Real.smoothTransition.pos_of_pos (div_pos hx hη))
    _ ≤ y * Real.smoothTransition (y / η) :=
        mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone (by gcongr)) (hx.trans hxy).le

lemma cornerRamp_mono (hη : 0 < η) (hxy : x ≤ y) : cornerRamp η x ≤ cornerRamp η y := by
  rcases hxy.eq_or_lt with rfl | h
  · exact le_rfl
  rcases le_or_gt x 0 with hx | hx
  · rw [cornerRamp_of_nonpos hη hx]
    rcases le_or_gt y 0 with hy | hy
    · rw [cornerRamp_of_nonpos hη hy]
    · exact (cornerRamp_pos hη hy).le
  · exact (cornerRamp_lt hη hx h).le

lemma cornerRamp_lt_of_pos (hη : 0 < η) (hy : 0 < y) (hxy : x < y) :
    cornerRamp η x < cornerRamp η y := by
  rcases le_or_gt x 0 with hx | hx
  · rw [cornerRamp_of_nonpos hη hx]
    exact cornerRamp_pos hη hy
  · exact cornerRamp_lt hη hx hxy

lemma deriv_cornerRamp_pos (hη : 0 < η) (hx : 0 < x) : 0 < deriv (cornerRamp η) x := by
  have h1 : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp)
  have h2 : HasDerivAt (fun x => Real.smoothTransition (x / η))
      (deriv Real.smoothTransition (x / η) * (1 / η)) x :=
    (h1 _).hasDerivAt.comp x ((hasDerivAt_id x).div_const η)
  have h3 := ((hasDerivAt_id' x).mul h2).deriv
  rw [show deriv (cornerRamp η) x = _ from h3]
  have h4 : 0 ≤ deriv Real.smoothTransition (x / η) := Real.smoothTransition.monotone.deriv_nonneg
  have h5 := Real.smoothTransition.pos_of_pos (div_pos hx hη)
  have h6 : 0 ≤ x * (deriv Real.smoothTransition (x / η) * (1 / η)) := by positivity
  linarith

end Ramp

/-- The signed coordinates of a rounded corner: along the first axis before `-η`, along the second
one after `η`, measured by the angle. -/
def cornerPath (m : Fin 2) (e₁ e₂ η σ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  axisPoint m (Real.tan (-(e₁ * cornerRamp η (η - σ)))) +
    axisPoint (1 - m) (Real.tan (e₂ * cornerRamp η (η + σ)))

section Path

variable {m : Fin 2} {e₁ e₂ η σ : ℝ}

lemma axisPoint_apply_other (m : Fin 2) (p : ℝ) : axisPoint m p (1 - m) = 0 := by
  fin_cases m <;> simp [axisPoint]

lemma axisPoint_zero (m : Fin 2) : axisPoint m 0 = 0 := by simp [axisPoint]

lemma cornerPath_apply_first :
    cornerPath m e₁ e₂ η σ m = Real.tan (-(e₁ * cornerRamp η (η - σ))) := by
  fin_cases m <;> simp [cornerPath, axisPoint]

lemma cornerPath_apply_second :
    cornerPath m e₁ e₂ η σ (1 - m) = Real.tan (e₂ * cornerRamp η (η + σ)) := by
  fin_cases m <;> simp [cornerPath, axisPoint]

lemma cornerPath_of_le (hη : 0 < η) (h : σ ≤ -η) :
    cornerPath m e₁ e₂ η σ = axisPoint m (Real.tan (e₁ * (σ - η))) := by
  rw [cornerPath, cornerRamp_of_nonpos hη (x := η + σ) (by linarith),
    cornerRamp_of_le hη (x := η - σ) (by linarith), mul_zero, Real.tan_zero, axisPoint_zero,
    add_zero, show -(e₁ * (η - σ)) = e₁ * (σ - η) by ring]

lemma cornerPath_of_ge (hη : 0 < η) (h : η ≤ σ) :
    cornerPath m e₁ e₂ η σ = axisPoint (1 - m) (Real.tan (e₂ * (σ + η))) := by
  rw [cornerPath, cornerRamp_of_nonpos hη (x := η - σ) (by linarith),
    cornerRamp_of_le hη (x := η + σ) (by linarith), mul_zero, neg_zero, Real.tan_zero,
    axisPoint_zero, zero_add, add_comm η σ]

variable (he₁ : e₁ ^ 2 = 1) (he₂ : e₂ ^ 2 = 1) (hη₀ : 0 < η) (hη : η < π / 4)
  (hσ : σ ∈ Ioo (-(π / 4)) (π / 4))

include he₁ hη₀ hη hσ in
lemma abs_first_angle_lt : |-(e₁ * cornerRamp η (η - σ))| < π / 2 := by
  have : |e₁| = 1 := by
    rw [← Real.sqrt_sq_eq_abs, he₁, Real.sqrt_one]
  rw [abs_neg, abs_mul, this, one_mul]
  refine abs_cornerRamp_le.trans_lt (abs_lt.2 ⟨?_, ?_⟩) <;> linarith [hσ.1, hσ.2]

include he₂ hη₀ hη hσ in
lemma abs_second_angle_lt : |e₂ * cornerRamp η (η + σ)| < π / 2 := by
  have : |e₂| = 1 := by
    rw [← Real.sqrt_sq_eq_abs, he₂, Real.sqrt_one]
  rw [abs_mul, this, one_mul]
  refine abs_cornerRamp_le.trans_lt (abs_lt.2 ⟨?_, ?_⟩) <;> linarith [hσ.1, hσ.2]

include he₁ he₂ hη₀ hη hσ in
/-- In the middle the corner is in the open quadrant of the two half axes. -/
lemma cornerPath_mem_quadrant (h : |σ| < η) :
    e₁ * cornerPath m e₁ e₂ η σ m < 0 ∧ 0 < e₂ * cornerPath m e₁ e₂ η σ (1 - m) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have p1 := cornerRamp_pos hη₀ (show 0 < η - σ by linarith)
  have p2 := cornerRamp_pos hη₀ (show 0 < η + σ by linarith)
  have a1 := abs_lt.1 (abs_first_angle_lt he₁ hη₀ hη hσ)
  have a2 := abs_lt.1 (abs_second_angle_lt he₂ hη₀ hη hσ)
  rw [cornerPath_apply_first, cornerPath_apply_second]
  constructor
  · rcases sq_eq_one_iff.1 he₁ with rfl | rfl
    · have := Real.tan_neg_of_neg_of_pi_div_two_lt (x := -(1 * cornerRamp η (η - σ)))
        (by linarith) a1.1
      linarith
    · have := Real.tan_pos_of_pos_of_lt_pi_div_two (x := -(-1 * cornerRamp η (η - σ)))
        (by linarith) a1.2
      linarith
  · rcases sq_eq_one_iff.1 he₂ with rfl | rfl
    · have := Real.tan_pos_of_pos_of_lt_pi_div_two (x := 1 * cornerRamp η (η + σ))
        (by linarith) a2.2
      linarith
    · have := Real.tan_neg_of_neg_of_pi_div_two_lt (x := -1 * cornerRamp η (η + σ))
        (by linarith) a2.1
      linarith

include he₁ he₂ hη₀ hη in
/-- The corner is injective. -/
lemma injOn_cornerPath : InjOn (cornerPath m e₁ e₂ η) (Ioo (-(π / 4)) (π / 4)) := by
  intro x hx y hy h
  have e₁' : e₁ ≠ 0 := fun e => by simp [e] at he₁
  have e₂' : e₂ ≠ 0 := fun e => by simp [e] at he₂
  have i1 := congrArg (fun z => z m) h
  have i2 := congrArg (fun z => z (1 - m)) h
  simp only [cornerPath_apply_first] at i1
  simp only [cornerPath_apply_second] at i2
  have r1 : cornerRamp η (η - x) = cornerRamp η (η - y) := mul_left_cancel₀ e₁' (neg_inj.1
    (Real.injOn_tan (abs_lt.1 (abs_first_angle_lt he₁ hη₀ hη hx))
      (abs_lt.1 (abs_first_angle_lt he₁ hη₀ hη hy)) i1))
  have r2 : cornerRamp η (η + x) = cornerRamp η (η + y) := mul_left_cancel₀ e₂'
    (Real.injOn_tan (abs_lt.1 (abs_second_angle_lt he₂ hη₀ hη hx))
      (abs_lt.1 (abs_second_angle_lt he₂ hη₀ hη hy)) i2)
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · rcases le_or_gt (η + y) 0 with h0 | h0
    · exact absurd r1.symm (cornerRamp_lt_of_pos hη₀ (by linarith) (by linarith)).ne
    · exact absurd r2 (cornerRamp_lt_of_pos hη₀ h0 (by linarith)).ne
  · exact hxy
  · rcases le_or_gt (η + x) 0 with h0 | h0
    · exact absurd r1 (cornerRamp_lt_of_pos hη₀ (by linarith) (by linarith)).ne
    · exact absurd r2.symm (cornerRamp_lt_of_pos hη₀ h0 (by linarith)).ne

include he₁ he₂ hη₀ hη in
lemma contDiffOn_cornerPath :
    ContDiffOn ℝ ∞ (cornerPath m e₁ e₂ η) (Ioo (-(π / 4)) (π / 4)) := by
  have hcos : ∀ {a : ℝ}, |a| < π / 2 → Real.cos a ≠ 0 := fun h =>
    (Real.cos_pos_of_mem_Ioo (abs_lt.1 h)).ne'
  intro s hs
  refine ContDiffAt.contDiffWithinAt (ContDiffAt.add ?_ ?_)
  · show ContDiffAt ℝ ∞ (fun σ => EuclideanSpace.single m
      (Real.tan (-(e₁ * cornerRamp η (η - σ))))) s
    refine (PiLp.contDiff_toLp.contDiffAt).comp s (contDiffAt_pi.2 fun i => ?_)
    by_cases hi : i = m
    · subst hi
      simp only [Pi.single_eq_same]
      exact ContDiffAt.comp (g := Real.tan) (f := fun σ => -(e₁ * cornerRamp η (η - σ))) s
        (Real.contDiffAt_tan.2 (hcos (abs_first_angle_lt he₁ hη₀ hη hs)))
        ((contDiff_const.mul ((contDiff_cornerRamp η).comp
          (contDiff_const.sub contDiff_id))).neg.contDiffAt)
    · simp only [Pi.single_eq_of_ne hi]
      exact contDiffAt_const
  · show ContDiffAt ℝ ∞ (fun σ => EuclideanSpace.single (1 - m)
      (Real.tan (e₂ * cornerRamp η (η + σ)))) s
    refine (PiLp.contDiff_toLp.contDiffAt).comp s (contDiffAt_pi.2 fun i => ?_)
    by_cases hi : i = 1 - m
    · subst hi
      simp only [Pi.single_eq_same]
      exact ContDiffAt.comp (g := Real.tan) (f := fun σ => e₂ * cornerRamp η (η + σ)) s
        (Real.contDiffAt_tan.2 (hcos (abs_second_angle_lt he₂ hη₀ hη hs)))
        ((contDiff_const.mul ((contDiff_cornerRamp η).comp
          (contDiff_const.add contDiff_id))).contDiffAt)
    · simp only [Pi.single_eq_of_ne hi]
      exact contDiffAt_const

include he₁ he₂ hη₀ hη hσ in
lemma deriv_cornerPath_ne_zero : deriv (cornerPath m e₁ e₂ η) σ ≠ 0 := by
  have hd := ((contDiffOn_cornerPath (m := m) he₁ he₂ hη₀ hη).differentiableOn (by simp) σ hσ
    ).differentiableAt (isOpen_Ioo.mem_nhds hσ)
  have hproj : ∀ i, HasDerivAt (fun s => cornerPath m e₁ e₂ η s i)
      (deriv (cornerPath m e₁ e₂ η) σ i) σ := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt σ hd.hasDerivAt
  intro h0
  have hr : Differentiable ℝ (cornerRamp η) := (contDiff_cornerRamp η).differentiable (by simp)
  rcases lt_or_ge σ η with h | h
  · have a := abs_first_angle_lt he₁ hη₀ hη hσ
    have h1 := (Real.hasDerivAt_tan (Real.cos_pos_of_mem_Ioo (abs_lt.1 a)).ne').comp σ
      ((((hr _).hasDerivAt.comp σ ((hasDerivAt_id σ).const_sub η)).const_mul e₁).neg)
    have h2 := (hproj m).congr_of_eventuallyEq
      (.of_forall fun s => (cornerPath_apply_first (σ := s)).symm)
    rw [h0] at h2
    have h3 := h1.unique h2
    have e₁' : e₁ ≠ 0 := fun e => by simp [e] at he₁
    have := deriv_cornerRamp_pos hη₀ (show 0 < η - σ by linarith)
    have hc := (Real.cos_pos_of_mem_Ioo (abs_lt.1 a)).ne'
    rw [Real.cos_neg] at hc
    simp [e₁', this.ne', hc] at h3
  · have a := abs_second_angle_lt he₂ hη₀ hη hσ
    have h1 := (Real.hasDerivAt_tan (Real.cos_pos_of_mem_Ioo (abs_lt.1 a)).ne').comp σ
      (((hr _).hasDerivAt.comp σ ((hasDerivAt_id σ).const_add η)).const_mul e₂)
    have h2 := (hproj (1 - m)).congr_of_eventuallyEq
      (.of_forall fun s => (cornerPath_apply_second (σ := s)).symm)
    rw [h0] at h2
    have h3 := h1.unique h2
    have e₂' : e₂ ≠ 0 := fun e => by simp [e] at he₂
    have := deriv_cornerRamp_pos hη₀ (show 0 < η + σ by linarith)
    have hc := (Real.cos_pos_of_mem_Ioo (abs_lt.1 a)).ne'
    simp [e₂', this.ne', hc] at h3

end Path

variable {S : MarkedSurface}

namespace CurveDiagram

variable (D : CurveDiagram S)

/-- The window `φ` shows the strand of the curve `i` round `s` as the axis `m`, that of `j` round
`t` as the other axis, and no other parameters. -/
structure IsStrandWindow (φ : EuclideanSpace ℝ (Fin 2) → S.carrier) (m : Fin 2)
    (i : Fin D.numCurves) (s : ℝ) (j : Fin D.numCurves) (t ρ : ℝ) : Prop where
  isPlanarWindow : IsPlanarWindow S φ
  radius_pos : 0 < ρ
  mem_left : ∀ r, |r - s| < 2 * ρ → r ∈ innerDomain (D.isArc i)
  mem_right : ∀ r, |r - t| < 2 * ρ → r ∈ innerDomain (D.isArc j)
  axis_left : ∀ p, φ (axisPoint m p) = D.curve i (s + ρ * Real.arctan p)
  axis_right : ∀ p, φ (axisPoint (1 - m) p) = D.curve j (t + ρ * Real.arctan p)
  exists_axis : ∀ k, ∀ r ∈ paramDomain (D.isArc k), D.curve k r ∈ range φ →
    ∃ (p : ℝ) (z : ℤ), (D.isArc k = true → z = 0) ∧
      (k = i ∧ r + z = s + ρ * Real.arctan p ∧ D.curve k r = φ (axisPoint m p) ∨
        k = j ∧ r + z = t + ρ * Real.arctan p ∧ D.curve k r = φ (axisPoint (1 - m) p))

variable {D} {φ : EuclideanSpace ℝ (Fin 2) → S.carrier} {m : Fin 2} {i j : Fin D.numCurves}
  {s t ρ : ℝ}

/-- The two strands may be read in the other order. -/
lemma IsStrandWindow.symm (h : D.IsStrandWindow φ m i s j t ρ) :
    D.IsStrandWindow φ (1 - m) j t i s ρ := by
  have e : 1 - (1 - m) = m := sub_sub_cancel _ _
  refine ⟨h.isPlanarWindow, h.radius_pos, h.mem_right, h.mem_left, h.axis_right,
    fun p => by rw [e]; exact h.axis_left p, fun k r hr hrφ => ?_⟩
  obtain ⟨p, z, hz, hcase⟩ := h.exists_axis k r hr hrφ
  exact ⟨p, z, hz, by rw [e]; exact hcase.symm⟩

lemma IsStrandWindow.apply_zero (h : D.IsStrandWindow φ m i s j t ρ) : φ 0 = D.curve i s := by
  have := h.axis_left 0
  rwa [axisPoint_zero, Real.arctan_zero, mul_zero, add_zero] at this

/-- A point of the diagram in the window is on an axis. -/
lemma IsStrandWindow.eq_zero_or (h : D.IsStrandWindow φ m i s j t ρ)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : φ w ∈ D.image) : w m = 0 ∨ w (1 - m) = 0 := by
  obtain ⟨k, r, hr, he⟩ := mem_image.1 hw
  obtain ⟨p, z, -, ⟨-, -, e⟩ | ⟨-, -, e⟩⟩ := h.exists_axis k r hr (he ▸ mem_range_self w)
  · rw [h.isPlanarWindow.2.1 (he.symm.trans e)]
    exact .inr (axisPoint_apply_other m p)
  · rw [h.isPlanarWindow.2.1 (he.symm.trans e)]
    have := axisPoint_apply_other (1 - m) p
    rw [sub_sub_cancel] at this
    exact .inl this

/-- Only the two strands pass through the crossing of a window. -/
lemma IsStrandWindow.eq_of_apply_eq_zero (h : D.IsStrandWindow φ m i s j t ρ) {k : Fin D.numCurves}
    {r : ℝ} (hr : r ∈ paramDomain (D.isArc k)) (he : D.curve k r = φ 0) :
    ∃ z : ℤ, (k = i ∧ r + z = s) ∨ (k = j ∧ r + z = t) := by
  obtain ⟨p, z, -, hcase⟩ := h.exists_axis k r hr (he ▸ mem_range_self _)
  have hp : ∀ n : Fin 2, D.curve k r = φ (axisPoint n p) → p = 0 := fun n e => by
    have := congrArg (fun w => w n) (h.isPlanarWindow.2.1 (he.symm.trans e))
    simpa [axisPoint_apply_self] using this.symm
  rcases hcase with ⟨hk, hrz, e⟩ | ⟨hk, hrz, e⟩ <;>
    rw [hp _ e, Real.arctan_zero, mul_zero, add_zero] at hrz
  exacts [⟨z, .inl ⟨hk, hrz⟩⟩, ⟨z, .inr ⟨hk, hrz⟩⟩]

variable (D) in
/-- A crossing has a window with its two given strands in every neighbourhood. -/
theorem exists_strandWindow (hs : s ∈ innerDomain (D.isArc i)) (ht : t ∈ innerDomain (D.isArc j))
    (he : D.curve i s = D.curve j t) (hne : ¬(i = j ∧ ∃ k : ℤ, t = s + k)) {U : Set S.carrier}
    (hU : U ∈ 𝓝 (D.curve i s)) :
    ∃ φ m ρ, D.IsStrandWindow φ m i s j t ρ ∧ range φ ⊆ U := by
  obtain ⟨φ, k, a, ρ, hF, h0, hsub⟩ :=
    exists_crossingFrame (x := D.curve i s) ⟨i, j, s, hs, t, ht, rfl, he.symm, hne⟩ hU
  have hu : (0 : ℝ) ∈ (univ : Set ℝ) := trivial
  have hφ := hF.isPlanarWindow 0 hu
  -- the two strands are the axes, met at the crossing
  have key : ∀ (q : Fin D.numCurves) (r : ℝ), r ∈ innerDomain (D.isArc q) →
      D.curve q r = φ 0 → ∃ (n : Fin 2) (z : ℤ), q = k n ∧ (D.isArc q = true → z = 0) ∧
        r + z = a n := fun q r hr hqr => by
    obtain ⟨n, p, z, rfl, hz, hrz⟩ :=
      hF.exists_axis 0 hu q r (innerDomain_subset _ hr) (hqr ▸ mem_range_self _)
    refine ⟨n, z, rfl, hz, ?_⟩
    have := hF.axis_eq 0 hu n p
    rw [← hrz, D.isTransverse.apply_add_int hz, hqr] at this
    have hp := congrArg (fun w => w n) (hφ.2.1 this)
    simp [axisPoint_apply_self] at hp
    rwa [hp, Real.arctan_zero, mul_zero, add_zero] at hrz
  obtain ⟨n, z, rfl, hz, hsn⟩ := key i s hs h0.symm
  obtain ⟨n', z', rfl, hz', htn⟩ := key j t ht (he.symm.trans h0.symm)
  obtain rfl : n' = 1 - n := by
    have : n' ≠ n := by
      rintro rfl
      exact hne ⟨rfl, z - z', by push_cast; linarith⟩
    fin_cases n <;> fin_cases n' <;> simp_all
  have hin : ∀ {q : Fin D.numCurves} {r : ℝ} {z : ℤ}, (D.isArc q = true → z = 0) →
      r + z ∈ innerDomain (D.isArc q) → r ∈ innerDomain (D.isArc q) := fun {q r z} hz h => by
    cases hq : D.isArc q
    · trivial
    · simpa [hq, hz hq] using h
  refine ⟨φ, n, ρ, ⟨hφ, hF.radius_pos, fun r hr => hin hz (hF.mem_innerDomain 0 hu n _ ?_),
    fun r hr => hin hz' (hF.mem_innerDomain 0 hu (1 - n) _ ?_), fun p => ?_, fun p => ?_,
    fun q r hr hrφ => ?_⟩, hsub⟩
  · rw [← hsn, add_sub_add_right_eq_sub]; exact hr
  · rw [← htn, add_sub_add_right_eq_sub]; exact hr
  · rw [hF.axis_eq 0 hu n p, ← hsn, add_right_comm, D.isTransverse.apply_add_int hz]
  · rw [hF.axis_eq 0 hu (1 - n) p, ← htn, add_right_comm, D.isTransverse.apply_add_int hz']
  · obtain ⟨n'', p, w, rfl, hw, hrw⟩ := hF.exists_axis 0 hu q r hr hrφ
    have hpt : D.curve (k n'') r = φ (axisPoint n'' p) := by
      rw [hF.axis_eq 0 hu n'' p, ← hrw, D.isTransverse.apply_add_int hw]
    by_cases hn : n'' = n
    · subst hn
      refine ⟨p, w - z, fun hA => ?_, .inl ⟨rfl, by push_cast; linarith, hpt⟩⟩
      rw [hw hA, hz hA, sub_zero]
    · obtain rfl : n'' = 1 - n := by fin_cases n <;> fin_cases n'' <;> simp_all
      refine ⟨p, w - z', fun hA => ?_, .inr ⟨rfl, by push_cast; linarith, hpt⟩⟩
      rw [hw hA, hz' hA, sub_zero]

/-- **Turning at a crossing.** -/
theorem IsStrandWindow.exists_turn (h : D.IsStrandWindow φ m i s j t ρ) {e₁ e₂ h₀ : ℝ}
    (he₁ : e₁ ^ 2 = 1) (he₂ : e₂ ^ 2 = 1) (hh₀ : 0 < h₀) (hh₁ : h₀ < ρ / 4) :
    ∃ γ : ℝ → S.carrier,
      ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (Ioo (-(ρ / 2)) (ρ / 2)) ∧
      (∀ x ∈ Ioo (-(ρ / 2)) (ρ / 2), curveVelocityWithin S false γ x ≠ 0 ∧ γ x ∈ range φ) ∧
      (∀ x ∈ Ioc (-(ρ / 2)) (-h₀), γ x = D.curve i (s + e₁ * (x - h₀))) ∧
      (∀ x ∈ Ico h₀ (ρ / 2), γ x = D.curve j (t + e₂ * (x + h₀))) ∧
      (∀ x, |x| < h₀ →
        γ x ∈ φ '' {w | e₁ * w m < 0 ∧ 0 < e₂ * w (1 - m)} ∧ γ x ∉ D.image) ∧
      InjOn γ (Ioo (-(ρ / 2)) (ρ / 2)) := by
  have hρ := h.radius_pos
  have hπ : (2 : ℝ) < π := by linarith [Real.pi_gt_three]
  set η := h₀ / ρ
  have hη₀ : 0 < η := div_pos hh₀ hρ
  have hη : η < π / 4 := by
    rw [div_lt_iff₀ hρ]; nlinarith
  set C := cornerPath m e₁ e₂ η
  have hmem : ∀ x ∈ Ioo (-(ρ / 2)) (ρ / 2), x / ρ ∈ Ioo (-(π / 4)) (π / 4) := fun x hx => by
    constructor
    · rw [lt_div_iff₀ hρ]; nlinarith [hx.1]
    · rw [div_lt_iff₀ hρ]; nlinarith [hx.2]
  have hφ := h.isPlanarWindow
  have hCd : ∀ x ∈ Ioo (-(ρ / 2)) (ρ / 2), ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun y => C (y / ρ)) x :=
    fun x hx => ((((contDiffOn_cornerPath (m := m) he₁ he₂ hη₀ hη).contDiffAt
      (isOpen_Ioo.mem_nhds (hmem x hx))).comp x (contDiff_id.div_const ρ).contDiffAt)).contMDiffAt
  refine ⟨fun x => φ (C (x / ρ)), fun x hx => ?_, fun x hx => ⟨?_, mem_range_self _⟩,
    fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx y hy he => ?_⟩
  · exact ((hφ.1 _).comp x (hCd x hx)).contMDiffWithinAt
  · have hC : HasDerivAt C (deriv C (x / ρ)) (x / ρ) :=
      (((contDiffOn_cornerPath (m := m) he₁ he₂ hη₀ hη).differentiableOn (by simp) _
        (hmem x hx)).differentiableAt (isOpen_Ioo.mem_nhds (hmem x hx))).hasDerivAt
    have hd : HasDerivAt (fun y => C (y / ρ)) ((1 / ρ) • deriv C (x / ρ)) x :=
      HasDerivAt.scomp (g₁ := C) (h := fun y : ℝ => y / ρ) x hC ((hasDerivAt_id' x).div_const ρ)
    have hm : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 2) (fun y => C (y / ρ)) x
        (ContinuousLinearMap.toSpanSingleton ℝ ((1 / ρ) • deriv C (x / ρ))) :=
      hasMFDerivAt_iff_hasFDerivAt.2 hd.hasFDerivAt
    show mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (φ ∘ fun y => C (y / ρ)) univ x (1 : ℝ) ≠ 0
    rw [mfderivWithin_univ,
      ((((hφ.1 _).mdifferentiableAt (by simp)).hasMFDerivAt).comp x hm).mfderiv]
    intro h0
    have h1 : (ContinuousLinearMap.toSpanSingleton ℝ ((1 / ρ) • deriv C (x / ρ))) (1 : ℝ) = 0 :=
      hφ.injective_mfderiv _ (h0.trans (map_zero _).symm)
    rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul, smul_eq_zero] at h1
    exact h1.elim (by positivity) (deriv_cornerPath_ne_zero he₁ he₂ hη₀ hη (hmem x hx))
  · show φ (cornerPath m e₁ e₂ η (x / ρ)) = _
    rw [cornerPath_of_le hη₀ (by rw [← neg_div]; exact div_le_div_of_nonneg_right hx.2 hρ.le),
      h.axis_left, Real.arctan_tan]
    · congr 1; simp only [η]; field_simp
    all_goals
      have h1 : (x - h₀) / ρ = x / ρ - η := by simp only [η]; rw [sub_div]
      have h2 : -(π / 2) < (x - h₀) / ρ ∧ (x - h₀) / ρ < π / 2 :=
        ⟨by rw [lt_div_iff₀ hρ]; nlinarith [hx.1], by rw [div_lt_iff₀ hρ]; nlinarith [hx.2]⟩
      rcases sq_eq_one_iff.1 he₁ with rfl | rfl <;> linarith
  · show φ (cornerPath m e₁ e₂ η (x / ρ)) = _
    rw [cornerPath_of_ge hη₀ (div_le_div_of_nonneg_right hx.1 hρ.le), h.axis_right,
      Real.arctan_tan]
    · congr 1; simp only [η]; field_simp
    all_goals
      have h1 : (x + h₀) / ρ = x / ρ + η := by simp only [η]; rw [add_div]
      have h2 : -(π / 2) < (x + h₀) / ρ ∧ (x + h₀) / ρ < π / 2 :=
        ⟨by rw [lt_div_iff₀ hρ]; nlinarith [hx.1], by rw [div_lt_iff₀ hρ]; nlinarith [hx.2]⟩
      rcases sq_eq_one_iff.1 he₂ with rfl | rfl <;> linarith
  · obtain ⟨h1, h2⟩ := abs_lt.1 hx
    have hI := hmem x ⟨by linarith, by linarith⟩
    have hq := cornerPath_mem_quadrant (m := m) he₁ he₂ hη₀ hη hI
      (by rw [abs_div, abs_of_pos hρ]; exact div_lt_div_of_pos_right hx hρ)
    refine ⟨mem_image_of_mem φ hq, fun hD => ?_⟩
    rcases h.eq_zero_or hD with e | e <;>
        rw [show C (x / ρ) = cornerPath m e₁ e₂ η (x / ρ) from rfl] at e
    · rw [e, mul_zero] at hq; exact hq.1.false
    · rw [e, mul_zero] at hq; exact hq.2.false
  · have := injOn_cornerPath he₁ he₂ hη₀ hη (hmem x hx) (hmem y hy) (hφ.2.1 he)
    field_simp at this
    exact this

/-- Near the crossing a strand stays in the window. -/
lemma IsStrandWindow.mem_range (h : D.IsStrandWindow φ m i s j t ρ) {r : ℝ} (hr : |r - s| < ρ) :
    D.curve i r ∈ range φ := by
  have hρ := h.radius_pos
  obtain ⟨h1, h2⟩ := abs_lt.1 hr
  have h3 : -1 < (r - s) / ρ := by rw [lt_div_iff₀ hρ]; linarith
  have h4 : (r - s) / ρ < 1 := by rw [div_lt_iff₀ hρ]; linarith
  refine ⟨axisPoint m (Real.tan ((r - s) / ρ)), ?_⟩
  rw [h.axis_left, Real.arctan_tan (by linarith [Real.two_le_pi]) (by linarith [Real.two_le_pi])]
  congr 1
  field_simp
  ring

/-- A window lies in one component of the free points. -/
lemma IsStrandWindow.joined (h : D.IsStrandWindow φ m i s j t ρ) {x₀ : S.freePoints}
    (hj : Joined x₀ ⟨φ 0, h.isPlanarWindow.mem_freePoints 0⟩)
    (w : EuclideanSpace ℝ (Fin 2)) : Joined x₀ ⟨φ w, h.isPlanarWindow.mem_freePoints w⟩ :=
  hj.trans ⟨(Path.segment 0 w).map
    (f := fun z => (⟨φ z, h.isPlanarWindow.mem_freePoints z⟩ : S.freePoints))
    (h.isPlanarWindow.1.continuous.subtype_mk _)⟩

/-- A path in a window from one strand to the other has the value of the two half strands. -/
theorem IsStrandWindow.segmentValue_eq_mul (h : D.IsStrandWindow φ m i s j t ρ)
    {x₀ : S.freePoints} (hj : Joined x₀ ⟨φ 0, h.isPlanarWindow.mem_freePoints 0⟩)
    {f : ℝ → S.carrier} {a b A B : ℝ} (hf : RunsIn x₀ f (uIcc a b))
    (hfr : MapsTo f (uIcc a b) (range φ)) (hA : |A - s| < ρ) (hB : |B - t| < ρ)
    (ha : f a = D.curve i A) (hb : f b = D.curve j B) :
    segmentValue x₀ f a b =
      segmentValue x₀ (D.curve i) A s * segmentValue x₀ (D.curve j) t B := by
  have hρ := h.radius_pos
  have hstrand : ∀ {φ' : EuclideanSpace ℝ (Fin 2) → S.carrier} {m' : Fin 2}
      {k l : Fin D.numCurves} {σ τ ρ' C : ℝ}, D.IsStrandWindow φ' m' k σ l τ ρ' → |C - σ| < ρ' →
      ∀ hmem : φ' 0 ∈ S.freePoints, Joined x₀ ⟨φ' 0, hmem⟩ →
      RunsIn x₀ (D.curve k) (uIcc C σ) ∧ MapsTo (D.curve k) (uIcc C σ) (range φ') :=
    fun {φ' m' k l σ τ ρ' C} h' hC _ hj' => by
    have hin : ∀ r ∈ uIcc C σ, |r - σ| < ρ' := fun r hr =>
      (abs_sub_comm r σ).trans_lt ((abs_sub_right_of_mem_uIcc hr).trans_lt (by rwa [abs_sub_comm]))
    refine ⟨D.runsIn_curve isPreconnected_uIcc
      (fun r hr => h'.mem_left r ((hin r hr).trans (by linarith [h'.radius_pos])))
      right_mem_uIcc ?_, fun r hr => h'.mem_range (hin r hr)⟩
    convert hj' using 2
    exact h'.apply_zero.symm
  obtain ⟨w₁, hw₁⟩ := h.mem_range hA
  obtain ⟨w₂, hw₂⟩ := h.symm.mem_range hB
  let β : ℝ → S.carrier := fun x => φ (max (-x) 0 • w₁ + max x 0 • w₂)
  have hβ : ∀ u v, RunsIn x₀ β (uIcc u v) := fun u v =>
    ⟨(h.isPlanarWindow.1.continuous.comp (by fun_prop)).continuousOn,
      fun x _ => ⟨h.isPlanarWindow.mem_freePoints _, h.joined hj _⟩⟩
  have hβr : ∀ u v, MapsTo β (uIcc u v) (range φ) := fun u v x _ => mem_range_self _
  have b0 : β 0 = φ 0 := by simp [β]
  have b1 : β (-1) = φ w₁ := by simp [β]
  have b2 : β 1 = φ w₂ := by simp [β]
  rw [h.isPlanarWindow.segmentValue_eq_segmentValue hf (hβ (-1) 1) hfr (hβr _ _)
      (by rw [ha, b1, hw₁]) (by rw [hb, b2, hw₂]),
    ← segmentValue_mul (l := -1) (u := 1) (by norm_num) (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num)
      (by norm_num) (uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1) ▸ hβ (-1) 1)]
  obtain ⟨r1, m1⟩ := hstrand h hA _ hj
  obtain ⟨r2, m2⟩ := hstrand h.symm hB _ hj
  congr 1
  · exact h.isPlanarWindow.segmentValue_eq_segmentValue (hβ _ _) r1 (hβr _ _) m1
      (b1.trans hw₁) (b0.trans h.apply_zero)
  · rw [uIcc_comm] at r2 m2
    exact h.isPlanarWindow.segmentValue_eq_segmentValue (hβ _ _) r2 (hβr _ _) m2
      (b0.trans h.symm.apply_zero) (b2.trans hw₂)

end CurveDiagram

end Canon.MarkedSurface
