/-
The loops about the three ends of the plane without two points, through path transports.
-/
import Canon.Lemmas.Covering.TransportPotential
import Canon.Lemmas.FundamentalGroup.FramedCover
import Canon.Other.Proofs.Lemmas.Analysis.SlitEnds
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible

/-!
# Two halves of the plane without two points

The plane without `-1` and `1` is covered by two simply connected open sets, each containing a
closed half plane, which meet in three parts.  A path transport has potentials on both, and the
quotient of the potentials has one value on each part: trivial on the middle one after
normalising, and two elements `a` and `b` on the outer ones.  The circles about the three ends,
read from the middle, are `a`, `b⁻¹` and `a * b⁻¹`.

## Main definitions

* `NormalSurfaces.Conjugacy.PuncturedPlane`, `PuncturedPlane.half`, `PuncturedPlane.endPt`.

## Main results

* `PuncturedPlane.gap_mem`: the quotient of the potentials has three values.
* `PuncturedPlane.end_eq`: the circles about the ends.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

open Set Topology
open scoped Real

namespace NormalSurfaces.Conjugacy

/-- The plane without `-1` and `1`. -/
abbrev PuncturedPlane : Type :=
  ↥({-1, 1}ᶜ : Set ℂ)

namespace PuncturedPlane

/-- The sign of a half: upper for `true`. -/
def halfSign (ε : Bool) : ℝ :=
  bif ε then 1 else -1

theorem halfSign_mul_self (ε : Bool) : halfSign ε * halfSign ε = 1 := by
  cases ε <;> norm_num [halfSign]

/-- The change of height which takes a half to the upper half plane. -/
def lift (ε : Bool) : ℂ ≃ₜ ℂ where
  toFun z := ⟨z.re, halfSign ε * z.im + |z.re ^ 2 - 1|⟩
  invFun z := ⟨z.re, halfSign ε * (z.im - |z.re ^ 2 - 1|)⟩
  left_inv z := Complex.ext rfl (by
    show halfSign ε * (halfSign ε * z.im + |z.re ^ 2 - 1| - |z.re ^ 2 - 1|) = z.im
    rw [add_sub_cancel_right, ← mul_assoc, halfSign_mul_self, one_mul])
  right_inv z := Complex.ext rfl (by
    show halfSign ε * (halfSign ε * (z.im - |z.re ^ 2 - 1|)) + |z.re ^ 2 - 1| = z.im
    rw [← mul_assoc, halfSign_mul_self, one_mul, sub_add_cancel])
  continuous_toFun := by
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  continuous_invFun := by
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop

/-- A half: an open set with the closed half plane of the sign, less the two points. -/
def half (ε : Bool) : Set PuncturedPlane :=
  (fun z => lift ε z.1) ⁻¹' {w : ℂ | 0 < w.im}

theorem mem_half {ε : Bool} {z : PuncturedPlane} :
    z ∈ half ε ↔ 0 < halfSign ε * z.1.im + |z.1.re ^ 2 - 1| :=
  Iff.rfl

theorem isOpen_half (ε : Bool) : IsOpen (half ε) :=
  (isOpen_lt continuous_const Complex.continuous_im).preimage
    ((lift ε).continuous.comp continuous_subtype_val)

theorem simplyConnectedSpace_half (ε : Bool) : SimplyConnectedSpace (half ε) := by
  refine (StarConvex.isSimplyConnected_preimage (c := Complex.I)
    ((lift ε).isEmbedding.comp IsEmbedding.subtypeVal)
    ((convex_halfSpace_im_gt 0).starConvex (by simp)) (by simp) fun w hw => ?_).simplyConnectedSpace
  refine ⟨⟨(lift ε).symm w, ?_⟩, (lift ε).apply_symm_apply w⟩
  have key : ∀ x : ℂ, x = -1 ∨ x = 1 → ¬ 0 < (lift ε x).im := fun x hx h => by
    rcases hx with rfl | rfl <;> simp [lift] at h
  intro hx
  exact key _ hx (by rw [(lift ε).apply_symm_apply]; exact hw)

/-- A point not below the axis for the sign lies in the half. -/
theorem mem_half_of_nonneg {ε : Bool} {z : PuncturedPlane} (h : 0 ≤ halfSign ε * z.1.im) :
    z ∈ half ε := by
  rw [mem_half]
  rcases h.lt_or_eq with h' | h'
  · positivity
  · rw [← h', zero_add, abs_pos, sub_ne_zero]
    have him : z.1.im = 0 := by
      cases ε <;> simp [halfSign] at h' <;> linarith
    intro hsq
    rcases sq_eq_one_iff.1 hsq with hre | hre
    · exact z.2 (.inr (Complex.ext (by simpa using hre) (by simpa using him)))
    · exact z.2 (.inl (Complex.ext (by simpa using hre) (by simpa using him)))

/-- A real point other than the two punctures. -/
def realPt (x : ℝ) (hx : x ^ 2 ≠ 1) : PuncturedPlane :=
  ⟨x, by rintro (h | h) <;> exact hx (by simp_all [Complex.ext_iff])⟩

/-- The middle. -/
def origin : PuncturedPlane :=
  realPt 0 (by norm_num)

variable {G : Type*} [Group G] {τ : PathTransport PuncturedPlane G} {v : Bool → PuncturedPlane → G}
  (hv : ∀ ε, τ.IsPotentialOn (half ε) (v ε)) (h0 : ∀ ε, v ε origin = 1)

/-- The quotient of the two potentials at a point. -/
def gap (v : Bool → PuncturedPlane → G) (z : PuncturedPlane) : G :=
  v true z * (v false z)⁻¹

include hv in
/-- Along a segment in both halves the quotient is constant. -/
theorem gap_eq_of_segment (z w : PuncturedPlane)
    (h : ∀ u ∈ segment ℝ z.1 w.1, |u.im| < |u.re ^ 2 - 1|) : gap v z = gap v w := by
  have hne : ∀ u ∈ segment ℝ z.1 w.1, u ∈ ({-1, 1}ᶜ : Set ℂ) := by
    rintro u hu (rfl | rfl) <;> simpa using h _ hu
  let p : Path z w :=
    { toFun := fun t =>
        ⟨Path.segment z.1 w.1 t, hne _ (by rw [← Path.range_segment]; exact ⟨t, rfl⟩)⟩
      continuous_toFun := (Path.segment z.1 w.1).continuous.subtype_mk _
      source' := Subtype.ext (Path.segment z.1 w.1).source
      target' := Subtype.ext (Path.segment z.1 w.1).target }
  have hp : ∀ ε t, p t ∈ half ε := fun ε t => by
    have := h (p t).1 (by rw [← Path.range_segment]; exact ⟨t, rfl⟩)
    rw [mem_half]
    rcases abs_lt.1 this with ⟨h1, h2⟩
    cases ε <;> simp only [halfSign, cond_true, cond_false] <;> linarith
  have := (hv true p (hp true)).symm.trans (hv false p (hp false))
  calc v true z * (v false z)⁻¹ = v true z * ((v false z)⁻¹ * v false w) * (v false w)⁻¹ := by group
    _ = v true w * (v false w)⁻¹ := by rw [← this]; group

include hv in
/-- The quotient on a part is its value at a real point of the part. -/
theorem gap_eq_realPt {z : PuncturedPlane} (hz : z ∈ half true) (hz' : z ∈ half false) (c : ℝ)
    (hc : c ^ 2 ≠ 1) (hseg : ∀ x ∈ Set.uIcc z.1.re c, x ^ 2 ≠ 1) :
    gap v z = gap v (realPt c hc) := by
  have him : |z.1.im| < |z.1.re ^ 2 - 1| := by
    rw [mem_half] at hz hz'
    simp only [halfSign, cond_true, cond_false] at hz hz'
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hre : z.1.re ^ 2 ≠ 1 := hseg _ Set.left_mem_uIcc
  refine (gap_eq_of_segment hv z (realPt z.1.re hre) ?_).trans
    (gap_eq_of_segment hv _ _ ?_)
  · intro u hu
    rw [segment_eq_image] at hu
    obtain ⟨θ, ⟨h1, h2⟩, rfl⟩ := hu
    simp only [realPt, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      Complex.ofReal_re, Complex.ofReal_im, smul_eq_mul, mul_zero, add_zero]
    rw [show (1 - θ) * z.1.re + θ * z.1.re = z.1.re by ring]
    refine lt_of_le_of_lt ?_ him
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 h2)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  · intro u hu
    rw [segment_eq_image] at hu
    obtain ⟨θ, hθ, rfl⟩ := hu
    simp only [realPt, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      Complex.ofReal_re, Complex.ofReal_im, smul_eq_mul, mul_zero, add_zero, abs_zero, abs_pos,
      sub_ne_zero]
    refine hseg _ ?_
    rw [← segment_eq_uIcc, segment_eq_image]
    exact ⟨θ, hθ, rfl⟩

include hv h0 in
/-- **The quotient of the potentials has three values.** -/
theorem gap_mem {z : PuncturedPlane} (hz : z ∈ half true) (hz' : z ∈ half false) :
    (z.1.re < -1 → gap v z = gap v (realPt (-2) (by norm_num))) ∧
      (1 < z.1.re → gap v z = gap v (realPt 2 (by norm_num))) ∧
      (|z.1.re| < 1 → gap v z = 1) ∧ z.1.re ^ 2 ≠ 1 := by
  refine ⟨fun h => gap_eq_realPt hv hz hz' _ _ fun x hx => ?_,
    fun h => gap_eq_realPt hv hz hz' _ _ fun x hx => ?_, fun h => ?_, ?_⟩
  · have hx' : x < -1 := lt_of_le_of_lt hx.2 (max_lt h (by norm_num))
    exact fun hc => by nlinarith
  · have hx' : 1 < x := lt_of_lt_of_le (lt_min h (by norm_num)) hx.1
    exact fun hc => by nlinarith
  · refine (gap_eq_realPt hv hz hz' 0 (by norm_num) fun x hx => ?_).trans ?_
    · have h1 : -1 < x := lt_of_lt_of_le (lt_min (abs_lt.1 h).1 (by norm_num)) hx.1
      have h2 : x < 1 := lt_of_le_of_lt hx.2 (max_lt (abs_lt.1 h).2 (by norm_num))
      exact fun hc => by nlinarith
    · show v true origin * (v false origin)⁻¹ = 1
      rw [h0, h0, inv_one, one_mul]
  · intro h
    rw [mem_half] at hz hz'
    simp only [halfSign, cond_true, cond_false, h, sub_self, abs_zero] at hz hz'
    linarith

include hv h0 in
theorem gap_trichotomy {z : PuncturedPlane} (hz : z ∈ half true) (hz' : z ∈ half false) :
    gap v z = gap v (realPt (-2) (by norm_num)) ∨ gap v z = gap v (realPt 2 (by norm_num)) ∨
      gap v z = 1 := by
  obtain ⟨h1, h2, h3, hne⟩ := gap_mem hv h0 hz hz'
  rcases lt_trichotomy z.1.re (-1) with h | h | h
  · exact .inl (h1 h)
  · exact absurd (by rw [h]; norm_num) hne
  rcases lt_trichotomy z.1.re 1 with h' | h' | h'
  · exact .inr (.inr (h3 (abs_lt.2 ⟨h, h'⟩)))
  · exact absurd (by rw [h']; norm_num) hne
  · exact .inr (.inl (h2 h'))

/-- A point of the circle about an end. -/
def endPt (l : Fin 3) {r : ℝ} (hr : 0 < r ∧ r < 1) (t : ℝ) : PuncturedPlane :=
  ⟨Complex.slitEnd l r t, Complex.slitEnd_mem_compl l hr.1 hr.2 t⟩

theorem continuous_endPt (l : Fin 3) {r : ℝ} (hr : 0 < r ∧ r < 1) : Continuous (endPt l hr) :=
  ((Complex.continuousOn_slitEnd l).comp_continuous (Continuous.prodMk_right r)
    fun _ => ⟨hr.1, mem_univ _⟩).subtype_mk _

/-- An arc about an end. -/
def endArc (l : Fin 3) {r : ℝ} (hr : 0 < r ∧ r < 1) (s t : ℝ) :
    Path (endPt l hr s) (endPt l hr t) :=
  (Path.segment s t).map (continuous_endPt l hr)

theorem endArc_mem {ε : Bool} (l : Fin 3) {r : ℝ} (hr : 0 < r ∧ r < 1) {s t : ℝ} (hst : s ≤ t)
    (h : ∀ x ∈ Icc s t, 0 ≤ halfSign ε * (Complex.slitEnd l r x).im) (u : unitInterval) :
    endArc l hr s t u ∈ half ε := by
  refine mem_half_of_nonneg ?_
  refine h (Path.segment s t u) ?_
  rw [← segment_eq_Icc hst, ← Path.range_segment]
  exact ⟨u, rfl⟩

variable {A : ℝ → G} {r : ℝ}

/-- The circle closes. -/
theorem endPt_one (l : Fin 3) (hr : 0 < r ∧ r < 1) : endPt l hr 1 = endPt l hr 0 :=
  Subtype.ext (by simpa [endPt] using Complex.slitEnd_add_int l r 0 1)

include hv in
/-- A potential along the circle about an end, on an arc in one half. -/
theorem potential_endArc (l : Fin 3) (hr : 0 < r ∧ r < 1)
    (hA : ∀ s t, τ.toFun (endArc l hr s t) = (A s)⁻¹ * A t) (ε : Bool) {s t : ℝ} (hst : s ≤ t)
    (h : ∀ x ∈ Icc s t, 0 ≤ halfSign ε * (Complex.slitEnd l r x).im) :
    (A s)⁻¹ * A t = (v ε (endPt l hr s))⁻¹ * v ε (endPt l hr t) := by
  rw [← hA, hv ε _ (endArc_mem l hr hst h)]

include hv h0 in
/-- The quotient where a circle about an end meets the axis. -/
theorem gap_endPt (l : Fin 3) (hr : 0 < r ∧ r < 1) {x : ℝ}
    (hx : (Complex.slitEnd l r x).im = 0) :
    ((Complex.slitEnd l r x).re < -1 → gap v (endPt l hr x) = gap v (realPt (-2) (by norm_num))) ∧
    (1 < (Complex.slitEnd l r x).re → gap v (endPt l hr x) = gap v (realPt 2 (by norm_num))) ∧
    (|(Complex.slitEnd l r x).re| < 1 → gap v (endPt l hr x) = 1) := by
  have hboth : ∀ ε, endPt l hr x ∈ half ε := fun ε =>
    mem_half_of_nonneg (by rw [show (endPt l hr x).1.im = 0 from hx, mul_zero])
  obtain ⟨h1, h2, h3, -⟩ := gap_mem hv h0 (hboth true) (hboth false)
  exact ⟨h1, h2, h3⟩

include hv h0 in
/-- The circle about `-1`. -/
theorem end_eq_left (hr : 0 < r ∧ r < 1)
    (hA : ∀ s t, τ.toFun (endArc 0 hr s t) = (A s)⁻¹ * A t) :
    v true (endPt 0 hr 0) * ((A 0)⁻¹ * A 1) * (v true (endPt 0 hr 0))⁻¹ =
      gap v (realPt (-2) (by norm_num)) := by
  have hpos := Real.pi_pos
  have hsin : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → 0 ≤ Real.sin (2 * π * x) := fun x h1 h2 =>
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
  have hsin' : ∀ x : ℝ, 1 / 2 ≤ x → x ≤ 1 → Real.sin (2 * π * x) ≤ 0 := fun x h1 h2 => by
    rw [← Real.sin_sub_two_pi]
    exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith) (by nlinarith)
  have him : ∀ x : ℝ, (Complex.slitEnd 0 r x).im = r * Real.sin (2 * π * x) := fun x => by
    simp [Complex.slitEnd, Complex.exp_ofReal_mul_I_im, -Complex.ofReal_mul]
  have e1 := potential_endArc hv 0 hr hA true (show (0 : ℝ) ≤ 1 / 2 by norm_num) fun x hx => by
    simp only [him, halfSign, cond_true, one_mul]
    exact mul_nonneg hr.1.le (hsin x hx.1 hx.2)
  have e2 := potential_endArc hv 0 hr hA false (show (1 / 2 : ℝ) ≤ 1 by norm_num) fun x hx => by
    simp only [him, halfSign, cond_false]
    nlinarith [hsin' x hx.1 hx.2, hr.1]
  have g0 := (gap_endPt hv h0 0 hr (x := 0) (by simp [him])).2.2 (by
    simp [Complex.slitEnd]
    rw [abs_lt]; constructor <;> linarith [hr.1, hr.2])
  have q : (2 * π * (1 / 2 : ℝ)) = π := by ring
  have g1 := (gap_endPt hv h0 0 hr (x := (1 / 2))
    (by simp only [him, q, Real.sin_pi, mul_zero])).1 (by
    simp only [Complex.slitEnd, Matrix.cons_val_zero, q, Complex.add_re,
      Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_pi]
    simp
    linarith [hr.1])
  rw [show (A 0)⁻¹ * A 1 = (A 0)⁻¹ * A (1 / 2) * ((A (1 / 2))⁻¹ * A 1) by group, e1, e2,
    endPt_one, ← g1]
  have h00 := mul_inv_eq_one.1 g0
  simp only [gap, h00]
  group

include hv h0 in
/-- The circle about `1`. -/
theorem end_eq_right (hr : 0 < r ∧ r < 1)
    (hA : ∀ s t, τ.toFun (endArc 1 hr s t) = (A s)⁻¹ * A t) :
    v true (endPt 1 hr 0) * ((A 0)⁻¹ * A 1) * (v true (endPt 1 hr 0))⁻¹ =
      (gap v (realPt 2 (by norm_num)))⁻¹ := by
  have hpos := Real.pi_pos
  have hsin : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → 0 ≤ Real.sin (2 * π * x) := fun x h1 h2 =>
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
  have hsin' : ∀ x : ℝ, 1 / 2 ≤ x → x ≤ 1 → Real.sin (2 * π * x) ≤ 0 := fun x h1 h2 => by
    rw [← Real.sin_sub_two_pi]
    exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith) (by nlinarith)
  have him : ∀ x : ℝ, (Complex.slitEnd 1 r x).im = -(r * Real.sin (2 * π * x)) := fun x => by
    simp [Complex.slitEnd, Complex.exp_ofReal_mul_I_im, -Complex.ofReal_mul]
  have e1 := potential_endArc hv 1 hr hA false (show (0 : ℝ) ≤ 1 / 2 by norm_num) fun x hx => by
    simp only [him, halfSign, cond_false, neg_mul, one_mul, neg_neg]
    exact mul_nonneg hr.1.le (hsin x hx.1 hx.2)
  have e2 := potential_endArc hv 1 hr hA true (show (1 / 2 : ℝ) ≤ 1 by norm_num) fun x hx => by
    simp only [him, halfSign, cond_true, one_mul]
    nlinarith [hsin' x hx.1 hx.2, hr.1]
  have g0 := (gap_endPt hv h0 1 hr (x := 0) (by simp [him])).2.2 (by
    simp [Complex.slitEnd]
    rw [abs_lt]; constructor <;> linarith [hr.1, hr.2])
  have q : (2 * π * (1 / 2 : ℝ)) = π := by ring
  have g1 := (gap_endPt hv h0 1 hr (x := (1 / 2))
    (by simp only [him, q, Real.sin_pi, mul_zero, neg_zero])).2.1 (by
    simp only [Complex.slitEnd, Matrix.cons_val_one, Matrix.cons_val_zero, q,
      Complex.sub_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_pi]
    simp
    linarith [hr.1])
  rw [show (A 0)⁻¹ * A 1 = (A 0)⁻¹ * A (1 / 2) * ((A (1 / 2))⁻¹ * A 1) by group, e1, e2,
    endPt_one, ← g1]
  have h00 := mul_inv_eq_one.1 g0
  simp only [gap, h00]
  group

include hv h0 in
/-- The circle about infinity. -/
theorem end_eq_top (hr : 0 < r ∧ r < 1)
    (hA : ∀ s t, τ.toFun (endArc 2 hr s t) = (A s)⁻¹ * A t) :
    v true (endPt 2 hr 0) * ((A 0)⁻¹ * A 1) * (v true (endPt 2 hr 0))⁻¹ =
      gap v (realPt (-2) (by norm_num)) * (gap v (realPt 2 (by norm_num)))⁻¹ := by
  have hpos := Real.pi_pos
  have hi := inv_pos.2 hr.1
  have hi1 : 1 < r⁻¹ := (one_lt_inv₀ hr.1).2 hr.2
  have him : ∀ x : ℝ, (Complex.slitEnd 2 r x).im = r⁻¹ * Real.cos (2 * π * x) := fun x => by
    rw [show Real.cos (2 * π * x) = Real.sin (2 * π * (x + 1 / 4)) by
      rw [mul_add, show 2 * π * (1 / 4 : ℝ) = π / 2 by ring, Real.sin_add_pi_div_two]]
    simp [Complex.slitEnd, Complex.exp_ofReal_mul_I_im, -Complex.ofReal_mul, -Complex.ofReal_inv]
  have hre : ∀ x : ℝ, (Complex.slitEnd 2 r x).re = -(r⁻¹ * Real.sin (2 * π * x)) := fun x => by
    rw [show -(r⁻¹ * Real.sin (2 * π * x)) = r⁻¹ * Real.cos (2 * π * (x + 1 / 4)) by
      rw [mul_add, show 2 * π * (1 / 4 : ℝ) = π / 2 by ring, Real.cos_add_pi_div_two, mul_neg]]
    simp [Complex.slitEnd, Complex.exp_ofReal_mul_I_re, -Complex.ofReal_mul, -Complex.ofReal_inv]
  have e1 := potential_endArc hv 2 hr hA true (show (0 : ℝ) ≤ 1 / 4 by norm_num) fun x hx => by
    simp only [him, halfSign, cond_true, one_mul]
    exact mul_nonneg hi.le (Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩)
  have e2 := potential_endArc hv 2 hr hA false (show (1 / 4 : ℝ) ≤ 3 / 4 by norm_num) fun x hx => by
    simp only [him, halfSign, cond_false]
    nlinarith [Real.cos_nonpos_of_pi_div_two_le_of_le (show π / 2 ≤ 2 * π * x by nlinarith [hx.1])
      (show 2 * π * x ≤ π + π / 2 by nlinarith [hx.2])]
  have e3 := potential_endArc hv 2 hr hA true (show (3 / 4 : ℝ) ≤ 1 by norm_num) fun x hx => by
    simp only [him, halfSign, cond_true, one_mul]
    rw [← Real.cos_sub_two_pi]
    exact mul_nonneg hi.le (Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩)
  have q1 : (2 * π * (1 / 4 : ℝ)) = π / 2 := by ring
  have q3 : (2 * π * (3 / 4 : ℝ)) = π + π / 2 := by ring
  have g1 := (gap_endPt hv h0 2 hr (x := (1 / 4)) (by simp only [him, q1, Real.cos_pi_div_two,
    mul_zero])).1 (by simp only [hre, q1, Real.sin_pi_div_two]; linarith)
  have g3 := (gap_endPt hv h0 2 hr (x := (3 / 4)) (by simp [him, q3, Real.cos_add])).2.1
    (by simp [hre, q3, Real.sin_add]; linarith)
  rw [show (A 0)⁻¹ * A 1 = (A 0)⁻¹ * A (1 / 4) * ((A (1 / 4))⁻¹ * A (3 / 4)) *
    ((A (3 / 4))⁻¹ * A 1) by group, e1, e2, e3, endPt_one, ← g1, ← g3]
  simp only [gap]
  group

include hv h0 in
/-- **The circles about the ends.** A potential `A` of the transport along the circle about an
end turns once to `a`, to `b⁻¹` or to `a * b⁻¹`, seen from the middle. -/
theorem end_eq (l : Fin 3) (hr : 0 < r ∧ r < 1)
    (hA : ∀ s t, τ.toFun (endArc l hr s t) = (A s)⁻¹ * A t) :
    v true (endPt l hr 0) * ((A 0)⁻¹ * A 1) * (v true (endPt l hr 0))⁻¹ =
      ![gap v (realPt (-2) (by norm_num)), (gap v (realPt 2 (by norm_num)))⁻¹,
        gap v (realPt (-2) (by norm_num)) * (gap v (realPt 2 (by norm_num)))⁻¹] l := by
  fin_cases l
  exacts [end_eq_left hv h0 hr hA, end_eq_right hv h0 hr hA, end_eq_top hv h0 hr hA]

end PuncturedPlane

end NormalSurfaces.Conjugacy
