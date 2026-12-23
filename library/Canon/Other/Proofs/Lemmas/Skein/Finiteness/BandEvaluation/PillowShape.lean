import Canon.Other.Proofs.Lemmas.Skein.Finiteness.FanArcProperties
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.PlanarComponent
import Canon.Other.Proofs.Lemmas.Skein.LineKink.Splice
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# The pillow with arms, seen from its centre

The pillow of thickness `c` is flat over a small disc and has an arm along each of finitely many
directions, whose section is an ellipse that is flattened towards the disc. Every ray from the
centre meets it at most once, and it crosses the rays: a curve on it is independent of every
blend of an outward vector with the radial one.
-/

noncomputable section

open Set Real
open scoped ContDiff Topology

namespace Canon.Skein

open LineKink (Space)

/-- The centre of the pillow of thickness `c`. -/
def pillowCentre (c : ℝ) : Space := !₂[0, 0, c / 2]

/-- The factor of the lateral coordinate in the section of an arm at a depth. -/
def armFactor (ρ : ℝ) : ℝ := legLevel ρ / legSpread ρ

/-- The function that is one on the arm in the direction `θ`. -/
def pillowGauge (c θ : ℝ) (q : Space) : ℝ :=
  (2 * (q 2 - c / 2) / c) ^ 2 + (armFactor (axialCoord θ q) * lateralCoord θ q / c) ^ 2

/-- The point lies over the channel of an arm, away from the middle. -/
def InArm (c θ : ℝ) (q : Space) : Prop :=
  1 / 4 < axialCoord θ q ∧ |lateralCoord θ q| < 2 * c

/-- A point of the pillow with arms in the directions `θ x`, with a vector that points out of it. -/
def IsOnPillow {κ : Type*} (c : ℝ) (θ : κ → ℝ) (q u : Space) : Prop :=
  ((q 2 - c / 2) ^ 2 = (c / 2) ^ 2 ∧ q 0 ^ 2 + q 1 ^ 2 < 1 / 9 ∧ 0 < (q 2 - c / 2) * u 2) ∨
    ∃ x, InArm c (θ x) q ∧ pillowGauge c (θ x) q = 1 ∧ axialCoord (θ x) u = 0 ∧
      (q 2 ≠ c / 2 ∨ 3 / 4 < axialCoord (θ x) q) ∧
      0 < 4 * (q 2 - c / 2) * u 2 +
        armFactor (axialCoord (θ x) q) ^ 2 * (lateralCoord (θ x) q * lateralCoord (θ x) u)

/-- The spread of a leg grows no faster than the depth. -/
theorem legSpread_mul_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    legSpread y * x ≤ legSpread x * y := by
  have hmono : legLevel x ≤ legLevel y := smoothTransition.monotone (by linarith)
  obtain ⟨⟨hl0, hl1⟩, -, -⟩ := legLevel_spec y
  obtain ⟨⟨hm0, hm1⟩, hlo, -⟩ := legLevel_spec x
  rcases le_or_gt y (1 / 2) with hy | hy
  · rw [(legSpread_spec (hx.trans_le hxy)).2.1 hy, (legSpread_spec hx).2.1 (hxy.trans hy)]
    linarith
  rcases le_or_gt x (1 / 2) with hx' | hx'
  · rw [(legSpread_spec hx).2.1 hx', legSpread]
    nlinarith [mul_nonneg (mul_nonneg hx.le hl0) (show 0 ≤ 2 * y - 1 by linarith)]
  · simp only [legSpread]
    nlinarith [mul_nonneg (sub_nonneg.2 hmono) (mul_nonneg hx.le (show 0 ≤ 2 * y - 1 by linarith)),
      mul_nonneg hm0 (sub_nonneg.2 hxy)]

/-- The depth times the factor does not decrease. -/
theorem armFactor_mul_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    x * armFactor x ≤ y * armFactor y := by
  obtain ⟨⟨hsx, -⟩, -⟩ := legSpread_spec hx
  obtain ⟨⟨hsy, -⟩, -⟩ := legSpread_spec (hx.trans_le hxy)
  rw [armFactor, armFactor, mul_div, mul_div, div_le_div_iff₀ hsx hsy]
  have := legSpread_mul_le hx hxy
  have hmono : legLevel x ≤ legLevel y := smoothTransition.monotone (by linarith)
  obtain ⟨⟨hl0, -⟩, -⟩ := legLevel_spec x
  calc x * legLevel x * legSpread y = legLevel x * (legSpread y * x) := by ring
    _ ≤ legLevel y * (legSpread x * y) :=
        mul_le_mul hmono this (mul_nonneg hsy.le hx.le) (hl0.trans hmono)
    _ = y * legLevel y * legSpread x := by ring

/-- The factor is nonnegative, vanishes near the centre and is one on the straight part. -/
theorem armFactor_spec {ρ : ℝ} (hρ : 0 < ρ) :
    0 ≤ armFactor ρ ∧ (ρ ≤ 1 / 2 → armFactor ρ = 0) ∧ (3 / 4 ≤ ρ → armFactor ρ = 1) := by
  obtain ⟨⟨hs, -⟩, -, hs1⟩ := legSpread_spec hρ
  obtain ⟨⟨hl, -⟩, hl0, hl1⟩ := legLevel_spec ρ
  exact ⟨div_nonneg hl hs.le, fun h => by rw [armFactor, hl0 h, zero_div],
    fun h => by rw [armFactor, hl1 h, hs1 h, div_one]⟩

variable {κ : Type*} {c : ℝ} {θ : κ → ℝ}

/-- The coordinates of a point of a ray from the centre. -/
theorem coord_ray (α : ℝ) (l : ℝ) (q : Space) :
    axialCoord α (pillowCentre c + l • (q - pillowCentre c)) = l * axialCoord α q ∧
      lateralCoord α (pillowCentre c + l • (q - pillowCentre c)) = l * lateralCoord α q ∧
      (pillowCentre c + l • (q - pillowCentre c)) 2 - c / 2 = l * (q 2 - c / 2) := by
  simp [axialCoord_apply, lateralCoord_apply, pillowCentre]
  constructor <;> ring

/-- Along a ray the gauge of an arm grows. -/
theorem pillowGauge_ray_lt (hc : c ≠ 0) {α l : ℝ} {q : Space} (hl : 1 < l)
    (hA : 0 < axialCoord α q) (h : pillowGauge c α q = 1)
    (hz : q 2 ≠ c / 2 ∨ 3 / 4 < axialCoord α q) :
    1 < pillowGauge c α (pillowCentre c + l • (q - pillowCentre c)) := by
  obtain ⟨e1, e2, e3⟩ := coord_ray (c := c) α l q
  rw [pillowGauge, e1, e2, e3]
  rw [pillowGauge] at h
  set A := axialCoord α q
  set L := lateralCoord α q
  set z := q 2 - c / 2 with hz_def
  have hmono := armFactor_mul_mono hA (le_mul_of_one_le_left hA.le hl.le)
  have hf := (armFactor_spec hA).1
  have hle : armFactor A ≤ l * armFactor (l * A) :=
    le_of_mul_le_mul_left (by linarith) hA
  have hl2 : 1 < l ^ 2 := by nlinarith
  have hterm : (armFactor A * L / c) ^ 2 ≤ (armFactor (l * A) * (l * L) / c) ^ 2 := by
    rw [show armFactor (l * A) * (l * L) / c = l * armFactor (l * A) * (L / c) by ring,
      show armFactor A * L / c = armFactor A * (L / c) by ring, mul_pow, mul_pow _ (L / c)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hf hle 2) (sq_nonneg _)
  rcases eq_or_ne z 0 with hz0 | hz0
  · have hA' : 3 / 4 < A := hz.resolve_left fun h => h (by linarith)
    rw [(armFactor_spec hA).2.2 hA'.le, hz0] at h
    rw [(armFactor_spec (by positivity : 0 < l * A)).2.2 (by nlinarith), hz0]
    simp only [mul_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add, one_mul] at h ⊢
    rw [show l * L / c = l * (L / c) by ring, mul_pow, h]
    linarith
  · have : 0 < (2 * z / c) ^ 2 := by positivity
    rw [show 2 * (l * z) / c = l * (2 * z / c) by ring, mul_pow]
    nlinarith

/-- The heights of the pillow stay within its thickness. -/
theorem IsOnPillow.sq_height_le (hc : 0 < c) {q u : Space} (h : IsOnPillow c θ q u) :
    (q 2 - c / 2) ^ 2 ≤ (c / 2) ^ 2 := by
  rcases h with ⟨h, -⟩ | ⟨x, -, h, -⟩
  · exact h.le
  · rw [pillowGauge, div_pow] at h
    have h2 : (2 * (q 2 - c / 2)) ^ 2 / c ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (armFactor (axialCoord (θ x) q) * lateralCoord (θ x) q / c)]
    rw [div_le_one (by positivity)] at h2
    nlinarith

/-- The depth along any direction is bounded by the horizontal distance. -/
theorem sq_axialCoord_le (α : ℝ) (q : Space) : axialCoord α q ^ 2 ≤ q 0 ^ 2 + q 1 ^ 2 := by
  have h := norm_sq_eq_coord α q
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  nlinarith [sq_nonneg (lateralCoord α q)]

/-- Near the disc an arm is flat. -/
theorem sq_height_of_gauge (hc : c ≠ 0) {α : ℝ} {q : Space} (hA : 0 < axialCoord α q)
    (hA' : axialCoord α q ≤ 1 / 2) : pillowGauge c α q = 1 ↔ (q 2 - c / 2) ^ 2 = (c / 2) ^ 2 := by
  rw [pillowGauge, (armFactor_spec hA).2.1 hA']
  simp only [zero_mul, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, div_pow]
  rw [div_eq_one_iff_eq (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- Channels of different arms meet only over the disc: the directions are told apart there. -/
def AreSeparated (c : ℝ) (θ : κ → ℝ) : Prop :=
  ∀ x y, ∀ q : Space, |lateralCoord (θ x) q| ≤ 2 * c → 1 / 4 ≤ axialCoord (θ x) q →
    |lateralCoord (θ y) q| ≤ 2 * c → 0 ≤ axialCoord (θ y) q → θ x = θ y

private theorem eq_one_of_ray_aux (hc : 0 < c) (hsep : AreSeparated c θ) {q u q' u' : Space}
    (h : IsOnPillow c θ q u) (h' : IsOnPillow c θ q' u') {l : ℝ} (hl : 1 ≤ l)
    (he : q' = pillowCentre c + l • (q - pillowCentre c)) : l = 1 := by
  by_contra hne
  have hl1 : 1 < l := lt_of_le_of_ne hl (Ne.symm hne)
  have hflat : (q 2 - c / 2) ^ 2 = (c / 2) ^ 2 → False := fun hz => by
    have := h'.sq_height_le hc
    rw [he, (coord_ray (c := c) 0 l q).2.2, mul_pow, hz] at this
    nlinarith [show 0 < (c / 2) ^ 2 by positivity, show 1 < l ^ 2 by nlinarith]
  rcases h with ⟨hz, -⟩ | ⟨x, ⟨hA, hL⟩, hG, -, hz, -⟩
  · exact hflat hz
  obtain ⟨e1, e2, -⟩ := coord_ray (c := c) (θ x) l q
  rcases h' with ⟨-, hr, -⟩ | ⟨y, ⟨hA', hL'⟩, hG', -⟩
  · have h1 := sq_axialCoord_le (θ x) q'
    rw [he, e1] at h1
    rw [he] at hr
    refine hflat ((sq_height_of_gauge hc.ne' (by linarith) ?_).1 hG)
    nlinarith [le_mul_of_one_le_left (by linarith : 0 ≤ axialCoord (θ x) q) hl]
  · obtain ⟨f1, f2, -⟩ := coord_ray (c := c) (θ y) l q
    rw [he, f1] at hA'
    rw [he, f2, abs_mul, abs_of_pos (zero_lt_one.trans hl1)] at hL'
    have hxy : θ x = θ y := hsep x y q hL.le hA.le
      ((le_mul_of_one_le_left (abs_nonneg _) hl).trans hL'.le) (by nlinarith)
    rw [← hxy, he] at hG'
    exact (pillowGauge_ray_lt hc.ne' hl1 (by linarith) hG hz).ne' hG'

/-- A ray from the centre meets the pillow once. -/
theorem IsOnPillow.eq_one_of_ray (hc : 0 < c) (hsep : AreSeparated c θ) {q u q' u' : Space}
    (h : IsOnPillow c θ q u) (h' : IsOnPillow c θ q' u') {l : ℝ} (hl : 0 < l)
    (he : q' - pillowCentre c = l • (q - pillowCentre c)) : l = 1 := by
  rcases le_or_gt 1 l with h1 | h1
  · exact eq_one_of_ray_aux hc hsep h h' h1 (by rw [← he]; abel)
  · refine inv_eq_one.1 (eq_one_of_ray_aux hc hsep h' h ((one_le_inv₀ hl).2 h1.le) ?_)
    rw [he, inv_smul_smul₀ hl.ne']
    abel

/-- The pillow does not pass through its centre. -/
theorem IsOnPillow.ne_centre (hc : 0 < c) {q u : Space} (h : IsOnPillow c θ q u) :
    q ≠ pillowCentre c := by
  rintro rfl
  rcases h with ⟨h, -⟩ | ⟨x, ⟨hA, -⟩, -⟩
  · simp [pillowCentre] at h
    nlinarith
  · simp [pillowCentre, axialCoord_apply] at hA
    linarith

/-- The arms have smooth gauges. -/
theorem differentiableAt_pillowGauge (c : ℝ) {α : ℝ} {q : Space} (hA : 0 < axialCoord α q) :
    DifferentiableAt ℝ (pillowGauge c α) q := by
  have hlev : ContDiff ℝ ∞ legLevel := by unfold legLevel; fun_prop
  have hspr : ContDiff ℝ ∞ legSpread := by unfold legSpread; fun_prop
  have hf : DifferentiableAt ℝ armFactor (axialCoord α q) :=
    ((hlev.differentiable (by simp)) _).div ((hspr.differentiable (by simp)) _)
      (legSpread_spec hA).1.1.ne'
  have hg : DifferentiableAt ℝ
      (fun q => armFactor (axialCoord α q) * lateralCoord α q / c) q :=
    by simpa [div_eq_mul_inv, Function.comp_def] using
      ((hf.comp q (axialCoord α).differentiableAt).mul (lateralCoord α).differentiableAt).mul_const
        c⁻¹
  refine DifferentiableAt.add ?_ (hg.pow 2)
  refine DifferentiableAt.pow ?_ 2
  simpa [div_eq_mul_inv] using
    ((((EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).differentiableAt (x := q)).sub_const
      (c / 2)).const_mul 2).mul_const c⁻¹

/-- The derivative of a gauge along a vector without depth. -/
theorem fderiv_pillowGauge_apply (c : ℝ) {α : ℝ} {q u : Space} (hA : 0 < axialCoord α q)
    (hu : axialCoord α u = 0) :
    fderiv ℝ (pillowGauge c α) q u = 2 * (4 * (q 2 - c / 2) * u 2 +
      armFactor (axialCoord α q) ^ 2 * (lateralCoord α q * lateralCoord α u)) / c ^ 2 := by
  refine ((differentiableAt_pillowGauge c hA).hasFDerivAt.hasLineDerivAt u).unique ?_
  have e : (fun t : ℝ => pillowGauge c α (q + t • u)) = fun t =>
      (2 * (q 2 + t * u 2 - c / 2) / c) ^ 2 +
        (armFactor (axialCoord α q) * (lateralCoord α q + t * lateralCoord α u) / c) ^ 2 :=
    funext fun t => by simp [pillowGauge, hu]
  rw [HasLineDerivAt, e]
  have h1 : HasDerivAt (fun t : ℝ => 2 * (q 2 + t * u 2 - c / 2) / c) (2 * u 2 / c) 0 := by
    simpa using (((((hasDerivAt_id (0 : ℝ)).mul_const (u 2)).const_add (q 2)).sub_const
      (c / 2)).const_mul 2).div_const c
  have h2 : HasDerivAt (fun t : ℝ => armFactor (axialCoord α q) *
      (lateralCoord α q + t * lateralCoord α u) / c)
      (armFactor (axialCoord α q) * lateralCoord α u / c) 0 := by
    simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const (lateralCoord α u)).const_add
      (lateralCoord α q)).const_mul (armFactor (axialCoord α q))).div_const c
  refine (((h1.pow 2).add (h2.pow 2))).congr_deriv ?_
  simp
  ring

/-- The gauge of an arm grows along the rays to first order. -/
theorem fderiv_pillowGauge_radial_pos (hc : c ≠ 0) {α : ℝ} {q : Space}
    (hA : 0 < axialCoord α q) (h : pillowGauge c α q = 1)
    (hz : q 2 ≠ c / 2 ∨ 3 / 4 < axialCoord α q) :
    0 < fderiv ℝ (pillowGauge c α) q (q - pillowCentre c) := by
  have hγ : HasDerivAt (fun l : ℝ => pillowCentre c + l • (q - pillowCentre c))
      (q - pillowCentre c) 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).smul_const (q - pillowCentre c)).const_add (pillowCentre c)
  have hd : HasDerivAt (fun l : ℝ => pillowGauge c α (pillowCentre c + l • (q - pillowCentre c)))
      (fderiv ℝ (pillowGauge c α) q (q - pillowCentre c)) 1 :=
    (differentiableAt_pillowGauge c hA).hasFDerivAt.comp_hasDerivAt_of_eq (1 : ℝ) hγ (by simp)
  -- the second term does not decrease and the first grows
  set z := q 2 - c / 2 with hz_def
  set d := fderiv ℝ (pillowGauge c α) q (q - pillowCentre c)
  have h2 : HasDerivAt (fun l : ℝ => (2 * (l * z) / c) ^ 2) (2 * (2 * z / c) ^ 2) 1 := by
    refine ((((hasDerivAt_id (1 : ℝ)).mul_const z).const_mul 2).div_const c |>.pow 2).congr_deriv ?_
    simp
    ring
  have hsecond : 0 ≤ d - 2 * (2 * z / c) ^ 2 ∧
      (3 / 4 < axialCoord α q → d - 2 * (2 * z / c) ^ 2 =
        2 * (lateralCoord α q / c) ^ 2) := by
    have h1 : HasDerivAt (fun l : ℝ => (armFactor (l * axialCoord α q) *
        (l * lateralCoord α q) / c) ^ 2) (d - 2 * (2 * z / c) ^ 2) 1 := by
      refine (hd.sub h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun l => ?_)
      obtain ⟨e1, e2, e3⟩ := coord_ray (c := c) α l q
      simp only [Pi.sub_apply, pillowGauge, e1, e2, e3, hz_def]
      ring
    refine ⟨?_, fun hA' => ?_⟩
    · have hmono : MonotoneOn (fun l : ℝ => (armFactor (l * axialCoord α q) *
          (l * lateralCoord α q) / c) ^ 2) (Ioi 0) := fun x hx y hy hxy => by
        have hm := armFactor_mul_mono (mul_pos hx hA) (mul_le_mul_of_nonneg_right hxy hA.le)
        have hf := (armFactor_spec (mul_pos hx hA)).1
        have hle : x * armFactor (x * axialCoord α q) ≤ y * armFactor (y * axialCoord α q) :=
          le_of_mul_le_mul_left (by linarith) hA
        simp only
        rw [show ∀ t : ℝ, armFactor (t * axialCoord α q) * (t * lateralCoord α q) / c =
          t * armFactor (t * axialCoord α q) * (lateralCoord α q / c) from fun t => by ring,
          show ∀ t : ℝ, armFactor (t * axialCoord α q) * (t * lateralCoord α q) / c =
          t * armFactor (t * axialCoord α q) * (lateralCoord α q / c) from fun t => by ring,
          mul_pow _ (lateralCoord α q / c), mul_pow _ (lateralCoord α q / c)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (mem_Ioi.1 hx).le hf) hle 2)
          (sq_nonneg _)
      rw [← h1.deriv, ← derivWithin_of_isOpen isOpen_Ioi (show (1 : ℝ) ∈ Ioi 0 by norm_num)]
      exact hmono.derivWithin_nonneg
    · refine h1.unique ?_
      have he : (fun l : ℝ => (armFactor (l * axialCoord α q) *
          (l * lateralCoord α q) / c) ^ 2) =ᶠ[𝓝 1] fun l => (l * lateralCoord α q / c) ^ 2 := by
        filter_upwards [(continuous_id.mul continuous_const).continuousAt.eventually_const_lt
          (show 3 / 4 < id (1 : ℝ) * axialCoord α q by simpa using hA')] with l hl
        rw [(armFactor_spec (by simp at hl; linarith : 0 < l * axialCoord α q)).2.2
          (by simpa using hl.le), one_mul]
      refine HasDerivAt.congr_of_eventuallyEq ?_ he
      refine (((hasDerivAt_id (1 : ℝ)).mul_const (lateralCoord α q)).div_const c |>.pow
        2).congr_deriv ?_
      simp
      ring
  obtain ⟨hnn, hfar⟩ := hsecond
  rcases eq_or_ne z 0 with hz0 | hz0
  · have hA' : 3 / 4 < axialCoord α q := hz.resolve_left fun hh => hh (by linarith)
    have he := hfar hA'
    rw [pillowGauge, ← hz_def, (armFactor_spec hA).2.2 hA'.le, hz0] at h
    simp [div_pow] at h
    rw [hz0] at he
    simp [div_pow] at he
    rw [h] at he
    linarith
  · have : 0 < 2 * (2 * z / c) ^ 2 := by positivity
    linarith

/-- A curve on the pillow is independent of the blends of an outward vector with the radial one. -/
theorem linearIndependent_of_isOnPillow (hc : 0 < c) (hsep : AreSeparated c θ) {p : ℝ → Space}
    {t : ℝ} {u : Space} (hp : DifferentiableAt ℝ p t) (hd : deriv p t ≠ 0)
    (hon : ∀ s, ∃ w, IsOnPillow c θ (p s) w) (h : IsOnPillow c θ (p t) u) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![deriv p t, (1 - s) • u + s • (p t - pillowCentre c)] := by
  obtain ⟨ℓ, hker, hu, hr⟩ : ∃ ℓ : Space →L[ℝ] ℝ, ℓ (deriv p t) = 0 ∧ 0 < ℓ u ∧
      0 < ℓ (p t - pillowCentre c) := by
    have hcont : ContinuousAt p t := hp.continuousAt
    rcases h with ⟨hz, hr, hu⟩ | ⟨x, ⟨hA, hL⟩, hG, hu0, hz, hu⟩
    · refine ⟨(p t 2 - c / 2) • EuclideanSpace.proj 2, ?_, by simpa using hu, ?_⟩
      · have hev : (fun s => (p s 2 - c / 2) ^ 2) =ᶠ[𝓝 t] fun _ => (c / 2) ^ 2 := by
          have hc' : ContinuousAt (fun s => p s 0 ^ 2 + p s 1 ^ 2) t := by fun_prop
          filter_upwards [hc'.eventually_lt_const hr] with s hs
          obtain ⟨w, ⟨hw, -⟩ | ⟨y, ⟨hy, -⟩, hy', -⟩⟩ := hon s
          · exact hw
          · have h1 := sq_axialCoord_le (θ y) (p s)
            exact (sq_height_of_gauge hc.ne' (by linarith) (by nlinarith)).1 hy'
        have h2 : HasDerivAt (fun s => p s 2) (deriv p t 2) t :=
          (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
            hp.hasDerivAt
        have := ((h2.sub_const (c / 2)).pow 2).unique
          ((hasDerivAt_const t ((c / 2) ^ 2)).congr_of_eventuallyEq hev)
        simp at this
        simpa using this
      · simp [pillowCentre, ← sq]
        rw [hz]
        positivity
    · refine ⟨fderiv ℝ (pillowGauge c (θ x)) (p t), ?_,
        by rw [fderiv_pillowGauge_apply c (by linarith) hu0]; positivity,
        fderiv_pillowGauge_radial_pos hc.ne' (by linarith) hG hz⟩
      have hev : (fun s => pillowGauge c (θ x) (p s)) =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards
          [((axialCoord (θ x)).continuous.continuousAt.comp hcont).eventually_const_lt hA,
          ((lateralCoord (θ x)).continuous.abs.continuousAt.comp hcont).eventually_lt_const hL]
          with s hs1 hs2
        obtain ⟨w, ⟨hw, hw', -⟩ | ⟨y, ⟨hy, hy1⟩, hy', -⟩⟩ := hon s
        · have h1 := sq_axialCoord_le (θ x) (p s)
          simp only [Function.comp_apply] at hs1
          exact (sq_height_of_gauge hc.ne' (by linarith) (by nlinarith)).2 hw
        · rw [hsep x y (p s) hs2.le hs1.le hy1.le (by linarith)]
          exact hy'
      have := ((differentiableAt_pillowGauge c
        (by linarith : 0 < axialCoord (θ x) (p t))).hasFDerivAt.comp_hasDerivAt t
        hp.hasDerivAt).unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev)
      simpa using this
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have hl := congrArg ℓ hab
  simp only [map_add, map_smul, hker, map_zero, smul_eq_mul] at hl
  have hpos : 0 < (1 - s) * ℓ u + s * ℓ (p t - pillowCentre c) := by
    rcases hs.1.eq_or_lt with rfl | hs'
    · simpa using hu
    · have := mul_nonneg (sub_nonneg.2 hs.2) hu.le
      positivity
  obtain rfl : b = 0 := (mul_eq_zero.1 (by simpa only [mul_zero, zero_add] using hl)).resolve_right
    (by simpa only [map_sub] using hpos.ne')
  simp only [zero_smul, add_zero] at hab
  exact ⟨(smul_eq_zero.1 hab).resolve_right hd, rfl⟩

end Canon.Skein
