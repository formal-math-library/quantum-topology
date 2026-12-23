import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.RadialCoupon
import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.Picture
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.BallCylinder

/-!
# The coupon with straight strands to the boundary of the ball

In the closed ball the image of the radial coupon, with the strands of its upper places running
straight to the boundary, is a ribbon graph. Its framing is that of the legs carried by the chart
of space, which near the boundary is tangent to the concentric spheres. In the chart it is the
coupon with its legs; a point off the graph is not on a ray of a place.

## Main definitions

* `Canon.CouponBall.legUnit`, `Canon.CouponBall.graph`.

## Main results

* `Canon.CouponBall.mem_image_graph_of_direction`
* `Canon.CouponBall.restrict_graph`: the picture in the chart.
-/

noncomputable section

open Set Function Metric Module Canon.Manifold
open scoped Manifold ContDiff InnerProductSpace

namespace Canon.CouponBall

open Skein (radialCoupon legDirection radialPlace leftSign legBend couponLegFraming couponPicture
  RibbonPicture RibbonPoint radialCoupon_eq radialCoupon_eq_smul)
open RadialCollar (direction coe_direction)
open Real (exp log)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {t : List (TangleEnd κ)}

/-! ### The rays of the places -/

/-- The direction of the ray of an upper place. -/
abbrev legRay (n : ℕ) (j : Fin n) : EuclideanSpace ℝ (Fin 3) := !₂[radialPlace n j, 1, 0]

/-- The unit vector of the ray of an upper place. -/
def legUnit (n : ℕ) (j : Fin n) : EuclideanSpace ℝ (Fin 3) := ‖legRay n j‖⁻¹ • legRay n j

lemma legDirection_portPoint (g : Coupon [] t) (j : Fin t.length) :
    legDirection (CouponLabel.portPoint (⟨[], t, g⟩ : CouponLabel κ Coupon) (.inr j)) =
      legRay t.length j := by
  simp [legDirection, CouponLabel.portPoint, radialPlace]
  norm_num

section Rays

variable {n : ℕ} (j : Fin n)

lemma one_le_norm_legRay : 1 ≤ ‖legRay n j‖ := by
  have := PiLp.norm_apply_le (p := 2) (legRay n j) 1
  simpa using this

lemma norm_legRay_pos : 0 < ‖legRay n j‖ := one_pos.trans_le (one_le_norm_legRay j)

lemma norm_legUnit : ‖legUnit n j‖ = 1 := by
  rw [legUnit, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_legRay_pos j).ne']

lemma legUnit_injective : Injective (legUnit n) := fun i k h => by
  have h0 := congrArg (fun v : E3 => v 0) h
  have h1 := congrArg (fun v : E3 => v 1) h
  simp [legUnit] at h0 h1
  rw [h1] at h0
  exact (Skein.strictMono_radialPlace n).injective
    (mul_left_cancel₀ (inv_ne_zero (norm_legRay_pos k).ne') h0)

lemma smul_legRay (s : ℝ) : s • legRay n j = (s * ‖legRay n j‖) • legUnit n j := by
  rw [legUnit, smul_smul, mul_assoc, mul_inv_cancel₀ (norm_legRay_pos j).ne', mul_one]

/-- A point of the ray beyond the square is far out enough. -/
lemma half_lt_sq_norm {s : ℝ} (hs : 22 / 25 ≤ s) : 1 / 2 < ‖s • legRay n j‖ ^ 2 := by
  have h : 22 / 25 ≤ ‖s • legRay n j‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    nlinarith [one_le_norm_legRay j]
  nlinarith

/-- The distance from the centre at which the ray leaves the square in the ball. -/
def portRadius (n : ℕ) (j : Fin n) : ℝ := exp (-1 / (‖(22 / 25 : ℝ) • legRay n j‖ ^ 2 + 4))

lemma portRadius_pos : 0 < portRadius n j := Real.exp_pos _

lemma portRadius_lt_one : portRadius n j < 1 :=
  Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (by norm_num) (by positivity))

/-- Beyond the square the chart carries the ray onto the radius of its unit vector. -/
lemma ballPoint_smul_legRay {s : ℝ} (hs : 22 / 25 ≤ s) :
    ballPoint (s • legRay n j) = exp (-1 / (‖s • legRay n j‖ ^ 2 + 4)) • legUnit n j := by
  have hn := norm_ballPoint_eq (half_lt_sq_norm j hs).le
  have hpos : 0 < s * ‖legRay n j‖ := mul_pos (by linarith) (norm_legRay_pos j)
  have hsn : ‖s • legRay n j‖ = s * ‖legRay n j‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
  rw [norm_ballPoint, hsn] at hn
  rw [ballPoint, hsn, ← hn, smul_legRay, smul_smul]

lemma ballPoint_port : ballPoint ((22 / 25 : ℝ) • legRay n j) = portRadius n j • legUnit n j :=
  ballPoint_smul_legRay j le_rfl

lemma portRadius_le_exp {s : ℝ} (hs : 22 / 25 ≤ s) :
    portRadius n j ≤ exp (-1 / (‖s • legRay n j‖ ^ 2 + 4)) ∧
      exp (-1 / (‖s • legRay n j‖ ^ 2 + 4)) < 1 := by
  refine ⟨Real.exp_le_exp.2 ?_, Real.exp_lt_one_iff.2
    (div_neg_of_neg_of_pos (by norm_num) (by positivity))⟩
  rw [neg_div, neg_div, neg_le_neg_iff]
  refine one_div_le_one_div_of_le (by positivity) ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 22 / 25),
    Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ s)]
  gcongr

/-- From the square on, every radius short of one is reached. -/
lemma exists_smul_legRay {ρ : ℝ} (hρ : ρ ∈ Ico (portRadius n j) 1) :
    ∃ s : ℝ, 22 / 25 ≤ s ∧ exp (-1 / (‖s • legRay n j‖ ^ 2 + 4)) = ρ := by
  have h0 := (portRadius_pos j).trans_le hρ.1
  have hL := Real.log_neg h0 hρ.2
  set a := ‖(22 / 25 : ℝ) • legRay n j‖ with ha
  have hle : -1 / (a ^ 2 + 4) ≤ log ρ := by
    rw [← Real.log_exp (-1 / (a ^ 2 + 4))]
    exact Real.log_le_log (Real.exp_pos _) hρ.1
  have hu : a ^ 2 ≤ -1 / log ρ - 4 := by
    rw [le_sub_iff_add_le, le_div_iff_of_neg hL]
    rw [div_le_iff₀ (by positivity)] at hle
    linarith
  have hpos := norm_legRay_pos j
  refine ⟨√(-1 / log ρ - 4) / ‖legRay n j‖, ?_, ?_⟩
  · rw [le_div_iff₀ hpos]
    refine le_trans ?_ (Real.sqrt_le_sqrt hu)
    rw [Real.sqrt_sq (norm_nonneg _), norm_smul, Real.norm_of_nonneg (by norm_num)]
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hpos.ne',
      Real.sq_sqrt ((sq_nonneg a).trans hu), sub_add_cancel,
      show -1 / (-1 / log ρ) = log ρ by field_simp, Real.exp_log h0]

lemma smul_legUnit_mem {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    ρ • legUnit n j ∈ unitBallDomain.carrier :=
  mem_closedBall_zero_iff.2 (by rwa [norm_smul, norm_legUnit, mul_one, Real.norm_of_nonneg h0])

end Rays

/-- Inside the square's distance the ray lies in the image of the square. -/
lemma exists_radialCoupon (g : Coupon [] t) {j : Fin t.length} {ρ : ℝ}
    (hρ : ρ ∈ Icc 0 (portRadius t.length j)) :
    ∃ q ∈ Icc (0 : ℝ × ℝ) 1, ballPoint (radialCoupon q) = ρ • legUnit t.length j := by
  set f := fun s : ℝ => ‖ballPoint (s • legRay t.length j)‖
  have hf : ContinuousOn f (Icc 0 (22 / 25)) :=
    ((contDiff_ballPoint.continuous.comp (continuous_id.smul continuous_const)).norm).continuousOn
  have h0 : f 0 = 0 := by simp [f, ballPoint]
  have h1 : f (22 / 25) = portRadius t.length j := by
    show ‖ballPoint _‖ = _
    rw [ballPoint_port, norm_smul, norm_legUnit, mul_one,
      Real.norm_of_nonneg (portRadius_pos j).le]
  obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc (by norm_num) hf
    (by rwa [h0, h1] : ρ ∈ Icc (f 0) (f (22 / 25)))
  set p := CouponLabel.portPoint (⟨[], t, g⟩ : CouponLabel κ Coupon) (.inr j) with hp
  obtain ⟨q, hq, hqs⟩ := Skein.smul_radialCoupon (p := p)
    (CouponLabel.portPoint_mem _ _) (s := s * (25 / 22))
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨q, hq, ?_⟩
  have he : radialCoupon q = s • legRay t.length j := by
    rw [hqs, hp, radialCoupon_eq_smul (Skein.portPoint_snd_eq _ _), legDirection_portPoint,
      smul_smul]
    congr 1
    ring
  have hs0 : 0 ≤ ballFactor (‖s • legRay t.length j‖ ^ 2) := (ballFactor_pos (sq_nonneg _)).le
  have hc : ρ = ballFactor (‖s • legRay t.length j‖ ^ 2) * (s * ‖legRay t.length j‖) := by
    rw [← hs']
    show ‖ballPoint _‖ = _
    rw [norm_ballPoint, norm_smul, Real.norm_of_nonneg hs.1]
  rw [he, hc, ballPoint, smul_legRay, smul_smul]

/-! ### The framing -/

/-- The framing on the ray of a place at the distance `ρ` from the centre. -/
def bandField (up : Bool) {n : ℕ} (j : Fin n) (ρ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (leftSign up * ρ * ((1 + ‖legRay n j‖) / ‖legRay n j‖ ^ 2)) •
    ((1 + legBend (1 + 4 * log ρ) * (‖legRay n j‖ ^ 2 - 1)) •
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) - legUnit n j 0 • legUnit n j) -
      ((1 - legBend (1 + 4 * log ρ)) * legUnit n j 0 * (2 * log ρ * (1 + 4 * log ρ))) •
        legUnit n j)

/-- From the height one fifth on the framing is tangent to the sphere through its point. -/
lemma bandField_eq_of_le (up : Bool) {n : ℕ} (j : Fin n) {ρ : ℝ}
    (hρ : 1 / 5 ≤ 1 + 4 * log ρ) :
    bandField up j ρ = (leftSign up * ρ * (1 + ‖legRay n j‖)) •
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) - legUnit n j 0 • legUnit n j) := by
  rw [bandField, Skein.legBend_eq_one hρ, sub_self, zero_mul, zero_mul, zero_smul, sub_zero,
    smul_smul]
  congr 1
  have := norm_legRay_pos j
  field_simp
  ring

private lemma deriv_ballFactor {u : ℝ} (hu : 1 / 2 < u) :
    deriv ballFactor u = ballFactor u * (1 / (u + 4) ^ 2 - 1 / (2 * u)) := by
  have he : ballFactor =ᶠ[nhds u] fun u => exp (-1 / (u + 4)) / √u :=
    Filter.eventually_of_mem (Ioi_mem_nhds hu) fun x hx => ballFactor_eq (le_of_lt hx)
  have hd : HasDerivAt (fun u => exp (-1 / (u + 4)) / √u) _ u :=
    ((((hasDerivAt_const u (-1 : ℝ)).fun_div ((hasDerivAt_id' u).add_const 4)
      (by linarith)).exp).div ((hasDerivAt_id' u).sqrt (by linarith))
        (Real.sqrt_pos.2 (by linarith)).ne')
  rw [he.deriv_eq, hd.deriv, ballFactor_eq hu.le]
  have hs : √u ^ 2 = u := Real.sq_sqrt (by linarith)
  have hs0 : 0 < √u := Real.sqrt_pos.2 (by linarith)
  field_simp
  rw [hs]
  ring

/-- The chart carries a radial vector to a positive multiple of it. -/
lemma fderiv_ballPoint_self {v : EuclideanSpace ℝ (Fin 3)} (hv : 1 / 2 < ‖v‖ ^ 2) :
    fderiv ℝ ballPoint v v =
      (ballFactor (‖v‖ ^ 2) * (2 * ‖v‖ ^ 2 / (‖v‖ ^ 2 + 4) ^ 2)) • v := by
  have h0 : ‖v‖ ≠ 0 := fun h => by rw [h] at hv; norm_num at hv
  rw [fderiv_ballPoint, real_inner_self_eq_norm_sq, deriv_ballFactor hv, ← add_smul]
  congr 1
  field_simp
  ring

/-- The factor by which the chart stretches a ray at the parameter `s`. -/
def legStretch (n : ℕ) (j : Fin n) (s : ℝ) : ℝ :=
  ballFactor (‖s • legRay n j‖ ^ 2) *
    (2 * ‖s • legRay n j‖ ^ 2 / (‖s • legRay n j‖ ^ 2 + 4) ^ 2)

lemma legStretch_pos {n : ℕ} (j : Fin n) {s : ℝ} (hs : 22 / 25 ≤ s) : 0 < legStretch n j s :=
  mul_pos (ballFactor_pos (sq_nonneg _))
    (div_pos (by linarith [half_lt_sq_norm j hs]) (by positivity))

lemma fderiv_ballPoint_legRay {n : ℕ} (j : Fin n) {s : ℝ} (hs : 22 / 25 ≤ s) :
    fderiv ℝ ballPoint (s • legRay n j) (legRay n j) = legStretch n j s • legRay n j := by
  have h := fderiv_ballPoint_self (half_lt_sq_norm j hs)
  rw [map_smul, smul_comm] at h
  exact smul_right_injective _ (by linarith : s ≠ 0) h

/-- The chart carries the framing of a leg to that of its ray. -/
lemma fderiv_ballPoint_couponLegFraming (up : Bool) {n : ℕ} (j : Fin n) {t : ℝ} (ht : 22 / 25 ≤ t) :
    fderiv ℝ ballPoint (t • legRay n j) (couponLegFraming up (legRay n j) t) =
      bandField up j (exp (-1 / (‖t • legRay n j‖ ^ 2 + 4))) := by
  set x := radialPlace n j with hx
  set s := ‖legRay n j‖ with hs
  have hs0 : 0 < s := norm_legRay_pos j
  have hs2 : s ^ 2 = x ^ 2 + 1 := by
    simp [hs, hx, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hq : ‖t • legRay n j‖ = t * s := by rw [norm_smul, Real.norm_of_nonneg (by linarith)]
  have hv := half_lt_sq_norm j ht
  rw [fderiv_ballPoint, deriv_ballFactor hv, ballFactor_eq hv.le, couponLegFraming, bandField,
    Real.log_exp, ← hs, hq,
    show 1 + 4 * (-1 / ((t * s) ^ 2 + 4)) = (t * s) ^ 2 / ((t * s) ^ 2 + 4) by field_simp; ring,
    Real.sqrt_sq (by positivity)]
  set θ := legBend ((t * s) ^ 2 / ((t * s) ^ 2 + 4))
  have ht0 : t ≠ 0 := by linarith
  ext i
  fin_cases i <;>
    simp [legUnit, PiLp.inner_apply, Fin.sum_univ_three, ← hx, ← hs] <;> field_simp
  · rw [show x ^ 2 = s ^ 2 - 1 by linarith]
    ring
  · ring

/-! ### The graph -/

variable (g : Coupon [] t)

/-- The distance from the centre along a strand, directed as its end. -/
def edgeRadius (t : List (TangleEnd κ)) (i : Fin t.length) (s : ℝ) : ℝ :=
  portRadius t.length i + (1 - portRadius t.length i) * if (t.get i).2 then s else 1 - s

lemma edgeRadius_mem (i : Fin t.length) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    edgeRadius t i s ∈ Icc (portRadius t.length i) 1 := by
  have := portRadius_lt_one i
  unfold edgeRadius
  split <;> constructor <;> nlinarith [hs.1, hs.2]

lemma exists_edgeRadius_eq (i : Fin t.length) {ρ : ℝ} (hρ : ρ ∈ Icc (portRadius t.length i) 1) :
    ∃ s ∈ Icc (0 : ℝ) 1, edgeRadius t i s = ρ := by
  set τ := (ρ - portRadius t.length i) / (1 - portRadius t.length i) with hτdef
  have hp := sub_pos.2 (portRadius_lt_one i)
  have hτ : τ ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.2 hρ.1) hp.le, (div_le_one hp).2 (by linarith [hρ.2])⟩
  have hc : (1 - portRadius t.length i) * τ = ρ - portRadius t.length i :=
    mul_div_cancel₀ _ hp.ne'
  refine ⟨if (t.get i).2 then τ else 1 - τ, ?_, ?_⟩
  · cases (t.get i).2 <;> simp <;> constructor <;> linarith [hτ.1, hτ.2]
  · unfold edgeRadius
    cases (t.get i).2 <;> simp <;> linarith

lemma contDiff_edgeRadius (i : Fin t.length) : ContDiff ℝ ∞ (edgeRadius t i) := by
  unfold edgeRadius
  cases (t.get i).2 <;> simp <;> fun_prop

/-- A strand: the radius of a place from the square to the boundary with its framing. -/
def legBand (t : List (TangleEnd κ)) (i : Fin t.length) (s : ℝ) :
    TangentBundle (collarModel 2) unitBallDomain.Space :=
  unitBallDomain.lift (edgeRadius t i s • legUnit t.length i)
    (bandField (t.get i).2 i (edgeRadius t i s))

lemma val_legBand (i : Fin t.length) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    unitBallDomain.val (legBand t i s).proj = edgeRadius t i s • legUnit t.length i :=
  unitBallDomain.val_lift_proj (smul_legUnit_mem _
    ((portRadius_pos i).le.trans (edgeRadius_mem i hs).1) (edgeRadius_mem i hs).2) _

lemma differential_val_legBand (i : Fin t.length) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    differential (collarModel 2) (𝓡 3) unitBallDomain.val (legBand t i s).proj (legBand t i s).2 =
      bandField (t.get i).2 i (edgeRadius t i s) :=
  unitBallDomain.differential_val_lift (smul_legUnit_mem _
    ((portRadius_pos i).le.trans (edgeRadius_mem i hs).1) (edgeRadius_mem i hs).2) _

lemma contMDiffOn_legBand (i : Fin t.length) :
    ContMDiffOn 𝓘(ℝ) (collarModel 2).tangent ∞ (legBand t i) (Icc 0 1) := by
  have hr := contDiff_edgeRadius i
  refine unitBallDomain.contMDiffOn_lift (hr.smul contDiff_const).contDiffOn ?_ fun s hs =>
    smul_legUnit_mem _ ((portRadius_pos i).le.trans (edgeRadius_mem i hs).1)
      (edgeRadius_mem i hs).2
  intro s hs
  have hm := (edgeRadius_mem i hs).1
  have hl : ContDiffAt ℝ ∞ (fun s => log (edgeRadius t i s)) s :=
    hr.contDiffAt.log ((portRadius_pos i).trans_le hm).ne'
  have hh := (contDiffAt_const (c := (1 : ℝ))).add ((contDiffAt_const (c := (4 : ℝ))).mul hl)
  have hθ := Skein.contDiff_legBend.contDiffAt.comp s hh
  refine ContDiffAt.contDiffWithinAt ?_
  exact ((contDiffAt_const.mul hr.contDiffAt).mul contDiffAt_const).smul
    (((contDiffAt_const.add (hθ.mul contDiffAt_const)).smul contDiffAt_const).sub
      ((((contDiffAt_const.sub hθ).mul contDiffAt_const).mul
        ((contDiffAt_const.mul hl).mul hh)).smul contDiffAt_const))

/-- The velocity of a strand, read in space. -/
lemma differential_val_velocity (i : Fin t.length) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    differential (collarModel 2) (𝓡 3) unitBallDomain.val (legBand t i s).proj
        (mfderivWithin 𝓘(ℝ) (collarModel 2) (fun u => (legBand t i u).proj) (Icc 0 1) s (1 : ℝ)) =
      ((1 - portRadius t.length i) * if (t.get i).2 then 1 else -1) • legUnit t.length i := by
  have hd : HasDerivAt (edgeRadius t i)
      ((1 - portRadius t.length i) * if (t.get i).2 then 1 else -1) s := by
    unfold edgeRadius
    cases (t.get i).2
    · simpa using ((((hasDerivAt_id' s).const_sub 1).const_mul
        (1 - portRadius t.length i)).const_add (portRadius t.length i))
    · simpa using (((hasDerivAt_id' s).const_mul
        (1 - portRadius t.length i)).const_add (portRadius t.length i))
  refine (unitBallDomain.differential_val_mfderivWithin
    (c := fun u => edgeRadius t i u • legUnit t.length i) ?_ ?_
    (uniqueDiffOn_Icc one_pos) hs).trans
      ((hd.smul_const _).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc one_pos s hs))
  · exact ((contDiff_edgeRadius i).smul contDiff_const).contDiffOn
  · exact fun u hu => smul_legUnit_mem _ ((portRadius_pos i).le.trans (edgeRadius_mem i hu).1)
      (edgeRadius_mem i hu).2

lemma contDiff_radialCoupon : ContDiff ℝ ∞ radialCoupon := by
  obtain ⟨Φ, hΦ⟩ := exists_motion_ballBox
  rw [show radialCoupon = fun p : ℝ × ℝ => ballBox
    (!₂[1 / 10 * p.1 - 1 / 20, 4 / 5 * p.2 - 2 / 5, 0] : E3) from funext radialCoupon_eq, ← hΦ]
  exact (Φ.smooth_at 1).comp
    (show ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      (!₂[1 / 10 * p.1 - 1 / 20, 4 / 5 * p.2 - 2 / 5, 0] : E3) from
      contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop)

private lemma fderiv_radialCoupon (q w : ℝ × ℝ) : fderiv ℝ radialCoupon q w =
    fderiv ℝ ballBox !₂[1 / 10 * q.1 - 1 / 20, 4 / 5 * q.2 - 2 / 5, 0]
      !₂[1 / 10 * w.1, 4 / 5 * w.2, 0] := by
  have hb : Differentiable ℝ ballBox := by
    obtain ⟨Φ, hΦ⟩ := exists_motion_ballBox
    rw [← hΦ]
    exact (Φ.smooth_at 1).differentiable (by simp)
  have ha : HasFDerivAt (Skein.flatCoupon (!₂[-(1 / 20), -(2 / 5), 0] : E3) (1 / 10) (4 / 5))
      (((1 / 10 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
        ((4 / 5 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) q :=
    (((hasFDerivAt_fst.const_mul (1 / 10 : ℝ)).smul_const _).const_add _).add
      ((hasFDerivAt_snd.const_mul (4 / 5 : ℝ)).smul_const _)
  refine (DFunLike.congr_fun (((hb _).hasFDerivAt.comp q ha).fderiv) w).trans ?_
  rw [ContinuousLinearMap.comp_apply, Skein.flatCoupon_square]
  congr 1
  ext i
  fin_cases i <;> simp

private lemma injective_fderiv_radialCoupon (q : ℝ × ℝ) :
    Injective (fderiv ℝ radialCoupon q) := fun v w h => by
  obtain ⟨Φ, hΦ⟩ := exists_motion_ballBox
  have hinj : ∀ z, Injective (fderiv ℝ ballBox z) := fun z a b hab => by
    have hl : Φ.invFun 1 ∘ ballBox = id := funext fun x => hΦ ▸ Φ.left_inv 1 x
    have hd := fderiv_comp z
      (((Φ.smooth_inv_at 1).differentiable (by simp)) (ballBox z))
      (hΦ ▸ ((Φ.smooth_at 1).differentiable (by simp)) z)
    rw [hl, fderiv_id] at hd
    have ha := DFunLike.congr_fun hd a
    have hb := DFunLike.congr_fun hd b
    simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] at ha hb
    rw [ha, hb, hab]
  rw [fderiv_radialCoupon, fderiv_radialCoupon] at h
  have e := hinj _ h
  have e0 := congrArg (fun z : E3 => z 0) e
  have e1 := congrArg (fun z : E3 => z 1) e
  simp at e0 e1
  exact Prod.ext e0 e1

/-- The coupon of the ball. -/
def couponSquare (q : ℝ × ℝ) : unitBallDomain.Space := ballChart (radialCoupon q)

lemma val_couponSquare (q : ℝ × ℝ) :
    unitBallDomain.val (couponSquare q) = ballPoint (radialCoupon q) := val_ballChart _

lemma contMDiff_couponSquare : ContMDiff 𝓘(ℝ, ℝ × ℝ) (collarModel 2) ∞ couponSquare :=
  isPositiveEmbedding_ballChart.2.1.comp contDiff_radialCoupon.contMDiff

private lemma differential_val_couponSquare (q w : ℝ × ℝ) :
    differential (collarModel 2) (𝓡 3) unitBallDomain.val (couponSquare q)
        (differential 𝓘(ℝ, ℝ × ℝ) (collarModel 2) couponSquare q w) =
      fderiv ℝ ballPoint (radialCoupon q) (fderiv ℝ radialCoupon q w) := by
  have h := mfderiv_comp q
    ((unitBallDomain.contMDiff_val (couponSquare q)).mdifferentiableAt (by simp))
    (contMDiff_couponSquare.mdifferentiableAt (by simp))
  rw [show unitBallDomain.val ∘ couponSquare = ballPoint ∘ radialCoupon from
    funext val_couponSquare, mfderiv_eq_fderiv, fderiv_comp q
      (contDiff_ballPoint.differentiable (by simp) _)
      (contDiff_radialCoupon.differentiable (by simp) _)] at h
  exact (DFunLike.congr_fun h w).symm

/-- A strand beyond its first point is off the square. -/
lemma notMem_couponSquare (i : Fin t.length) {ρ : ℝ} (hρ : ρ ∈ Ioc (portRadius t.length i) 1)
    (q : ℝ × ℝ) (hq : q ∈ Icc (0 : ℝ × ℝ) 1) :
    ballPoint (radialCoupon q) ≠ ρ • legUnit t.length i := fun he => by
  rcases hρ.2.lt_or_eq with h1 | rfl
  · obtain ⟨s, hs, hsρ⟩ := exists_smul_legRay i ⟨hρ.1.le, h1⟩
    have hs' : 22 / 25 < s := by
      refine hs.lt_of_ne fun e => hρ.1.ne' ?_
      rw [← hsρ, ← e, portRadius]
    have hv : radialCoupon q = s • legRay t.length i := injective_ballPoint
      (he.trans (by rw [ballPoint_smul_legRay i hs, hsρ]))
    have e1 := congrArg (fun z : E3 => z 1) hv
    simp [radialCoupon_eq, ballBox] at e1
    linarith [hq.2.2, show q.2 ≤ 1 from hq.2.2]
  · have := congrArg norm he
    rw [one_smul, norm_legUnit] at this
    exact (norm_ballPoint_lt _).ne this

/-- The ribbon graph in the ball: the coupon, and from its upper places straight strands. -/
@[reducible]
def graph : EmbeddedRibbonGraph κ Coupon (collarModel 2) unitBallDomain.Space where
  numLoops := 0
  numEdges := t.length
  numCoupons := 1
  numEnds := t.length
  loop := Fin.elim0
  edge := legBand t
  coupon _ := couponSquare
  loopColour := Fin.elim0
  edgeColour i := (t.get i).1
  label _ := ⟨[], t, g⟩
  endpoint :=
    { toFun := fun p => if decide (p.2 = 0) = (t.get p.1).2 then .inl ⟨0, .inr p.1⟩ else .inr p.1
      invFun := Sum.elim (fun x => Sum.elim (fun j => j.elim0)
          (fun j => (j, if (t.get j).2 then 0 else 1)) x.2)
        fun j => (j, if (t.get j).2 then 1 else 0)
      left_inv := by
        rintro ⟨i, b⟩
        fin_cases b <;> cases h : (t.get i).2 <;> simp_all
      right_inv := by
        rintro (⟨c, j | j⟩ | j)
        · exact j.elim0
        · obtain rfl : c = 0 := Subsingleton.elim _ _
          cases h : (t.get j).2 <;> simp_all
        · cases h : (t.get j).2 <;> simp_all }
  isFramedLinkBand :=
    { smooth := Fin.rec0
      periodic := Fin.rec0
      independent := Fin.rec0
      injective := fun i => i.elim0 }
  smooth_edge := contMDiffOn_legBand
  independent_edge i s hs := by
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have h := congrArg (differential (collarModel 2) (𝓡 3) unitBallDomain.val
      (legBand t i s).proj) hab
    erw [map_add, map_smul, map_smul, differential_val_velocity i hs,
      differential_val_legBand i hs, map_zero] at h
    set c := (1 - portRadius t.length i) * if (t.get i).2 then (1 : ℝ) else -1
    have hc : c ≠ 0 := mul_ne_zero (sub_pos.2 (portRadius_lt_one i)).ne' (by split <;> norm_num)
    rw [bandField] at h
    set ρ := edgeRadius t i s
    set n := legUnit t.length i with hn
    set k := leftSign (t.get i).2 * ρ * ((1 + ‖legRay t.length i‖) / ‖legRay t.length i‖ ^ 2)
    set α := 1 + legBend (1 + 4 * log ρ) * (‖legRay t.length i‖ ^ 2 - 1)
    set m := (1 - legBend (1 + 4 * log ρ)) * n 0 * (2 * log ρ * (1 + 4 * log ρ))
    have hk : k ≠ 0 := mul_ne_zero (mul_ne_zero (Skein.leftSign_ne_zero _)
        ((portRadius_pos i).trans_le (edgeRadius_mem i hs).1).ne')
      (div_pos (by linarith [norm_legRay_pos i]) (pow_pos (norm_legRay_pos i) 2)).ne'
    have hα : α ≠ 0 := by
      have : 0 ≤ ‖legRay t.length i‖ ^ 2 - 1 := by nlinarith [one_le_norm_legRay i]
      have := mul_nonneg (Skein.legBend_nonneg (1 + 4 * log ρ)) this
      exact (show 0 < α by simp only [α]; linarith).ne'
    have h0 := congrArg (fun z : E3 => z 0) h
    have h1 := congrArg (fun z : E3 => z 1) h
    have hn1 : n 1 ≠ 0 := by simp [hn, legUnit, (norm_legRay_pos i).ne']
    simp at h0 h1
    have hA : a * c - b * k * (α * n 0 + m) = 0 :=
      (mul_eq_zero.1 (show (a * c - b * k * (α * n 0 + m)) * n 1 = 0 by
        linear_combination h1)).resolve_right hn1
    have hb : b = 0 :=
      (mul_eq_zero.1 (show b * (k * α) = 0 by linear_combination h0 - n 0 * hA)).resolve_right
        (mul_ne_zero hk hα)
    exact ⟨(mul_eq_zero.1 (show a * c = 0 by rw [hb] at hA; linarith)).resolve_right hc, hb⟩
  smooth_coupon _ := contMDiff_couponSquare
  immersed_coupon _ q _ v w h := by
    have e := congrArg (differential (collarModel 2) (𝓡 3) unitBallDomain.val (couponSquare q)) h
    rw [differential_val_couponSquare, differential_val_couponSquare] at e
    exact injective_fderiv_radialCoupon q (injective_fderiv_ballPoint _ e)
  injOn_edge := by
    rintro ⟨i, s⟩ hs ⟨j, s'⟩ hs' h
    have hv := congrArg unitBallDomain.val h
    simp only [val_legBand i hs, val_legBand j hs'] at hv
    have hn := congrArg norm hv
    have hi := (portRadius_pos i).trans_le (edgeRadius_mem i hs).1
    rw [norm_smul, norm_smul, norm_legUnit, norm_legUnit, Real.norm_of_nonneg hi.le,
      Real.norm_of_nonneg ((portRadius_pos j).trans_le (edgeRadius_mem j hs').1).le, mul_one,
      mul_one] at hn
    rw [← hn] at hv
    obtain rfl : i = j := legUnit_injective (smul_right_injective _ hi.ne' hv)
    have hp := sub_pos.2 (portRadius_lt_one i)
    refine Prod.ext rfl ?_
    show s = s'
    simp only [edgeRadius, add_right_inj, mul_eq_mul_left_iff, hp.ne', or_false] at hn
    cases hb : (t.get i).2 <;> simp_all
  injOn_coupon := by
    rintro ⟨a, p⟩ hp ⟨b, q⟩ hq h
    refine Prod.ext (Subsingleton.elim _ _) ?_
    have hv : radialCoupon p = radialCoupon q :=
      injective_ballPoint (by simpa [val_couponSquare] using congrArg unitBallDomain.val h)
    obtain ⟨Φ, hΦ⟩ := exists_motion_ballBox
    rw [radialCoupon_eq, radialCoupon_eq] at hv
    have := (hΦ ▸ Φ.injective_at 1 : Injective ballBox) hv
    have e0 := congrArg (fun z : E3 => z 0) this
    have e1 := congrArg (fun z : E3 => z 1) this
    simp at e0 e1
    exact Prod.ext e0 e1
  loop_ne_edge i := i.elim0
  loop_notMem_coupon i := i.elim0
  edge_notMem_coupon i s hs _ := by
    rintro ⟨q, hq, he⟩
    have hv := congrArg unitBallDomain.val he
    rw [val_couponSquare, val_legBand i (Ioo_subset_Icc_self hs)] at hv
    refine notMem_couponSquare i ⟨?_, (edgeRadius_mem i (Ioo_subset_Icc_self hs)).2⟩ q hq hv
    have := sub_pos.2 (portRadius_lt_one i)
    unfold edgeRadius
    split <;> nlinarith [hs.1, hs.2]
  end_notMem_coupon i b e hb _ := by
    rintro ⟨q, hq, he⟩
    have hbI : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ b.isLt⟩
    have hv := congrArg unitBallDomain.val he
    rw [val_couponSquare, val_legBand i hbI] at hv
    have h1 : edgeRadius t i ((b : ℕ) : ℝ) = 1 := by
      unfold edgeRadius
      fin_cases b <;> cases hu : (t.get i).2 <;> simp_all
    exact notMem_couponSquare i ⟨h1 ▸ portRadius_lt_one i, h1.le⟩ q hq hv
  attached i b c p hb := by
    obtain j | j := p
    · exact j.elim0
    obtain ⟨hup, hj⟩ : decide (b = 0) = (t.get i).2 ∧ i = j := by
      by_cases h : decide (b = 0) = (t.get i).2 <;> simp_all
    subst hj
    have hbI : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ b.isLt⟩
    have hr : edgeRadius t i ((b : ℕ) : ℝ) = portRadius t.length i := by
      unfold edgeRadius
      rw [← hup]
      fin_cases b <;> simp
    set v := (22 / 25 : ℝ) • legRay t.length i with hv
    have hport :
        radialCoupon (CouponLabel.portPoint (⟨[], t, g⟩ : CouponLabel κ Coupon) (.inr i)) = v := by
      rw [radialCoupon_eq_smul (Skein.portPoint_snd_eq _ _), legDirection_portPoint]
    have hproj : (legBand t i ((b : ℕ) : ℝ)).proj =
        couponSquare (CouponLabel.portPoint (⟨[], t, g⟩ : CouponLabel κ Coupon) (.inr i)) :=
      unitBallDomain.val_injective (by
        rw [val_legBand i hbI, hr, val_couponSquare, hport, hv, ballPoint_port])
    have hv2 := half_lt_sq_norm i (le_refl (22 / 25 : ℝ))
    rw [← hv] at hv2
    set u := ‖v‖ ^ 2 with hu
    set K := legStretch t.length i (22 / 25)
    have hK : 0 < K := legStretch_pos i le_rfl
    have hd : ∀ w : ℝ × ℝ, fderiv ℝ ballPoint v (fderiv ℝ radialCoupon
        (CouponLabel.portPoint (⟨[], t, g⟩ : CouponLabel κ Coupon) (.inr i)) w) =
        (44 / 25 * w.2) • fderiv ℝ ballPoint v (legRay t.length i) +
          (11 / 125 * w.1) • fderiv ℝ ballPoint v (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) :=
      fun w => by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      rw [fderiv_radialCoupon]
      simp only [CouponLabel.portPoint, Sum.elim_inr]
      rw [show (4 / 5 * (1 : ℝ) - 2 / 5) = 1 * (2 / 5) by norm_num,
        fderiv_ballBox_leg _ (Or.inl rfl) (by norm_num)]
      ext k
      fin_cases k <;> simp [radialPlace] <;> ring
    have hray : fderiv ℝ ballPoint v (legRay t.length i) = K • legRay t.length i :=
      fderiv_ballPoint_legRay i le_rfl
    have hpos := norm_legRay_pos i
    refine ⟨rfl, ?_, hproj, ((1 - portRadius t.length i) * if (t.get i).2 then 1 else -1) /
        (‖legRay t.length i‖ * (44 / 25 * K)),
      leftSign (t.get i).2 * (22 / 25) * ((1 + ‖legRay t.length i‖) / ‖legRay t.length i‖) /
        (11 / 125), ?_, ?_, ?_, ?_⟩
    · show decide (b = 1) = !(t.get i).2
      rw [← hup]
      fin_cases b <;> rfl
    · show 0 < if (t.get i).2 then _ else _
      have := sub_pos.2 (portRadius_lt_one i)
      cases (t.get i).2 <;> simp
      · exact div_neg_of_neg_of_pos (by linarith) (by positivity)
      · positivity
    · have := sub_pos.2 (portRadius_lt_one i)
      have hs : 0 < (1 + ‖legRay t.length i‖) / ‖legRay t.length i‖ := by positivity
      generalize (1 + ‖legRay t.length i‖) / ‖legRay t.length i‖ = κ' at hs ⊢
      have hden : 0 < ‖legRay t.length i‖ * (44 / 25 * K) := by positivity
      cases (t.get i).2 <;> simp [leftSign, div_mul_div_comm] <;>
        refine div_neg_of_neg_of_pos ?_ (by positivity) <;> nlinarith
    · refine (unitBallDomain.bijective_differential_val _).1
        ((differential_val_velocity i hbI).trans (Eq.symm ?_))
      rw [hproj]
      erw [map_smul, differential_val_couponSquare, hport, hd]
      simp only [mul_one, mul_zero, zero_smul, add_zero, hray, smul_smul, legUnit]
      congr 1
      field_simp
    · refine (unitBallDomain.bijective_differential_val _).1
        ((differential_val_legBand i hbI).trans (Eq.symm ?_))
      rw [hproj]
      erw [map_smul, differential_val_couponSquare, hport, hd]
      simp only [mul_one, mul_zero, zero_smul, zero_add, smul_smul]
      rw [div_mul_cancel₀ _ (by norm_num : (11 / 125 : ℝ) ≠ 0), ← map_smul, hr, hv,
        portRadius, ← fderiv_ballPoint_couponLegFraming _ i le_rfl]
      congr 1
      have hu' : ‖v‖ ^ 2 / (‖v‖ ^ 2 + 4) ≤ 9 / 49 := by
        have hx := abs_le.1 (Skein.abs_radialPlace_lt t.length i).le
        have hv' : ‖v‖ ^ 2 = (22 / 25) ^ 2 * (radialPlace t.length i ^ 2 + 1) := by
          simp [hv, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, mul_pow]
          ring
        rw [div_le_div_iff₀ (by positivity) (by norm_num), hv']
        nlinarith
      rw [couponLegFraming, ← hv, Skein.legBend_eq_zero hu']
      ext k
      fin_cases k <;> simp

/-- The points of the graph. -/
lemma mem_image_graph {z : unitBallDomain.Space} : z ∈ (graph g).image ↔
    (∃ q ∈ Icc (0 : ℝ × ℝ) 1, couponSquare q = z) ∨
      ∃ (i : Fin t.length) (ρ : ℝ), ρ ∈ Icc (portRadius t.length i) 1 ∧
        unitBallDomain.val z = ρ • legUnit t.length i := by
  constructor
  · rintro (h | h)
    · obtain ⟨e | i, s, hs, rfl⟩ := mem_iUnion.1 h
      · exact e.elim0
      · exact Or.inr ⟨i, _, edgeRadius_mem i hs, val_legBand i hs⟩
    · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 h
      exact Or.inl ⟨q, hq, rfl⟩
  · rintro (⟨q, hq, rfl⟩ | ⟨i, ρ, hρ, hz⟩)
    · exact Or.inr (mem_iUnion.2 ⟨(0 : Fin 1), q, hq, rfl⟩)
    · obtain ⟨s, hs, rfl⟩ := exists_edgeRadius_eq i hρ
      exact Or.inl (mem_iUnion.2 ⟨Sum.inr i, s, hs,
        unitBallDomain.val_injective ((val_legBand i hs).trans hz.symm)⟩)

lemma center_mem_image {z : unitBallDomain.Space} (hz : unitBallDomain.val z = 0) :
    z ∈ (graph g).image :=
  (mem_image_graph g).2 (Or.inl ⟨(1 / 2, 1 / 2), by constructor <;> constructor <;> norm_num,
    unitBallDomain.val_injective (by
      rw [val_couponSquare, Skein.radialCoupon_half, hz, ballPoint, smul_zero])⟩)

/-- A point in the direction of a place is on the graph. -/
theorem mem_image_graph_of_direction {z : unitBallDomain.Space} (i : Fin t.length)
    (h : unitBallDomain.val z = ‖unitBallDomain.val z‖ • legUnit t.length i) :
    z ∈ (graph g).image := by
  rw [mem_image_graph]
  set ρ := ‖unitBallDomain.val z‖
  rcases le_or_gt (portRadius t.length i) ρ with hρ | hρ
  · exact Or.inr ⟨i, ρ, ⟨hρ, norm_val_le z⟩, h⟩
  · obtain ⟨q, hq, he⟩ := exists_radialCoupon g (j := i) ⟨norm_nonneg _, hρ.le⟩
    exact Or.inl ⟨q, hq, unitBallDomain.val_injective
      ((val_couponSquare q).trans (he.trans h.symm))⟩

/-- Points of the tangent bundle of the ball agree when they do in space. -/
lemma tangent_ext {p q : TangentBundle (collarModel 2) unitBallDomain.Space}
    (h : p.proj = q.proj)
    (h' : differential (collarModel 2) (𝓡 3) unitBallDomain.val p.proj p.2 =
      differential (collarModel 2) (𝓡 3) unitBallDomain.val q.proj q.2) : p = q := by
  obtain ⟨z, v⟩ := p
  obtain ⟨z', w⟩ := q
  obtain rfl : z = z' := h
  change differential (collarModel 2) (𝓡 3) unitBallDomain.val z v =
    differential (collarModel 2) (𝓡 3) unitBallDomain.val z w at h'
  rw [(unitBallDomain.bijective_differential_val z).1 h']

lemma differential_val_tangentMap_ballChart (v : EuclideanSpace ℝ (Fin 3))
    (w : EuclideanSpace ℝ (Fin 3)) :
    differential (collarModel 2) (𝓡 3) unitBallDomain.val
        (tangentMap (𝓡 3) (collarModel 2) ballChart ⟨v, w⟩).proj
        (tangentMap (𝓡 3) (collarModel 2) ballChart ⟨v, w⟩).2 =
      fderiv ℝ ballPoint v w := by
  have h := mfderiv_comp v ((unitBallDomain.contMDiff_val _).mdifferentiableAt (by simp))
    (isPositiveEmbedding_ballChart.2.1.mdifferentiableAt (x := v) (by simp))
  rw [show unitBallDomain.val ∘ ballChart = ballPoint from funext val_ballChart,
    mfderiv_eq_fderiv] at h
  exact (DFunLike.congr_fun h w).symm

lemma tangentMap_ballChart_eq {v w : EuclideanSpace ℝ (Fin 3)}
    {p : TangentBundle (collarModel 2) unitBallDomain.Space} (h : ballChart v = p.proj)
    (h' : fderiv ℝ ballPoint v w =
      differential (collarModel 2) (𝓡 3) unitBallDomain.val p.proj p.2) :
    tangentMap (𝓡 3) (collarModel 2) ballChart ⟨v, w⟩ = p :=
  tangent_ext h ((differential_val_tangentMap_ballChart v w).trans h')

/-- In the chart of space the graph is the coupon with its legs. -/
theorem restrict_graph : (RibbonPicture.ofGraph (graph g)).restrict (ballChart '' closedBall 0 4) =
    ((couponPicture ⟨[], t, g⟩).map ballChart :
      RibbonPicture κ Coupon (collarModel 2) unitBallDomain.Space) := by
  refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) ?_
  · rintro ⟨⟨e | i, τ, hτ, a, ha, rfl⟩, v, hv, hvτ⟩
    · exact e.elim0
    change Fin t.length at i
    have hval := congrArg unitBallDomain.val hvτ
    change unitBallDomain.val (ballChart v) = unitBallDomain.val (legBand t i τ).proj at hval
    rw [val_ballChart, val_legBand i hτ] at hval
    have hlt : edgeRadius t i τ < 1 := by
      have := norm_ballPoint_lt v
      rwa [hval, norm_smul, norm_legUnit, mul_one, Real.norm_of_nonneg
        ((portRadius_pos i).le.trans (edgeRadius_mem i hτ).1)] at this
    obtain ⟨s, hs, hsρ⟩ := exists_smul_legRay i ⟨(edgeRadius_mem i hτ).1, hlt⟩
    obtain rfl : v = s • legRay t.length i :=
      injective_ballPoint (hval.trans (by rw [ballPoint_smul_legRay i hs, hsρ]))
    have hu := half_lt_sq_norm i hs
    set D := legStretch t.length i s
    have hDp : 0 < D := legStretch_pos i hs
    have hdir : fderiv ℝ ballPoint (s • legRay t.length i) (legRay t.length i) =
        D • legRay t.length i := fderiv_ballPoint_legRay i hs
    set c := a * ((1 - portRadius t.length i) * if (t.get i).2 then 1 else -1) /
      (‖legRay t.length i‖ * D) with hc
    refine ⟨_, ⟨.inr i, s, c, hs, ?_, ?_, rfl⟩, Prod.ext ?_ (Prod.ext ?_ rfl)⟩
    · rw [legDirection_portPoint]
      exact mem_closedBall_zero_iff.1 hv
    · have := sub_pos.2 (portRadius_lt_one i)
      have := norm_legRay_pos i
      simp only [CouponLabel.portPoint, CouponLabel.portEnd, Sum.elim_inr, hc]
      cases (t.get i).2 <;> simp [leftSign] <;> norm_num
      · exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha (by linarith)) (by positivity)
      · positivity
    · refine tangentMap_ballChart_eq (by rw [legDirection_portPoint]; exact hvτ) ?_
      refine Eq.trans ?_ (differential_val_legBand i hτ).symm
      simp only [CouponLabel.portEnd, Sum.elim_inr]
      rw [legDirection_portPoint]
      rw [fderiv_ballPoint_couponLegFraming _ i hs, hsρ]
    · refine tangentMap_ballChart_eq (by rw [legDirection_portPoint]; exact hvτ) ?_
      rw [legDirection_portPoint]
      refine Eq.trans ?_ (map_smul _ _ _).symm
      erw [differential_val_velocity i hτ]
      rw [map_smul, hdir, hc, legUnit, smul_smul, smul_smul, smul_smul]
      congr 1
      have := norm_legRay_pos i
      field_simp
  · rintro ⟨_, ⟨p, s, c, hs, hn, hc, rfl⟩, rfl⟩
    obtain i | i := p
    · exact i.elim0
    change Fin t.length at i
    rw [legDirection_portPoint] at hn
    have hρ := portRadius_le_exp i hs
    obtain ⟨τ, hτ, hτρ⟩ := exists_edgeRadius_eq i ⟨hρ.1, hρ.2.le⟩
    have hu := half_lt_sq_norm i hs
    set D := legStretch t.length i s
    have hDp : 0 < D := legStretch_pos i hs
    have hdir : fderiv ℝ ballPoint (s • legRay t.length i) (legRay t.length i) =
        D • legRay t.length i := fderiv_ballPoint_legRay i hs
    have hproj : ballChart (s • legRay t.length i) = (legBand t i τ).proj :=
      unitBallDomain.val_injective (by
        rw [val_ballChart, val_legBand i hτ, hτρ, ballPoint_smul_legRay i hs])
    refine ⟨⟨Sum.inr i, τ, hτ, c * (‖legRay t.length i‖ * D) /
      ((1 - portRadius t.length i) * if (t.get i).2 then 1 else -1), ?_,
        Prod.ext ?_ (Prod.ext ?_ rfl)⟩, s • legRay t.length i,
        mem_closedBall_zero_iff.2 hn, by
          show ballChart _ = ballChart _
          rw [legDirection_portPoint]⟩
    · have := sub_pos.2 (portRadius_lt_one i)
      have := mul_pos (norm_legRay_pos i) hDp
      simp only [CouponLabel.portPoint, CouponLabel.portEnd, Sum.elim_inr] at hc
      cases hb : (t.get i).2 <;> simp [hb, leftSign, -List.get_eq_getElem] at hc ⊢ <;>
        norm_num at hc
      · exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by linarith) this) (by linarith)
      · positivity
    · refine tangentMap_ballChart_eq (by rw [legDirection_portPoint]; exact hproj) ?_
      refine Eq.trans ?_ (differential_val_legBand i hτ).symm
      simp only [CouponLabel.portEnd, Sum.elim_inr]
      rw [legDirection_portPoint, fderiv_ballPoint_couponLegFraming _ i hs, hτρ]
    · refine tangentMap_ballChart_eq (by rw [legDirection_portPoint]; exact hproj) ?_
      rw [legDirection_portPoint]
      refine Eq.trans ?_ (map_smul _ _ _).symm
      erw [differential_val_velocity i hτ]
      rw [map_smul, hdir, legUnit, smul_smul, smul_smul, smul_smul]
      congr 1
      have := norm_legRay_pos i
      have := sub_pos.2 (portRadius_lt_one i)
      have : portRadius t.length i - 1 ≠ 0 := by linarith
      cases (t.get i).2 <;> simp <;> field_simp
  · refine Set.ext fun x => ⟨?_, ?_⟩
    · rintro ⟨⟨c, rfl⟩, -⟩
      exact ⟨_, mem_singleton _, rfl⟩
    · rintro ⟨_, rfl, rfl⟩
      exact ⟨⟨(0 : Fin 1), rfl⟩, ⟨(1 / 2, 1 / 2), by constructor <;> constructor <;> norm_num⟩,
        0, by simp, (congrArg ballChart Skein.radialCoupon_half).symm⟩

end Canon.CouponBall

end
