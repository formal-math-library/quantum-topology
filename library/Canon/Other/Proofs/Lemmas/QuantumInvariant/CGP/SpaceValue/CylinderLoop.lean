import Canon.Other.Proofs.Lemmas.Knot.CircleFraming
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CurveReparam
import Canon.Other.Proofs.Lemmas.Knot.FramingClassification
import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy
import Canon.Other.Proofs.Lemmas.Knot.FramingReversal
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryExamples
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Encircling.Picture
import Canon.Other.Proofs.Manifold.Surgery.KirbyMove

/-!
# Loops on the unit cylinder

A loop that goes once round the vertical cylinder of radius one, given by its angle and height, has
a framing by its inward radial vector turned towards the normal in the cylinder. On the flat circle
the number of turns gives the framing number, so every framing of the horizontal circle is met.

## Main definitions

* `Canon.CylinderProfile`, `Canon.CylinderProfile.toLink`

## Main results

* `Canon.CylinderProfile.framingNumber_flat`
* `Canon.CylinderProfile.exists_flat_of_range`
-/

noncomputable section

open Set Real Filter Topology
open scoped ContDiff

namespace Canon

open Skein.Encircled (side side_mul_self)
open Skein.RibbonExamples (Space)

/-- Angle, height and turn of the framing of a loop that goes once round the unit cylinder. -/
structure CylinderProfile where
  /-- The angle. -/
  angle : ℝ → ℝ
  /-- The height. -/
  height : ℝ → ℝ
  /-- The turn of the framing. -/
  turn : ℝ → ℝ
  /-- The number of turns of the framing. -/
  degree : ℤ
  smooth_angle : ContDiff ℝ ∞ angle
  smooth_height : ContDiff ℝ ∞ height
  smooth_turn : ContDiff ℝ ∞ turn
  angle_add_one : ∀ t, angle (t + 1) = angle t + 2 * π
  height_periodic : Function.Periodic height 1
  turn_add_one : ∀ t, turn (t + 1) = turn t + degree * (2 * π)
  deriv_angle_nonneg : ∀ t, 0 ≤ deriv angle t
  regular : ∀ t, 0 < deriv angle t ∨ deriv height t ≠ 0
  injective : ∀ s t, height s = height t →
    cos (angle s) = cos (angle t) → sin (angle s) = sin (angle t) → ∃ k : ℤ, t = s + k

namespace CylinderProfile

/-- Loops of strictly increasing angle are embedded. -/
lemma exists_int_of_strictMono {a : ℝ → ℝ} (ha : StrictMono a)
    (h1 : ∀ t, a (t + 1) = a t + 2 * π) {s t : ℝ} (hc : cos (a s) = cos (a t))
    (hs : sin (a s) = sin (a t)) : ∃ k : ℤ, t = s + k := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj hc hs : (a s : Real.Angle) = a t)
  have hper : ∀ n : ℤ, a (s + n) = a s + n * (2 * π) := fun n => by
    have h : Function.Periodic (fun x => a x - 2 * π * x) 1 := fun x => by simp only [h1]; ring
    have := h.int_mul n s
    simp only [mul_one] at this
    linear_combination this
  refine ⟨-k, ha.injective ?_⟩
  rw [hper]
  push_cast
  linear_combination -hk

variable (o : Bool) (P : CylinderProfile)

/-- The inward radial vector at an angle, up to sign. -/
def radial (a : ℝ) : Space := !₂[cos a, side o * sin a, 0]

/-- The point of the cylinder at an angle and a height. -/
def point (a z : ℝ) : Space := !₂[cos a, side o * sin a, z]

/-- The loop. -/
def curve (t : ℝ) : Space := point o (P.angle t) (P.height t)

/-- The speed of the loop in the coordinates of the cylinder. -/
def speed (t : ℝ) : ℝ := √(deriv P.angle t ^ 2 + deriv P.height t ^ 2)

/-- The unit normal of the loop in the cylinder. -/
def normal (t : ℝ) : Space :=
  (P.speed t)⁻¹ • !₂[deriv P.height t * sin (P.angle t),
    -(side o * (deriv P.height t * cos (P.angle t))), deriv P.angle t]

/-- The framing: the inward radial vector turned towards the normal in the cylinder. -/
def field (t : ℝ) : Space :=
  -(cos (P.turn t) • radial o (P.angle t) + sin (P.turn t) • P.normal o t)

lemma speed_pos (t : ℝ) : 0 < P.speed t := by
  refine Real.sqrt_pos.2 ?_
  rcases P.regular t with h | h
  · positivity
  · have := sq_pos_of_ne_zero h
    positivity

lemma periodic_deriv_angle (t : ℝ) : deriv P.angle (t + 1) = deriv P.angle t := by
  rw [← deriv_comp_add_const]
  simp [P.angle_add_one]

lemma periodic_deriv_height (t : ℝ) : deriv P.height (t + 1) = deriv P.height t := by
  rw [← deriv_comp_add_const]
  exact congrArg (fun f => deriv f t) (funext P.height_periodic)

lemma contDiff_curve : ContDiff ℝ ∞ (P.curve o) := by
  have := P.smooth_angle
  have := P.smooth_height
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [curve, point] <;> fun_prop

lemma deriv_curve (t : ℝ) : deriv (P.curve o) t =
    !₂[-(deriv P.angle t * sin (P.angle t)), side o * (deriv P.angle t * cos (P.angle t)),
      deriv P.height t] := by
  have ha := (P.smooth_angle.differentiable (by simp) t).hasDerivAt
  refine (Skein.Encircled.hasDerivAt_coords (ha.cos.congr_deriv (by ring))
    ((ha.sin.const_mul (side o)).congr_deriv (by ring))
    (P.smooth_height.differentiable (by simp) t).hasDerivAt).deriv

lemma isFraming_field : IsFraming (P.curve o) (P.field o) where
  smooth := by
    have ha := P.smooth_angle
    have hz := P.smooth_height
    have ht := P.smooth_turn
    have ha' : ContDiff ℝ ∞ (deriv P.angle) := (contDiff_infty_iff_deriv.mp ha).2
    have hz' : ContDiff ℝ ∞ (deriv P.height) := (contDiff_infty_iff_deriv.mp hz).2
    have hs : ContDiff ℝ ∞ fun t => (P.speed t)⁻¹ :=
      (((ha'.pow 2).add (hz'.pow 2)).sqrt fun t => (Real.sqrt_pos.1 (P.speed_pos t)).ne').inv
        fun t => (P.speed_pos t).ne'
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [field, normal, radial] <;> fun_prop
  periodic t := by
    simp only [field, normal, radial, speed, P.periodic_deriv_angle, P.periodic_deriv_height,
      P.angle_add_one, P.turn_add_one, cos_add_two_pi, sin_add_two_pi, cos_add_int_mul_two_pi,
      sin_add_int_mul_two_pi]
  ne_smul_deriv t c h := by
    rw [P.deriv_curve] at h
    have e0 := congrArg (fun x : Space => x 0) h
    have e1 := congrArg (fun x : Space => x 1) h
    have e2 := congrArg (fun x : Space => x 2) h
    simp [field, normal, radial] at e0 e1 e2
    have hs := side_mul_self o
    have hv := P.speed_pos t
    have hsq : P.speed t ^ 2 = deriv P.angle t ^ 2 + deriv P.height t ^ 2 :=
      Real.sq_sqrt (by positivity)
    set a := P.angle t
    set θ := P.turn t
    set u := deriv P.angle t
    set w := deriv P.height t
    set q := P.speed t
    have hca := sin_sq_add_cos_sq a
    have hcos : cos θ = 0 := by
      linear_combination -cos a * e0 - side o * sin a * e1 -
        (cos θ + c * 0) * hca - (cos θ * sin a ^ 2 - sin θ * q⁻¹ * w * cos a * sin a +
          c * u * cos a * sin a) * hs
    have hsin : sin θ * q⁻¹ * q ^ 2 = 0 := by
      rw [hsq]
      linear_combination -w * sin a * e0 + side o * w * cos a * e1 - u * e2 -
        (sin θ * q⁻¹ * w ^ 2 - c * u * w) * hca -
        (sin θ * q⁻¹ * w ^ 2 * cos a ^ 2 - cos θ * w * sin a * cos a -
          c * u * w * cos a ^ 2) * hs
    have : sin θ = 0 := by
      simpa [hv.ne'] using hsin
    simpa [hcos, this] using sin_sq_add_cos_sq θ

/-- The loop with its framing, as a link of one component. -/
def toLink : SpatialFramedLink where
  numComponents := 1
  curve _ := P.curve o
  smooth _ := P.contDiff_curve o
  periodic _ t := by
    simp only [curve, point, P.angle_add_one, P.height_periodic t, cos_add_two_pi, sin_add_two_pi]
  deriv_ne_zero _ t h := by
    rw [P.deriv_curve] at h
    have e0 := congrArg (fun x : Space => x 0) h
    have e1 := congrArg (fun x : Space => x 1) h
    have e2 := congrArg (fun x : Space => x 2) h
    simp at e0 e1 e2
    rcases P.regular t with hu | hw
    · have hs : side o ≠ 0 := fun h0 => by simpa [h0] using side_mul_self o
      have hsin := e0.resolve_left hu.ne'
      have hcos := (e1.resolve_left hs).resolve_left hu.ne'
      simpa [hsin, hcos] using sin_sq_add_cos_sq (P.angle t)
    · exact hw e2
  eq_imp i j s t h := ⟨Subsingleton.elim (α := Fin 1) i j, P.injective s t
    (by simpa [curve, point] using congrArg (fun x : Space => x 2) h)
    (by simpa [curve, point] using congrArg (fun x : Space => x 0) h) (by
      have e := congrArg (fun x : Space => x 1) h
      simp [curve, point] at e
      exact e.resolve_right fun h0 => by simpa [h0] using side_mul_self o)⟩
  framing _ := P.field o
  isFraming _ := P.isFraming_field o

/-- The flat circle with a given turn of the framing. -/
def flat (θ : ℝ → ℝ) (n : ℤ) (hθ : ContDiff ℝ ∞ θ) (hn : ∀ t, θ (t + 1) = θ t + n * (2 * π)) :
    CylinderProfile where
  angle t := 2 * π * t
  height _ := 0
  turn := θ
  degree := n
  smooth_angle := by fun_prop
  smooth_height := contDiff_const
  smooth_turn := hθ
  angle_add_one t := by ring
  height_periodic _ := rfl
  turn_add_one := hn
  deriv_angle_nonneg t := by simp [pi_pos.le]
  regular t := .inl (by simp [pi_pos])
  injective s t _ hc hs := exists_int_of_strictMono
    (strictMono_id.const_mul (by positivity : (0 : ℝ) < 2 * π)) (fun t => by simp; ring) hc hs

variable (θ : ℝ → ℝ) (n : ℤ) (hθ : ContDiff ℝ ∞ θ) (hn : ∀ t, θ (t + 1) = θ t + n * (2 * π))

lemma deriv_curve_flat (t : ℝ) : deriv ((flat θ n hθ hn).curve o) t =
    !₂[-(2 * π * sin (2 * π * t)), side o * (2 * π * cos (2 * π * t)), 0] := by
  have e : deriv (flat θ n hθ hn).angle t = 2 * π :=
    (((hasDerivAt_id t).const_mul (2 * π)).congr_deriv (mul_one _)).deriv
  rw [deriv_curve, e, show deriv (flat θ n hθ hn).height t = 0 from deriv_const t (0 : ℝ)]
  rfl

lemma isShadowImmersed_flat : IsShadowImmersed ((flat θ n hθ hn).curve o) :=
  ⟨((flat θ n hθ hn).toLink o).smooth ⟨0, Nat.one_pos⟩,
    ((flat θ n hθ hn).toLink o).periodic ⟨0, Nat.one_pos⟩, fun t => by
    have e := sin_sq_add_cos_sq (2 * π * t)
    rw [deriv_curve_flat]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h2 : (-(2 * π * sin (2 * π * t))) ^ 2 + (side o * (2 * π * cos (2 * π * t))) ^ 2 =
        (2 * π) ^ 2 := by
      linear_combination (2 * π * cos (2 * π * t)) ^ 2 * side_mul_self o + (2 * π) ^ 2 * e
    linarith [sq_pos_of_pos two_pi_pos]⟩

/-- The upward field of the flat circle has push-off linking zero. -/
lemma hasPushOffLinking_flat_up :
    HasPushOffLinking ((flat θ n hθ hn).curve o) (fun _ => !₂[0, 0, 1]) 0 := by
  have e : (fun _ : ℝ => (!₂[0, 0, 1] : Space)) = fun _ => HopfPair.up := funext fun _ => by
    ext j; fin_cases j <;> simp [HopfPair.up]
  rw [e]
  rcases o with _ | _
  · have h' :=
      (CircleFraming.flatUnknot.reverseComponents fun _ => true).hasPushOffLinking_framingNumber
      ⟨0, Nat.one_pos⟩
    erw [SpatialFramedLink.framingNumber_reverseComponents,
      CircleFraming.framingNumber_flatUnknot] at h'
    convert h' using 1
    swap
    · funext t
      simp [SpatialFramedLink.reverseComponents, CircleFraming.flatUnknot]
    funext t
    show (flat θ n hθ hn).curve false t = CircleFraming.flatUnknot.curve ⟨0, Nat.one_pos⟩ (-t)
    rw [show CircleFraming.flatUnknot.curve ⟨0, Nat.one_pos⟩ = HopfPair.horizontalCircle from
      CircleFraming.curve_unlink_one _]
    ext j
    fin_cases j <;> simp [flat, curve, point, side, HopfPair.horizontalCircle]
  · convert CircleFraming.hasPushOffLinking_up using 1
    funext t
    ext j
    fin_cases j <;> simp [flat, curve, point, side, HopfPair.horizontalCircle]

/-- The framing of the flat circle is homotopic to the normal field turned as often. -/
lemma areFramingsHomotopic_flat {φ : ℝ → ℝ} {k : ℤ} (hφ : ContDiff ℝ ∞ φ)
    (hφk : ∀ t, φ (t + 1) = φ t + k * (2 * π)) (hc : ∀ t, cos (θ t) = side o * cos (φ t))
    (hs : ∀ t, sin (θ t) = -sin (φ t)) :
    AreFramingsHomotopic ((flat θ n hθ hn).curve o) ((flat θ n hθ hn).field o)
      (turnedField ((flat θ n hθ hn).curve o) fun t => k * (2 * π) * t) := by
  set P := flat θ n hθ hn
  set γ := P.curve o
  have hγ : IsShadowImmersed γ := isShadowImmersed_flat o θ n hθ hn
  have h1 : AreFramingsHomotopic γ (P.field o) (turnedField γ φ) := by
    refine ⟨fun u => normalField γ
      (fun t => ((1 - smoothTransition u) / (2 * π) + smoothTransition u) * cos (φ t))
      fun t => sin (φ t), hγ.contDiff_normalField
      (b := fun p : ℝ × ℝ => ((1 - smoothTransition p.1) / (2 * π) + smoothTransition p.1) *
        cos (φ p.2))
      (c := fun p : ℝ × ℝ => sin (φ p.2)) ?_ (hφ.comp contDiff_snd).sin, fun u => ?_, ?_, ?_⟩
    · exact (((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).div_const
        _).add (smoothTransition.contDiff.comp contDiff_fst)).mul (hφ.comp contDiff_snd).cos
    · have hpos : 0 < (1 - smoothTransition u) / (2 * π) + smoothTransition u := by
        rcases (smoothTransition.nonneg u).lt_or_eq with h | h
        · exact add_pos_of_nonneg_of_pos
            (div_nonneg (sub_nonneg.2 (smoothTransition.le_one u)) two_pi_pos.le) h
        · rw [← h]; simp; positivity
      refine hγ.isFraming_normalField (contDiff_const.mul hφ.cos) hφ.sin
        (fun t => by show _ * cos (φ (t + 1)) = _; rw [hφk, cos_add_int_mul_two_pi])
        (fun t => by show sin (φ (t + 1)) = _; rw [hφk, sin_add_int_mul_two_pi]) fun t => ?_
      by_contra h
      push Not at h
      have e := sin_sq_add_cos_sq (φ t)
      simp [(mul_eq_zero.1 h.1).resolve_left hpos.ne', h.2] at e
    · funext t
      have hu : deriv P.angle t = 2 * π :=
        (((hasDerivAt_id t).const_mul (2 * π)).congr_deriv (mul_one _)).deriv
      have hw : deriv P.height t = 0 := deriv_const t (0 : ℝ)
      have hsp : P.speed t = 2 * π := by simp [speed, hu, hw, Real.sqrt_sq two_pi_pos.le]
      have hpi := inv_mul_cancel₀ pi_ne_zero
      simp only [field, normal, hsp, hu, hw, normalField, blackboardField,
        show deriv γ t = _ from deriv_curve_flat o θ n hθ hn t]
      ext j
      fin_cases j <;> simp [P, radial, hc, hs, flat]
      · linear_combination (cos (φ t) * side o * cos (2 * π * t)) * hpi
      · linear_combination (cos (φ t) * sin (2 * π * t)) * hpi -
          (cos (φ t) * sin (2 * π * t)) * side_mul_self o
      · linear_combination (-sin (φ t)) * hpi
    · funext t
      simp [turnedField]
  have h2 := hγ.areFramingsHomotopic_turnedField (r := fun _ => 0) contDiff_const (fun _ => rfl)
    hφ (θ := fun t => k * (2 * π) * t) (contDiff_const.mul contDiff_id) hφk (fun t => by ring)
  exact h1.trans (by simpa [turnedField] using h2)

/-- The framing number of a flat circle counts its turns, anticlockwise ones negatively. -/
theorem framingNumber_flat (i : Fin 1) :
    ((flat θ n hθ hn).toLink o).framingNumber i = bif o then -n else n := by
  set P := flat θ n hθ hn
  set γ := P.curve o
  have hγ : IsShadowImmersed γ := isShadowImmersed_flat o θ n hθ hn
  have hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, t = s + k := fun s t e =>
    ((P.toLink o).eq_imp i i s t e).2
  obtain ⟨K, hK⟩ := hγ.exists_hasPushOffLinking_turned hinj (t₀ := 0) fun s h0 h1 => by
    obtain ⟨k, hk⟩ := hinj 0 s (by
      ext j; fin_cases j
      exacts [h0.symm, h1.symm, rfl])
    exact ⟨k, hk⟩
  have hK0 : K = 0 := by
    have hh : AreFramingsHomotopic γ (turnedField γ fun _ => π / 2)
        (turnedField γ fun t => ((0 : ℤ) : ℝ) * (2 * π) * t) := by
      have := hγ.areFramingsHomotopic_turnedField (r := fun _ => 0) (φ := fun _ => π / 2)
        (θ := fun t => ((0 : ℤ) : ℝ) * (2 * π) * t) contDiff_const (fun _ => rfl) contDiff_const
        (contDiff_const.mul contDiff_id) (k := 0) (by simp) (by simp)
      simpa [turnedField] using this
    obtain ⟨W, hW, hWf, h0, h1⟩ := hh
    have h := HasPushOffLinking.of_family (Γ := fun _ => γ) (W := W)
      (hγ.smooth.comp contDiff_snd) hW (fun _ => hγ.periodic) (fun _ => hinj)
      (fun _ => (P.toLink o).deriv_ne_zero i) hWf (k := 0) (by
        convert hasPushOffLinking_flat_up o θ n hθ hn using 1
        rw [h0]
        funext t
        simp [turnedField, normalField])
    rw [h1] at h
    obtain ⟨ε, a, b⟩ := ((hK 0).and h).exists
    have := a.symm.trans b
    simpa using this
  obtain ⟨φ, k, hφ, hφk, hk, hc, hs⟩ : ∃ (φ : ℝ → ℝ) (k : ℤ), ContDiff ℝ ∞ φ ∧
      (∀ t, φ (t + 1) = φ t + k * (2 * π)) ∧ k = (bif o then -n else n) ∧
      (∀ t, cos (θ t) = side o * cos (φ t)) ∧ ∀ t, sin (θ t) = -sin (φ t) := by
    cases o
    · exact ⟨fun t => θ t + π, n, hθ.add contDiff_const, fun t => by simp only [hn]; ring, rfl,
        fun t => by simp [side], fun t => by simp⟩
    · exact ⟨fun t => -θ t, -n, hθ.neg, fun t => by simp only [hn]; push_cast; ring, rfl,
        fun t => by simp [side], fun t => by simp⟩
  obtain ⟨W', hW', hWf, h0, h1⟩ := (areFramingsHomotopic_flat o θ n hθ hn hφ hφk hc hs).symm
  rw [← hk]
  refine (P.toLink o).framingNumber_eq_of_hasPushOffLinking i (k := k) ?_
  have h := HasPushOffLinking.of_family (Γ := fun _ => γ) (W := W')
    (hγ.smooth.comp contDiff_snd) hW' (fun _ => hγ.periodic) (fun _ => hinj)
    (fun _ => (P.toLink o).deriv_ne_zero i) hWf (k := k) (by
      rw [h0]; simpa [hK0] using hK k)
  rw [h1] at h
  exact h

/-- A framed circle on the horizontal unit circle is, up to parameter and homotopy of framings,
a flat one. -/
theorem exists_flat_of_range (K : SpatialFramedLink) (i : Fin K.numComponents) {ε : ℤ}
    (hK : range (K.curve i) = horizontalUnitCircle) (hε : K.framingNumber i = ε) :
    ∃ (o : Bool) (g : CircleReparam), ∀ (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ)
      (hn : ∀ t, θ (t + 1) = θ t + (bif o then -ε else ε : ℤ) * (2 * π)),
      (∀ t, K.curve i t = (flat θ _ hθ hn).curve o (g.toFun t)) ∧
      AreFramingsHomotopic (K.curve i) (K.framing i)
        (fun t => (flat θ _ hθ hn).field o (g.toFun t)) := by
  have e := CircleFraming.curve_unlink_one
  obtain ⟨r, g₀, hg₀⟩ := exists_circleReparam (K.smooth i) (e ⟨0, Nat.one_pos⟩ ▸
      (Link.unlink 1).smooth _) (K.periodic _) HopfPair.periodic_horizontalCircle
    (K.deriv_ne_zero _)
    (fun t => e ⟨0, Nat.one_pos⟩ ▸ (Link.unlink 1).deriv_ne_zero _ t)
    (fun s t h => (K.eq_imp _ _ s t h).2)
    (fun s t h => ((Link.unlink 1).eq_imp _ _ s t ((e ⟨0, Nat.one_pos⟩).symm ▸ h)).2)
    (by rw [hK, SurgeryExamples.range_horizontalCircle]; rfl)
  obtain ⟨o, g, hg⟩ : ∃ (o : Bool) (g : CircleReparam), ∀ t, K.curve i t =
      point o (2 * π * g.toFun t) 0 := by
    cases r
    · refine ⟨true, g₀, fun t => (show K.curve i t = _ from hg₀ t).trans ?_⟩
      ext j; fin_cases j <;> simp [HopfPair.horizontalCircle, point, side]
    · refine ⟨false, ⟨fun t => -g₀.toFun (-t), (g₀.smooth.comp contDiff_neg).neg, fun t => ?_,
        fun t => ?_⟩, fun t => ?_⟩
      · rw [deriv.fun_neg, deriv_comp_neg]
        simpa using g₀.deriv_pos (-t)
      · have := g₀.map_add_one (-(t + 1))
        rw [show -(t + 1) + 1 = -t by ring] at this
        linarith
      · have h := hg₀ (-t)
        simp only [if_true, neg_neg] at h
        rw [h]
        ext j; fin_cases j <;> simp [HopfPair.horizontalCircle, point, side]
  refine ⟨o, g, fun θ hθ hn => ⟨hg, ?_⟩⟩
  set P := flat θ (bif o then -ε else ε) hθ hn
  have hcur : (fun t => (P.toLink o).curve ⟨0, Nat.one_pos⟩ (g.toFun t)) = K.curve i :=
    funext fun t => (hg t).symm
  have hv : IsFraming (K.curve i) fun t => P.field o (g.toFun t) := by
    rw [← hcur]
    exact IsFraming.comp g.smooth (fun t => ⟨1, by simp [g.map_add_one]⟩) ((P.toLink o).smooth _)
      ((P.toLink o).isFraming _)
  let one : SpatialFramedLink :=
    ⟨⟨1, fun _ => K.curve i, fun _ => K.smooth i, fun _ => K.periodic i,
      fun _ => K.deriv_ne_zero i,
      fun a b s t h => ⟨Subsingleton.elim (α := Fin 1) a b, (K.eq_imp i i s t h).2⟩⟩,
      fun _ => K.framing i, fun _ => K.isFraming i⟩
  have hone : one.framingNumber ⟨0, Nat.one_pos⟩ = ε :=
    one.framingNumber_eq_of_hasPushOffLinking _ (hε ▸ K.hasPushOffLinking_framingNumber i)
  let two : SpatialFramedLink :=
    ⟨one.toLink, fun _ t => P.field o (g.toFun t), fun _ => hv⟩
  have htwo : two.framingNumber ⟨0, Nat.one_pos⟩ = ε := by
    have h := SpatialFramedLink.framingNumber_eq_of_isotopy (F := two) (G := P.toLink o)
      (Equiv.refl _) .refl (fun _ => g) (fun _ t => hg t) (fun a => by
        have hid : ∀ t, fderiv ℝ (AmbientIsotopy.refl.toFun 1) (two.curve a t) (two.framing a t) =
            two.framing a t := fun t => by
          show fderiv ℝ (fun x : Space => x) _ _ = _
          simp
        simp only [hid]
        show AreFramingsHomotopic (fun t => (P.toLink o).curve ⟨0, Nat.one_pos⟩ (g.toFun t))
          (fun t => P.field o (g.toFun t)) fun t => P.field o (g.toFun t)
        rw [hcur]
        exact hv.homotopic_refl) ⟨0, Nat.one_pos⟩
    rw [← h]
    refine (framingNumber_flat o θ _ hθ hn _).trans ?_
    cases o <;> simp
  exact SpatialFramedLink.areFramingsHomotopic_of_framingNumber_eq (L := one.toLink)
    (v := one.framing) (w := fun _ t => P.field o (g.toFun t)) one.isFraming (fun _ => hv)
    ⟨0, Nat.one_pos⟩ (hone.trans htwo.symm)

end CylinderProfile

end Canon

end
