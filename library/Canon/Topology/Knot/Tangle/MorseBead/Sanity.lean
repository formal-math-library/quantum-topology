import Canon.Topology.Knot.Tangle.MorseBead
import Canon.Topology.Knot.Kontsevich.FramedTangle.Sanity
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Tests for the bead on a wire in Morse position

`FramedTangle.morseBeadOnWire` is the framed tangle `A^z_x`: a straight vertical wire and a bead,
a small circle threaded on it.  The tests are:

* the skeleton (one interval from the lower to the upper boundary line, one circle) and the
  coordinates of the wire, of the bead and of their framings;
* the bead is the boundary of a flat disc that the wire pierces exactly once, in its interior,
  so the bead is an unknotted circle threaded on the wire;
* the sign of the linking: radius vector, velocity of the bead and velocity of the wire form a
  positively oriented triple, so the bead turns counterclockwise around the upward wire and the
  linking number is `+1`; for the mirror image the sign is negative;
* the framings: the wire carries the normal of the blackboard, and the bead pushed along its
  framing misses the disc, so its framing is the zero framing;
* the link with `FramedTangle.beadOnWire`, the other drawing of the same tangle: the two are
  isotopic as framed tangles with fixed ends;
* the tangle is in general position for the framed Kontsevich integral.
-/

namespace FramedTangle

namespace MorseBeadSanity

open Function Set Real
open scoped ContDiff

/-! ### Helpers -/

/-- A curve in `ℝ³` given by three coordinate functions has the coordinatewise
derivative. -/
theorem hasDerivAt_vec3 {f g h : ℝ → ℝ} {f' g' h' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun t => (!₂[f t, g t, h t] : EuclideanSpace ℝ (Fin 3))) !₂[f', g', h'] t := by
  have hpi : HasDerivAt (fun t => ![f t, g t, h t]) ![f', g', h'] t :=
    hasDerivAt_pi.2 fun i => by fin_cases i <;> simpa
  exact (PiLp.hasFDerivAt_toLp 2 (![f t, g t, h t])).comp_hasDerivAt t hpi

/-- A map to `ℝ³` with smooth coordinates is smooth. -/
theorem contDiff_vec3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g h : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (fun t => (!₂[f t, g t, h t] : EuclideanSpace ℝ (Fin 3))) :=
  contDiff_euclidean.2 fun i => by fin_cases i <;> simpa

/-- Two framed tangles with the same box, curves, end points and framings are equal. -/
theorem framedTangle_ext {X : TangleSkeleton} {L L' : FramedTangle X} (hw : L.width = L'.width)
    (hh : L.height = L'.height) (hc : L.circ = L'.circ) (ha : L.arc = L'.arc)
    (ht : L.topX = L'.topX) (hb : L.bottomX = L'.bottomX) (hcf : L.circFrame = L'.circFrame)
    (haf : L.arcFrame = L'.arcFrame) : L = L' := by
  obtain ⟨⟨⟩, _, _⟩ := L
  obtain ⟨⟨⟩, _, _⟩ := L'
  simp only at hw hh hc ha ht hb hcf haf
  subst hw hh hc ha ht hb hcf haf
  rfl

/-- A bead on the wire `s ↦ (1, 0, s)` drawn as an ellipse: the bead is
`z ↦ (1 + re z / 2, a im z, 1 / 2 + b re z + c im z)`, framed by `(l re z, 2 a l im z, m)`, and
the wire is framed by `(0, 1, 0)`.  For `a = 1 / 2`, `b = 1 / 4`, `c = 0`, `l = 1`, `m = 0` this
is `FramedTangle.morseBeadOnWire`; for `a = 2 / 5`, `b = 0`, `c = 3 / 10`, `l = 0`, `m = 1` it is
`FramedTangle.beadOnWire`; for `a = -1 / 2`, `b = 1 / 4`, `c = 0`, `l = 1`, `m = 0` it is the
mirror image of the former in the plane `y = 0`. -/
noncomputable def ellipseBead (a b c l m : ℝ) (ha : a ≠ 0) (ha' : |a| ≤ 1 / 2)
    (hbc : |b| + |c| < 1 / 2) (hlm : l ≠ 0 ∨ m ≠ 0) : FramedTangle TangleSkeleton.beadOnWire where
  width := 2
  height := 1
  width_pos := two_pos
  height_pos := one_pos
  circ _ z := !₂[1 + (z : ℂ).re / 2, a * (z : ℂ).im, 1 / 2 + (b * (z : ℂ).re + c * (z : ℂ).im)]
  arc _ s := !₂[1, 0, s]
  circ_contDiff _ := by
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    exact contDiff_vec3 (by fun_prop) (by fun_prop) (by fun_prop)
  arc_contDiff _ := contDiff_vec3 contDiff_const contDiff_const contDiff_id
  circ_deriv_ne_zero _ t h := by
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h
    have e : deriv (fun t => (!₂[1 + cos t / 2, a * sin t, 1 / 2 + (b * cos t + c * sin t)] :
        EuclideanSpace ℝ (Fin 3))) t = !₂[-sin t / 2, a * cos t, b * -sin t + c * cos t] :=
      (hasDerivAt_vec3 (((hasDerivAt_cos t).div_const 2).const_add 1)
        ((hasDerivAt_sin t).const_mul a) ((((hasDerivAt_cos t).const_mul b).add
          ((hasDerivAt_sin t).const_mul c)).const_add (1 / 2))).deriv
    rw [e] at h
    have h0 : -sin t / 2 = 0 := congrArg (· 0) h
    have h1 : a * cos t = 0 := congrArg (· 1) h
    have hc : cos t = 0 := (mul_eq_zero.1 h1).resolve_left ha
    have hs : sin t = 0 := by linarith
    have h2 := sin_sq_add_cos_sq t
    rw [hc, hs] at h2
    norm_num at h2
  arc_deriv_ne_zero _ s _ h := by
    have e : deriv (fun s : ℝ => (!₂[(1 : ℝ), 0, s] : EuclideanSpace ℝ (Fin 3))) s =
        !₂[0, 0, 1] :=
      (hasDerivAt_vec3 (hasDerivAt_const s (1 : ℝ)) (hasDerivAt_const s (0 : ℝ))
        (hasDerivAt_id s)).deriv
    rw [e] at h
    exact one_ne_zero (congrArg (· 2) h)
  injective := by
    rintro (⟨i, z⟩ | ⟨j, s, hs⟩) (⟨i', z'⟩ | ⟨j', s', hs'⟩) h <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at h
    · have h0 : 1 + (z : ℂ).re / 2 = 1 + (z' : ℂ).re / 2 := congrArg (· 0) h
      have h1 : a * (z : ℂ).im = a * (z' : ℂ).im := congrArg (· 1) h
      obtain rfl : i = i' := Subsingleton.elim (α := Fin 1) i i'
      rw [Circle.ext (Complex.ext (by linarith) (mul_left_cancel₀ ha h1))]
    · have h0 : 1 + (z : ℂ).re / 2 = 1 := congrArg (· 0) h
      have h1 : a * (z : ℂ).im = 0 := congrArg (· 1) h
      exact absurd (Complex.ext (by simp only [Complex.zero_re]; linarith)
        ((mul_eq_zero.1 h1).resolve_left ha)) z.coe_ne_zero
    · have h0 : (1 : ℝ) = 1 + (z' : ℂ).re / 2 := congrArg (· 0) h
      have h1 : 0 = a * (z' : ℂ).im := congrArg (· 1) h
      exact absurd (Complex.ext (by simp only [Complex.zero_re]; linarith)
        ((mul_eq_zero.1 h1.symm).resolve_left ha)) z'.coe_ne_zero
    · have h2 : s = s' := congrArg (· 2) h
      obtain rfl : j = j' := Subsingleton.elim (α := Fin 1) j j'
      subst h2
      rfl
  topX _ := 1
  bottomX _ := 1
  topX_strictMono x y h :=
    absurd h (by rw [Subsingleton.elim (α := Fin 1) x y]; exact lt_irrefl _)
  bottomX_strictMono x y h :=
    absurd h (by rw [Subsingleton.elim (α := Fin 1) x y]; exact lt_irrefl _)
  topX_mem _ := ⟨one_pos, one_lt_two⟩
  bottomX_mem _ := ⟨one_pos, one_lt_two⟩
  arc_end j e := by cases e <;> rfl
  circ_mem _ z := by
    have hr := abs_le.1 ((Complex.abs_re_le_norm z).trans_eq (Circle.norm_coe z))
    have hi := (Complex.abs_im_le_norm z).trans_eq (Circle.norm_coe z)
    have hy : |a * (z : ℂ).im| ≤ 1 / 2 := by
      rw [abs_mul]
      nlinarith [abs_nonneg a, abs_nonneg (z : ℂ).im]
    have hz : |b * (z : ℂ).re + c * (z : ℂ).im| < 1 / 2 := by
      have h1 : |b * (z : ℂ).re| ≤ |b| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg b)
          ((Complex.abs_re_le_norm z).trans_eq (Circle.norm_coe z))
      have h2 : |c * (z : ℂ).im| ≤ |c| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg c) hi
      linarith [abs_add_le (b * (z : ℂ).re) (c * (z : ℂ).im)]
    have hy' := abs_le.1 hy
    have hz' := abs_lt.1 hz
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      linarith [hr.1, hr.2]
  arc_mem _ s hs := ⟨⟨one_pos, one_lt_two⟩, ⟨neg_one_lt_zero, one_pos⟩, hs⟩
  circFrame _ z := !₂[l * (z : ℂ).re, 2 * a * l * (z : ℂ).im, m]
  arcFrame _ _ := !₂[0, 1, 0]
  circFrame_contDiff _ := by
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    exact contDiff_vec3 (by fun_prop) (by fun_prop) (by fun_prop)
  arcFrame_contDiff _ := contDiff_const
  circFrame_ne _ t k h := by
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h
    have e : deriv (fun t => (!₂[1 + cos t / 2, a * sin t, 1 / 2 + (b * cos t + c * sin t)] :
        EuclideanSpace ℝ (Fin 3))) t = !₂[-sin t / 2, a * cos t, b * -sin t + c * cos t] :=
      (hasDerivAt_vec3 (((hasDerivAt_cos t).div_const 2).const_add 1)
        ((hasDerivAt_sin t).const_mul a) ((((hasDerivAt_cos t).const_mul b).add
          ((hasDerivAt_sin t).const_mul c)).const_add (1 / 2))).deriv
    rw [e] at h
    have h0 : l * cos t = k * (-sin t / 2) := congrArg (· 0) h
    have h1 : 2 * a * l * sin t = k * (a * cos t) := congrArg (· 1) h
    have h2 : m = k * (b * -sin t + c * cos t) := congrArg (· 2) h
    have h1' : 2 * l * sin t = k * cos t := mul_left_cancel₀ ha (by linarith)
    have hcs := sin_sq_add_cos_sq t
    have hk : k = 0 := by
      have : k * (sin t ^ 2 + cos t ^ 2) = 0 := by
        linear_combination (-cos t) * h1' + 2 * sin t * h0
      rwa [hcs, mul_one] at this
    rw [hk, zero_mul] at h0 h1' h2
    have hl : l = 0 := by
      have : l * (sin t ^ 2 + cos t ^ 2) = 0 := by
        linear_combination (sin t / 2) * h1' + cos t * h0
      rwa [hcs, mul_one] at this
    exact hlm.elim (fun h => h hl) fun h => h h2
  arcFrame_ne _ s _ k h := by
    have e : deriv (fun s : ℝ => (!₂[(1 : ℝ), 0, s] : EuclideanSpace ℝ (Fin 3))) s =
        !₂[0, 0, 1] :=
      (hasDerivAt_vec3 (hasDerivAt_const s (1 : ℝ)) (hasDerivAt_const s (0 : ℝ))
        (hasDerivAt_id s)).deriv
    rw [e] at h
    have h1 : (1 : ℝ) = k * 0 := congrArg (· 1) h
    rw [mul_zero] at h1
    exact one_ne_zero h1
  arcFrame_end _ _ := rfl

/-! ### The skeleton and the coordinates -/

/-- Skeleton. The skeleton has one circle, the bead, and one interval, the wire, with one end
point on each of the two boundary lines. -/
theorem skeleton_card :
    TangleSkeleton.beadOnWire.circles = 1 ∧ TangleSkeleton.beadOnWire.arcs = 1 ∧
      TangleSkeleton.beadOnWire.top = 1 ∧ TangleSkeleton.beadOnWire.bottom = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Skeleton. The wire starts on the lower boundary line and ends on the upper one. -/
theorem wire_ends (j : Fin TangleSkeleton.beadOnWire.arcs) :
    (TangleSkeleton.beadOnWire.ends (j, false)).isRight = true ∧
      (TangleSkeleton.beadOnWire.ends (j, true)).isLeft = true :=
  ⟨rfl, rfl⟩

/-- Value. The tangle lies in the box of width `2` and height `1`. -/
theorem box_eq : morseBeadOnWire.width = 2 ∧ morseBeadOnWire.height = 1 :=
  ⟨rfl, rfl⟩

/-- Value. The wire is the straight vertical strand `s ↦ (1, 0, s)`. -/
theorem wire_eq (j : Fin TangleSkeleton.beadOnWire.arcs) (s : ℝ) :
    morseBeadOnWire.arc j s = !₂[1, 0, s] :=
  rfl

/-- Value. The wire runs upward, from the point `(1, 0, 0)` of the lower boundary line to the
point `(1, 0, 1)` of the upper one, and its height is its parameter. -/
theorem wire_upward (j : Fin TangleSkeleton.beadOnWire.arcs) :
    morseBeadOnWire.arc j 0 = !₂[1, 0, 0] ∧
      morseBeadOnWire.arc j 1 = !₂[1, 0, morseBeadOnWire.height] ∧
      StrictMono fun s => morseBeadOnWire.arc j s 2 :=
  ⟨rfl, rfl, fun _ _ h => h⟩

/-- Value. The bead is the curve `z ↦ (1 + re z / 2, im z / 2, 1 / 2 + re z / 4)` on the unit
circle. -/
theorem bead_eq (i : Fin TangleSkeleton.beadOnWire.circles) (z : Circle) :
    morseBeadOnWire.circ i z =
      !₂[1 + (z : ℂ).re / 2, (z : ℂ).im / 2, 1 / 2 + (z : ℂ).re / 4] :=
  rfl

/-- Value. In the angle: the bead is `t ↦ (1 + cos t / 2, sin t / 2, 1 / 2 + cos t / 4)`. -/
theorem bead_exp (i : Fin TangleSkeleton.beadOnWire.circles) (t : ℝ) :
    morseBeadOnWire.circ i (Circle.exp t) =
      !₂[1 + cos t / 2, sin t / 2, 1 / 2 + cos t / 4] := by
  rw [bead_eq]
  simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- Value. The velocity of the bead is `(-sin t / 2, cos t / 2, -sin t / 4)`. -/
theorem deriv_bead (i : Fin TangleSkeleton.beadOnWire.circles) (t : ℝ) :
    deriv (fun t => morseBeadOnWire.circ i (Circle.exp t)) t =
      !₂[-sin t / 2, cos t / 2, -sin t / 4] := by
  rw [funext (bead_exp i)]
  exact (hasDerivAt_vec3 (((hasDerivAt_cos t).div_const 2).const_add 1)
    ((hasDerivAt_sin t).div_const 2) (((hasDerivAt_cos t).div_const 4).const_add (1 / 2))).deriv

/-- Value. The velocity of the wire is the upward unit vector `(0, 0, 1)`. -/
theorem deriv_wire (j : Fin TangleSkeleton.beadOnWire.arcs) (s : ℝ) :
    deriv (morseBeadOnWire.arc j) s = !₂[0, 0, 1] :=
  (hasDerivAt_vec3 (hasDerivAt_const s (1 : ℝ)) (hasDerivAt_const s (0 : ℝ))
    (hasDerivAt_id s)).deriv

/-- Value. The wire carries the blackboard framing: the constant unit normal `(0, 1, 0)` of the
plane `y = 0`, which contains the wire and the two boundary lines. -/
theorem wire_framing (j : Fin TangleSkeleton.beadOnWire.arcs) (s : ℝ) :
    morseBeadOnWire.arcFrame j s = !₂[0, 1, 0] :=
  rfl

/-- Value. The framing of the bead is the horizontal radial field `z ↦ (re z, im z, 0)`, pointing
away from the wire. -/
theorem bead_framing (i : Fin TangleSkeleton.beadOnWire.circles) (z : Circle) :
    morseBeadOnWire.circFrame i z = !₂[(z : ℂ).re, (z : ℂ).im, 0] :=
  rfl

/-! ### The bead is threaded on the wire -/

/-- The bead is the boundary circle of a flat disc: its image is the set of the points of the
plane `z = 1 / 2 + (x - 1) / 2` at distance `1 / 2` from the axis `x = 1`, `y = 0`, the edge of
the disc `(x - 1) ^ 2 + y ^ 2 ≤ 1 / 4` of that plane.  So the bead is an unknotted circle. -/
theorem range_bead (i : Fin TangleSkeleton.beadOnWire.circles) :
    range (morseBeadOnWire.circ i) = {p : EuclideanSpace ℝ (Fin 3) |
      (p 0 - 1) ^ 2 + p 1 ^ 2 = 1 / 4 ∧ p 2 = 1 / 2 + (p 0 - 1) / 2} := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    have hz : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
      rw [← Complex.normSq_apply, Circle.normSq_coe]
    refine ⟨?_, ?_⟩
    · show (1 + (z : ℂ).re / 2 - 1) ^ 2 + ((z : ℂ).im / 2) ^ 2 = 1 / 4
      nlinarith
    · show 1 / 2 + (z : ℂ).re / 4 = 1 / 2 + (1 + (z : ℂ).re / 2 - 1) / 2
      ring
  · rintro ⟨h1, h2⟩
    have hw : ‖(⟨2 * (p 0 - 1), 2 * p 1⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]
      linarith
    refine ⟨⟨_, mem_sphere_zero_iff_norm.2 hw⟩, ?_⟩
    ext k
    fin_cases k
    · show 1 + 2 * (p 0 - 1) / 2 = p 0
      ring
    · show 2 * p 1 / 2 = p 1
      ring
    · show 1 / 2 + 2 * (p 0 - 1) / 4 = p 2
      rw [h2]
      ring

/-- The wire pierces the disc bounded by the bead exactly once: the point `(1, 0, s)` of the wire
lies on the disc `(x - 1) ^ 2 + y ^ 2 ≤ 1 / 4`, `z = 1 / 2 + (x - 1) / 2` only for `s = 1 / 2`,
where it is the centre of the disc. -/
theorem wire_mem_disc_iff (j : Fin TangleSkeleton.beadOnWire.arcs) (s : ℝ) :
    morseBeadOnWire.arc j s ∈ {p : EuclideanSpace ℝ (Fin 3) |
      (p 0 - 1) ^ 2 + p 1 ^ 2 ≤ 1 / 4 ∧ p 2 = 1 / 2 + (p 0 - 1) / 2} ↔ s = 1 / 2 := by
  show ((1 : ℝ) - 1) ^ 2 + (0 : ℝ) ^ 2 ≤ 1 / 4 ∧ s = 1 / 2 + ((1 : ℝ) - 1) / 2 ↔ s = 1 / 2
  constructor
  · rintro ⟨-, h⟩
    linarith
  · intro h
    exact ⟨by norm_num, by linarith⟩

/-- The linking number of the bead with the upward wire is `+1`.  At the point where the wire
pierces the disc, the radius vector from that point to a point of the bead, the velocity of the
bead there and the velocity of the wire form a positively oriented triple: the bead turns
counterclockwise around the wire as seen from above, so the wire crosses the disc, oriented by
its boundary, in the positive direction. -/
theorem linking_positive (i : Fin TangleSkeleton.beadOnWire.circles)
    (j : Fin TangleSkeleton.beadOnWire.arcs) (t s : ℝ) :
    0 < Matrix.det !![
      (morseBeadOnWire.circ i (Circle.exp t) - morseBeadOnWire.arc j (1 / 2)) 0,
      (morseBeadOnWire.circ i (Circle.exp t) - morseBeadOnWire.arc j (1 / 2)) 1,
      (morseBeadOnWire.circ i (Circle.exp t) - morseBeadOnWire.arc j (1 / 2)) 2;
      deriv (fun t => morseBeadOnWire.circ i (Circle.exp t)) t 0,
      deriv (fun t => morseBeadOnWire.circ i (Circle.exp t)) t 1,
      deriv (fun t => morseBeadOnWire.circ i (Circle.exp t)) t 2;
      deriv (morseBeadOnWire.arc j) s 0, deriv (morseBeadOnWire.arc j) s 1,
      deriv (morseBeadOnWire.arc j) s 2] := by
  rw [deriv_bead, deriv_wire, bead_exp, wire_eq, Matrix.det_fin_three]
  simp
  nlinarith [sin_sq_add_cos_sq t]

/-- The framing of the bead is the zero framing: the bead pushed off along its framing by any
`ε > 0` runs at distance `1 / 2 + ε` from the wire, so it misses the disc bounded by the bead and
its linking number with the bead is zero. -/
theorem bead_pushoff_notMem_disc (i : Fin TangleSkeleton.beadOnWire.circles) (ε : ℝ) (hε : 0 < ε)
    (z : Circle) :
    morseBeadOnWire.circ i z + ε • morseBeadOnWire.circFrame i z ∉
      {p : EuclideanSpace ℝ (Fin 3) |
        (p 0 - 1) ^ 2 + p 1 ^ 2 ≤ 1 / 4 ∧ p 2 = 1 / 2 + (p 0 - 1) / 2} := by
  have hz : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Circle.normSq_coe]
  rintro ⟨h, -⟩
  have h' : (1 + (z : ℂ).re / 2 + ε * (z : ℂ).re - 1) ^ 2 +
      ((z : ℂ).im / 2 + ε * (z : ℂ).im) ^ 2 ≤ 1 / 4 := h
  have e : (1 + (z : ℂ).re / 2 + ε * (z : ℂ).re - 1) ^ 2 +
      ((z : ℂ).im / 2 + ε * (z : ℂ).im) ^ 2 =
        (1 / 2 + ε) ^ 2 * ((z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im) := by
    ring
  rw [e, hz, mul_one] at h'
  nlinarith

/-- The framing of the wire is the blackboard framing: it has no twist.  The wire pushed off
along its framing by any `ε > 0` stays strictly in front of the blackboard `y = 0`, the plane
through the wire and the two boundary lines, so the pushoff never crosses that plane and does not
wind around the wire. -/
theorem wire_pushoff_in_front (j : Fin TangleSkeleton.beadOnWire.arcs) (ε : ℝ) (hε : 0 < ε)
    (s : ℝ) : 0 < (morseBeadOnWire.arc j s + ε • morseBeadOnWire.arcFrame j s) 1 := by
  show 0 < (0 : ℝ) + ε * 1
  linarith

/-- The pushoff of the wire also stays away from the bead: it runs at distance `ε` from the wire,
inside the disc bounded by the bead for `ε < 1 / 2`, and crosses the plane of that disc once. -/
theorem wire_pushoff_mem_disc_iff (j : Fin TangleSkeleton.beadOnWire.arcs) (ε : ℝ) (hε : 0 < ε)
    (hε' : ε < 1 / 2) (s : ℝ) :
    morseBeadOnWire.arc j s + ε • morseBeadOnWire.arcFrame j s ∈
      {p : EuclideanSpace ℝ (Fin 3) |
        (p 0 - 1) ^ 2 + p 1 ^ 2 < 1 / 4 ∧ p 2 = 1 / 2 + (p 0 - 1) / 2} ↔ s = 1 / 2 := by
  show ((1 : ℝ) + ε * 0 - 1) ^ 2 + ((0 : ℝ) + ε * 1) ^ 2 < 1 / 4 ∧
    s + ε * 0 = 1 / 2 + ((1 : ℝ) + ε * 0 - 1) / 2 ↔ s = 1 / 2
  constructor
  · rintro ⟨-, h⟩
    linarith
  · intro h
    exact ⟨by nlinarith, by linarith⟩

/-! ### The mirror image -/

/-- The mirror image of the bead on a wire in the plane `y = 0`: the bead runs the other
way around the wire. -/
noncomputable def mirrorBead : FramedTangle TangleSkeleton.beadOnWire :=
  ellipseBead (-1 / 2) (1 / 4) 0 1 0 (by norm_num) (by norm_num [abs_le]) (by norm_num)
    (Or.inl one_ne_zero)

/-- Fails. For the mirror image the triple of `linking_positive` is negatively oriented: its
bead has linking number `-1` with the upward wire. -/
theorem mirrorBead_linking_negative (i : Fin TangleSkeleton.beadOnWire.circles)
    (j : Fin TangleSkeleton.beadOnWire.arcs) (t s : ℝ) :
    Matrix.det !![
      (mirrorBead.circ i (Circle.exp t) - mirrorBead.arc j (1 / 2)) 0,
      (mirrorBead.circ i (Circle.exp t) - mirrorBead.arc j (1 / 2)) 1,
      (mirrorBead.circ i (Circle.exp t) - mirrorBead.arc j (1 / 2)) 2;
      deriv (fun t => mirrorBead.circ i (Circle.exp t)) t 0,
      deriv (fun t => mirrorBead.circ i (Circle.exp t)) t 1,
      deriv (fun t => mirrorBead.circ i (Circle.exp t)) t 2;
      deriv (mirrorBead.arc j) s 0, deriv (mirrorBead.arc j) s 1,
      deriv (mirrorBead.arc j) s 2] < 0 := by
  have hb : ∀ t : ℝ, mirrorBead.circ i (Circle.exp t) =
      !₂[1 + cos t / 2, -1 / 2 * sin t, 1 / 2 + (1 / 4 * cos t + 0 * sin t)] := fun t => by
    show (!₂[1 + ((Circle.exp t : Circle) : ℂ).re / 2, -1 / 2 * ((Circle.exp t : Circle) : ℂ).im,
      1 / 2 + (1 / 4 * ((Circle.exp t : Circle) : ℂ).re + 0 * ((Circle.exp t : Circle) : ℂ).im)] :
        EuclideanSpace ℝ (Fin 3)) = _
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hd : deriv (fun t => mirrorBead.circ i (Circle.exp t)) t =
      !₂[-sin t / 2, -1 / 2 * cos t, 1 / 4 * -sin t + 0 * cos t] := by
    rw [funext hb]
    exact (hasDerivAt_vec3 (((hasDerivAt_cos t).div_const 2).const_add 1)
      ((hasDerivAt_sin t).const_mul (-1 / 2)) ((((hasDerivAt_cos t).const_mul (1 / 4)).add
        ((hasDerivAt_sin t).const_mul 0)).const_add (1 / 2))).deriv
  have hw : deriv (mirrorBead.arc j) s = !₂[0, 0, 1] :=
    (hasDerivAt_vec3 (hasDerivAt_const s (1 : ℝ)) (hasDerivAt_const s (0 : ℝ))
      (hasDerivAt_id s)).deriv
  have ha : mirrorBead.arc j (1 / 2) = !₂[1, 0, 1 / 2] := rfl
  rw [hd, hw, hb, ha, Matrix.det_fin_three]
  simp
  nlinarith [sin_sq_add_cos_sq t]

/-! ### The other drawing of the bead on a wire -/

/-- A path of framed tangles from `FramedTangle.morseBeadOnWire` (at `u = 0`) to
`FramedTangle.beadOnWire` (at `u = 1`): the ellipse of the bead is turned about the wire and its
framing is turned from the horizontal radial field to the vertical one.  The parameter enters
through `sin (π u / 2) ^ 2`, which stays in `[0, 1]`. -/
noncomputable def beadPath (u : ℝ) : FramedTangle TangleSkeleton.beadOnWire :=
  ellipseBead (1 / 2 - sin (π * u / 2) ^ 2 / 10) ((1 - sin (π * u / 2) ^ 2) / 4)
    (3 * sin (π * u / 2) ^ 2 / 10) (1 - sin (π * u / 2) ^ 2) (sin (π * u / 2) ^ 2)
    (ne_of_gt (by linarith [sin_sq_le_one (π * u / 2)]))
    (abs_le.2 ⟨by linarith [sin_sq_le_one (π * u / 2)], by linarith [sq_nonneg (sin (π * u / 2))]⟩)
    (by
      rw [abs_of_nonneg (by linarith [sin_sq_le_one (π * u / 2)]),
        abs_of_nonneg (by linarith [sq_nonneg (sin (π * u / 2))])]
      linarith [sin_sq_le_one (π * u / 2)])
    (by
      by_contra h
      push Not at h
      linarith [h.1, h.2])

/-- The path starts at the bead on a wire in Morse position. -/
theorem beadPath_zero : beadPath 0 = morseBeadOnWire := by
  refine framedTangle_ext rfl rfl ?_ rfl rfl rfl ?_ rfl
  · funext i z
    show (!₂[1 + (z : ℂ).re / 2, (1 / 2 - sin (π * 0 / 2) ^ 2 / 10) * (z : ℂ).im,
      1 / 2 + ((1 - sin (π * 0 / 2) ^ 2) / 4 * (z : ℂ).re +
        3 * sin (π * 0 / 2) ^ 2 / 10 * (z : ℂ).im)] : EuclideanSpace ℝ (Fin 3)) =
      !₂[1 + (z : ℂ).re / 2, (z : ℂ).im / 2, 1 / 2 + (z : ℂ).re / 4]
    rw [mul_zero, zero_div, sin_zero]
    congr 1
    ext k
    fin_cases k <;> simp <;> ring
  · funext i z
    show (!₂[(1 - sin (π * 0 / 2) ^ 2) * (z : ℂ).re,
      2 * (1 / 2 - sin (π * 0 / 2) ^ 2 / 10) * (1 - sin (π * 0 / 2) ^ 2) * (z : ℂ).im,
      sin (π * 0 / 2) ^ 2] : EuclideanSpace ℝ (Fin 3)) = !₂[(z : ℂ).re, (z : ℂ).im, 0]
    rw [mul_zero, zero_div, sin_zero]
    congr 1
    ext k
    fin_cases k <;> simp

/-- The path ends at `FramedTangle.beadOnWire`. -/
theorem beadPath_one : beadPath 1 = beadOnWire := by
  refine framedTangle_ext rfl rfl ?_ rfl rfl rfl ?_ rfl
  · funext i z
    show (!₂[1 + (z : ℂ).re / 2, (1 / 2 - sin (π * 1 / 2) ^ 2 / 10) * (z : ℂ).im,
      1 / 2 + ((1 - sin (π * 1 / 2) ^ 2) / 4 * (z : ℂ).re +
        3 * sin (π * 1 / 2) ^ 2 / 10 * (z : ℂ).im)] : EuclideanSpace ℝ (Fin 3)) =
      !₂[1 + (z : ℂ).re / 2, 2 * (z : ℂ).im / 5, 1 / 2 + 3 * (z : ℂ).im / 10]
    rw [mul_one, sin_pi_div_two]
    congr 1
    ext k
    fin_cases k <;> simp <;> ring
  · funext i z
    show (!₂[(1 - sin (π * 1 / 2) ^ 2) * (z : ℂ).re,
      2 * (1 / 2 - sin (π * 1 / 2) ^ 2 / 10) * (1 - sin (π * 1 / 2) ^ 2) * (z : ℂ).im,
      sin (π * 1 / 2) ^ 2] : EuclideanSpace ℝ (Fin 3)) = !₂[0, 0, 1]
    rw [mul_one, sin_pi_div_two]
    congr 1
    ext k
    fin_cases k <;> simp

/-- Link. The bead on a wire in Morse position and `FramedTangle.beadOnWire` are the same framed
tangle: they are isotopic through framed tangles with the same end points. -/
theorem isotopicRelBoundary_beadOnWire : morseBeadOnWire.IsotopicRelBoundary beadOnWire := by
  refine ⟨beadPath, beadPath_zero, beadPath_one, fun u => ⟨rfl, rfl⟩, fun i => ?_, fun j => ?_,
    fun i => ?_, fun j => ?_⟩
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ => (!₂[1 + ((Circle.exp p.2 : Circle) : ℂ).re / 2,
      (1 / 2 - sin (π * p.1 / 2) ^ 2 / 10) * ((Circle.exp p.2 : Circle) : ℂ).im,
      1 / 2 + ((1 - sin (π * p.1 / 2) ^ 2) / 4 * ((Circle.exp p.2 : Circle) : ℂ).re +
        3 * sin (π * p.1 / 2) ^ 2 / 10 * ((Circle.exp p.2 : Circle) : ℂ).im)] :
          EuclideanSpace ℝ (Fin 3))
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    exact contDiff_vec3 (by fun_prop) (by fun_prop) (by fun_prop)
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ => (!₂[(1 : ℝ), 0, p.2] : EuclideanSpace ℝ (Fin 3))
    exact contDiff_vec3 contDiff_const contDiff_const contDiff_snd
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      (!₂[(1 - sin (π * p.1 / 2) ^ 2) * ((Circle.exp p.2 : Circle) : ℂ).re,
        2 * (1 / 2 - sin (π * p.1 / 2) ^ 2 / 10) * (1 - sin (π * p.1 / 2) ^ 2) *
          ((Circle.exp p.2 : Circle) : ℂ).im,
        sin (π * p.1 / 2) ^ 2] : EuclideanSpace ℝ (Fin 3))
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    exact contDiff_vec3 (by fun_prop) (by fun_prop) (by fun_prop)
  · exact contDiff_const

/-- Link. In particular the two drawings are isotopic framed tangles. -/
theorem isotopic_beadOnWire : morseBeadOnWire.Isotopic beadOnWire := by
  obtain ⟨H, h0, h1, -, h⟩ := isotopicRelBoundary_beadOnWire
  exact ⟨H, h0, h1, h⟩

/-! ### General position -/

/-- The heights of the bead. -/
theorem bead_height (i : Fin TangleSkeleton.beadOnWire.circles) (θ : ℝ) :
    morseBeadOnWire.curve (.inl i) θ 2 = 1 / 2 + cos θ / 4 := by
  show 1 / 2 + ((Circle.exp θ : Circle) : ℂ).re / 4 = _
  simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- The bead on a wire in Morse position is a strict Morse tangle: the height has two critical
points, the top and the bottom of the bead; they are nondegenerate, with different values. -/
theorem isStrictMorse : morseBeadOnWire.IsStrictMorse := by
  have hb : ∀ i, (fun s => morseBeadOnWire.curve (.inl i) s 2) = fun s => 1 / 2 + cos s / 4 :=
    fun i => funext (bead_height i)
  have hd : deriv (fun s => 1 / 2 + cos s / 4) = fun s => -sin s / 4 :=
    funext fun s => (((hasDerivAt_cos s).div_const 4).const_add (1 / 2)).deriv
  have hd' : ∀ s, deriv (fun s => -sin s / 4) s = -cos s / 4 := fun s =>
    ((hasDerivAt_sin s).neg.div_const 4).deriv
  have hw : ∀ j s, deriv (fun s => morseBeadOnWire.curve (.inr j) s 2) s ≠ 0 := fun j s => by
    rw [show (fun s => morseBeadOnWire.curve (.inr j) s 2) = fun s => s from rfl, deriv_id'']
    exact one_ne_zero
  refine ⟨?_, ?_⟩
  · rintro (i | j) s _ h0 h1
    · rw [hb, hd] at h0 h1
      rw [hd'] at h1
      nlinarith [sin_sq_add_cos_sq s]
    · exact hw j s h0
  · rintro (i | j) s _ (i' | j') t _ h0 h1 h2
    · rw [hb, hd] at h0 h1
      rw [bead_height, bead_height] at h2
      refine congrArg₂ morseBeadOnWire.circ (Subsingleton.elim (α := Fin 1) i i')
        (Circle.ext (Complex.ext ?_ ?_))
      · simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
        linarith
      · simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
        linarith
    · exact (hw j' t h1).elim
    · exact (hw j s h0).elim
    · exact (hw j s h0).elim

/-- The bead on a wire in Morse position is in general position for the framed Kontsevich
integral: for small `ε > 0` its pushoff along the framing is again a strict Morse tangle, and
disjoint from it.  So its framed Kontsevich integral is defined, with values in the completed space
of chord diagrams on the skeleton of one interval and one circle. -/
theorem isEventuallyGenericPushoff : morseBeadOnWire.IsEventuallyGenericPushoff :=
  morseBeadOnWire.isEventuallyGenericPushoff_iff.2 isStrictMorse

/-- In particular it is a Morse tangle: the critical points of the height, all on the bead, are
nondegenerate. -/
theorem isMorse : morseBeadOnWire.IsMorse := isStrictMorse.1

end MorseBeadSanity

end FramedTangle
