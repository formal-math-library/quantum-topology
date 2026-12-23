import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Half twists of the plane

A half twist about a point of the plane turns a disc about this point by half a turn and fixes
every point outside a larger disc.  On the circles between the two discs the angle of the turn
falls from half a turn to zero.  Two points that lie opposite each other in the inner disc change
places.

How the angle falls does not matter up to isotopy.  It is left open here, and given by a profile.

## Main definitions

* `Published3.TwistProfile`: the angle of a twist as a function of the distance to its centre.
* `Published3.smoothHalfTwist ρ c k`: the `k`-th power of the half twist about the point `c`.
-/

open scoped ContDiff Manifold

namespace Published3

/-- A **twist profile**: the function `ρ` in the formula `(r, θ) ↦ (r, θ + a ρ(r))` of a twist by the
angle `a`, in polar coordinates about its centre.  So `ρ` is a smooth function of the distance to
the centre, which tells by which fraction of the full angle the circle at this distance is turned.
It is `1` up to the distance `inner`, which is positive, and `0` from the distance `outer` on.

See more: standard notion (B. Farb and D. Margalit, A primer on mapping class groups, 3.1.1)
Convention: the source's twist of an annulus has a linear function of the radius; here the function is smooth and constant near both boundary circles, so that the twist is a diffeomorphism of the plane. -/
structure TwistProfile where
  /-- The fraction of the angle by which the circle of the given radius is turned. -/
  toFun : ℝ → ℝ
  /-- The radius of a disc that is turned by the full angle. -/
  inner : ℝ
  /-- The radius of a disc outside of which no point moves. -/
  outer : ℝ
  /-- The inner disc has a positive radius. -/
  inner_pos : 0 < inner
  /-- The angle depends smoothly on the distance. -/
  contDiff : ContDiff ℝ ∞ toFun
  /-- The inner disc is turned by the full angle. -/
  eq_one : ∀ t ≤ inner, toFun t = 1
  /-- Outside the outer disc no point moves. -/
  eq_zero : ∀ t, outer ≤ t → toFun t = 0

namespace TwistProfile

instance : CoeFun TwistProfile fun _ => ℝ → ℝ := ⟨toFun⟩

/-- The angle of a twist depends smoothly on the point, also at the centre. -/
theorem contDiff_norm_sub (ρ : TwistProfile) (c : ℂ) : ContDiff ℝ ∞ fun z : ℂ => ρ ‖z - c‖ := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z = c
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds z ρ.inner_pos] with w hw
    rw [Metric.mem_ball, hz, dist_eq_norm] at hw
    exact ρ.eq_one _ hw.le
  · exact ρ.contDiff.contDiffAt.comp z
      ((contDiffAt_norm ℝ (sub_ne_zero.2 hz)).comp z (contDiff_id.sub contDiff_const).contDiffAt)

/-- The rotation of the circles about `c` in which the circle of radius `t` turns counterclockwise
by the angle `a * ρ t`. -/
noncomputable def rotate (ρ : TwistProfile) (c : ℂ) (a : ℝ) (z : ℂ) : ℂ :=
  c + Complex.exp ((a * ρ ‖z - c‖ : ℝ) * Complex.I) * (z - c)

theorem norm_rotate_sub (ρ : TwistProfile) (c : ℂ) (a : ℝ) (z : ℂ) :
    ‖ρ.rotate c a z - c‖ = ‖z - c‖ := by
  rw [rotate, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem rotate_rotate (ρ : TwistProfile) (c : ℂ) (a b : ℝ) (z : ℂ) :
    ρ.rotate c a (ρ.rotate c b z) = ρ.rotate c (a + b) z := by
  have h := ρ.norm_rotate_sub c b z
  rw [rotate, h, rotate, add_sub_cancel_left, rotate, ← mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf

theorem rotate_zero (ρ : TwistProfile) (c z : ℂ) : ρ.rotate c 0 z = z := by
  simp [rotate]

theorem contDiff_rotate (ρ : TwistProfile) (c : ℂ) (a : ℝ) : ContDiff ℝ ∞ (ρ.rotate c a) :=
  contDiff_const.add (((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul (ρ.contDiff_norm_sub c))).mul contDiff_const).cexp.mul
      (contDiff_id.sub contDiff_const))

end TwistProfile

/-- The `k`-th power of the **half twist** about the point `c` of the plane, as a diffeomorphism of
the plane.  The disc about `c` with the inner radius of the profile `ρ` is turned counterclockwise
by `k` half turns, the points outside the disc with the outer radius stay in place, and in between
the circle of radius `t` about `c` is turned by the angle `k * π * ρ t`.  A half twist that is only
a homeomorphism is `Published3.planeHalfTwist`.

See more: khovanov-seidel-quivers-floer-cohomology p.21
See more: bigelow-burau-representation-not p.3
Convention: the half twist itself, `k = 1`, is counterclockwise; the sources take it along any arc and up to isotopy, here the arc is a diameter of a round disc about `c`, and the angles between the two discs are given by the profile `ρ`. -/
noncomputable def smoothHalfTwist (ρ : TwistProfile) (c : ℂ) (k : ℤ) : ℂ ≃ₘ[ℝ] ℂ where
  toFun := ρ.rotate c (k * Real.pi)
  invFun := ρ.rotate c (-(k * Real.pi))
  left_inv z := by rw [ρ.rotate_rotate, neg_add_cancel, ρ.rotate_zero]
  right_inv z := by rw [ρ.rotate_rotate, add_neg_cancel, ρ.rotate_zero]
  contMDiff_toFun := (ρ.contDiff_rotate c _).contMDiff
  contMDiff_invFun := (ρ.contDiff_rotate c _).contMDiff

end Published3
