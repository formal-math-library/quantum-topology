/-
The meridians of the holes of a plane region.
-/
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Meridians of holes

The fundamental group of a disc with `n` punctures, or with `n` round holes, is free on the classes
of `n` loops: each goes from the base point to a hole, once around it and back on the same way.

## Main definitions

* `Published3.SurroundsHole X c r`: the circle of radius `r` about `c` surrounds one hole of `X`.
* `Published3.holeMeridian h γ`: the meridian of the hole along the path `γ`.
-/

noncomputable section

namespace Published3

variable {X : Set ℂ} {c : ℂ} {r : ℝ}

/-- The circle of radius `r` about `c` lies in the plane region `X` and surrounds exactly one hole
of the region: the points of its disc that are missing from `X` form a connected set, which is not
empty. The hole may be a point, a puncture. -/
def SurroundsHole (X : Set ℂ) (c : ℂ) (r : ℝ) : Prop :=
  Metric.sphere c r ⊆ X ∧ IsConnected (Metric.closedBall c r \ X)

/-- The radius is positive, because the disc contains a hole. -/
theorem SurroundsHole.radius_pos (h : SurroundsHole X c r) : 0 < r := by
  obtain ⟨x, hx, hxX⟩ := h.2.nonempty
  refine (dist_nonneg.trans (Metric.mem_closedBall.1 hx)).lt_of_ne fun h0 => hxX (h.1 ?_)
  refine le_antisymm (Metric.mem_closedBall.1 hx) ?_
  rw [← h0]
  exact dist_nonneg

/-- The circle of radius `r` about `c`, run through once in the counterclockwise direction from its
point `p`. -/
def circleLoop (h : SurroundsHole X c r) (p : X) (hp : dist (p : ℂ) c = r) : Path p p where
  toFun t := ⟨c + Complex.exp (2 * Real.pi * t * Complex.I) * (p - c), h.1 (by
    have h : (2 * Real.pi * t * Complex.I : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
      push_cast
      rfl
    rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_mul, h, Complex.norm_exp_ofReal_mul_I,
      one_mul, ← Complex.dist_eq, hp])⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

/-- The **meridian** of a hole of the region `X` along the path `γ`, an element of the fundamental
group at the base point `b`: the class of the loop that runs along `γ` from `b` to a point of a
circle around the hole, once around this circle in the counterclockwise direction, and back along
`γ`.

See more: rolfsen-tutorial-braid-groups p.14
Convention: the direction is counterclockwise; the hole need not be a point, as it is in the source. -/
def holeMeridian (h : SurroundsHole X c r) {b p : X} (γ : Path b p) (hp : dist (p : ℂ) c = r) :
    FundamentalGroup X b :=
  FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk ((γ.trans (circleLoop h p hp)).trans γ.symm))

end Published3
