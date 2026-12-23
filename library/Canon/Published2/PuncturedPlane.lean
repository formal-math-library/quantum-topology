/-
Loops around the punctures of a punctured plane.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Affine

/-!
# Loops around the punctures of a punctured plane

Let `V` be a set of points of the complex plane, the punctures.  A meridian of a puncture `c` runs
from the base point along an arc to a small circle about `c`, once counterclockwise round this
circle, and back along the arc.  If the punctures lie on the real axis and the base point lies
below it, there is one meridian of every puncture up to homotopy whose arc stays below the axis.
The classes of these meridians are the standard generators of the fundamental group, which is free
on them if there are finitely many punctures.

## Main definitions

* `Published2.PuncturedPlane.meridian a h`: the meridian of the puncture `c` along the arc `a`.
* `Published2.PuncturedPlane.standardGenerator hV hb hρ h`: the standard generator of `c`.
-/

namespace Published2.PuncturedPlane

open Complex Metric

variable {V : Set ℂ}

/-- A point of a disc that meets `V` only in its centre is no puncture unless it is the centre. -/
theorem notMem_of_dist_le {c z : ℂ} {ρ : ℝ} (h : closedBall c ρ ∩ V = {c}) (hz : dist z c ≤ ρ)
    (hne : z ≠ c) : z ∉ V := fun hzV =>
  hne (Set.mem_singleton_iff.1 (h ▸ ⟨mem_closedBall.2 hz, hzV⟩))

/-- The **meridian** of the puncture `c` along the arc `a`.  The arc lies in the plane without the
set `V` of punctures, and leads from the base point `b` to a point `e` such that the closed disc
about `c` with `e` on its boundary contains no puncture but `c`.  The meridian runs along `a` to
`e`, once counterclockwise round the boundary of the disc, and back along `a` to `b`.

See more: rudolph-algebraic-functions-closed p.10 -/
noncomputable def meridian {b e : ↥Vᶜ} (a : Path b e) {c : ℂ}
    (h : closedBall c (dist (e : ℂ) c) ∩ V = {c}) : Path b b :=
  (a.trans {
    toFun := fun t => ⟨c + exp (2 * Real.pi * t * I) * (e - c), by
      have hn : ‖exp (2 * Real.pi * t * I)‖ = 1 := by
        simpa using norm_exp_ofReal_mul_I (2 * Real.pi * t)
      refine notMem_of_dist_le h ?_ fun h0 => ?_
      · rw [dist_eq, add_sub_cancel_left, norm_mul, hn, one_mul, dist_eq]
      · have hc : c ∈ V := (h.symm ▸ Set.mem_singleton c : c ∈ closedBall c _ ∩ V).2
        rw [add_eq_left, mul_eq_zero, or_iff_right (exp_ne_zero _), sub_eq_zero] at h0
        exact e.2 (h0 ▸ hc)⟩
    continuous_toFun := by fun_prop
    source' := Subtype.ext (by simp)
    target' := Subtype.ext (by simp [exp_two_pi_mul_I]) }).trans a.symm

/-- The **standard generator** of the fundamental group of a punctured plane that belongs to the
puncture `c`.  The punctures are the points of a set `V` on the real axis, and the base point `b`
lies below the axis.  The generator is the class of the meridian of `c` whose arc is the straight
segment from `b` to the point `c - ρ i` below `c`: the loop goes up from the base point, travels
once counterclockwise about `c` on the circle of radius `ρ`, and comes back the same way.  The
closed disc of radius `ρ` about `c` has to contain no other puncture; apart from that the radius
does not matter.

See more: birman-brendle-braids-survey p.52
Convention: the plane takes the place of the disc, the punctures lie on the real axis and the base point below it, so that the loops reach the punctures from below. -/
noncomputable def standardGenerator (hV : ∀ v ∈ V, v.im = 0) {b : ↥Vᶜ} (hb : (b : ℂ).im < 0)
    {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (h : closedBall c ρ ∩ V = {c}) : FundamentalGroup ↥Vᶜ b :=
  have hc : c.im = 0 := hV c (h.symm ▸ Set.mem_singleton c : c ∈ closedBall c ρ ∩ V).2
  have he : (c - ρ * I).im < 0 := by simpa [hc] using hρ
  .fromPath (.mk (meridian (e := ⟨c - ρ * I, fun hv => he.ne (hV _ hv)⟩) {
    toFun := fun t => ⟨AffineMap.lineMap (b : ℂ) (c - ρ * I) (t : ℝ), fun hv =>
      (convex_halfSpace_im_lt 0 |>.lineMap_mem hb he t.2).ne (hV _ hv)⟩
    continuous_toFun := by fun_prop
    source' := Subtype.ext (by simp)
    target' := Subtype.ext (by simp) }
    (by rwa [dist_eq, sub_sub_cancel_left, norm_neg, norm_mul, norm_I, mul_one, norm_real,
      Real.norm_of_nonneg hρ.le])))

end Published2.PuncturedPlane
