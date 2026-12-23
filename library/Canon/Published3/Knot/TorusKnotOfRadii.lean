/-
Torus knots on the tori of the 3-sphere with given radii.
-/
import Canon.Knot.Sphere
import Canon.Lemmas.Knot.TorusLines

/-!
# Torus knots of given radii

The points of the unit sphere of `ℂ²` with `|x| = a` and `|y| = b`, for positive `a` and `b` with
`a² + b² = 1`, form an unknotted torus.  On it the curve `θ ↦ (a e^{isθ}, b e^{irθ})` is a torus
knot for coprime integers `r` and `s`; it is the intersection of the plane curve
`b^s x^r = a^r y^s` with the sphere.

## Main definitions

* `Published3.torusKnotOfRadii r s`: this torus knot, as a link of the 3-sphere.
-/

open scoped Manifold

noncomputable section

namespace Published3

/-- The **torus knot** of type `(r, s)`, for coprime integers `r` and `s`, on the torus
`|x| = a`, `|y| = b` of the unit sphere of `ℂ²`, for positive `a` and `b` with `a² + b² = 1`: the
closed curve `θ ↦ (a e^{isθ}, b e^{irθ})`.  A point `(x, y)` of `ℂ²` is the point
`(Re x, Im x, Re y, Im y)` of `ℝ⁴`.

See more: dsv-large-n-duality p.34
Convention: the sphere is the unit sphere, and `r`, `s` are any coprime integers; the source has positive integers, and its radii are `a = α b₁^s` and `b = b₁^r`, on a sphere of any radius. -/
def torusKnotOfRadii (r s : ℤ) (h : IsCoprime r s) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hab : a ^ 2 + b ^ 2 = 1) :
    Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
  Knot.Link.ofSphereCurve (fun _ θ => Knot.torusPoint a b (s * θ) (r * θ))
    (fun _ => Knot.torusPoint.contDiff contDiff_const contDiff_const (by fun_prop) (by fun_prop))
    (fun _ _ => Knot.torusPoint.mem_sphere _ _ hab)
    (fun _ => by simpa using Knot.torusPoint.periodic_affine a b s r 0 0)
    (fun _ θ => by
      have hrs : (s : ℝ) ≠ 0 ∨ (r : ℝ) ≠ 0 := by
        rw [Int.cast_ne_zero, Int.cast_ne_zero]
        exact h.symm.ne_zero_or_ne_zero
      simpa using Knot.torusPoint.deriv_affine_ne_zero ha.ne' hb.ne' hrs 0 0 θ)
    (fun i j θ φ hθ => ⟨Subsingleton.elim i j, by
      obtain ⟨h₁, h₂⟩ := Knot.torusPoint.eq_iff.1 hθ
      refine Knot.exists_int_mul_two_pi_of_isCoprime h.symm ?_ ?_
      · simpa only [mul_sub] using h₁.resolve_left ha.ne'
      · simpa only [mul_sub] using h₂.resolve_left hb.ne'⟩)

end Published3
