/-
Tests for the curvature tensor and the sectional curvature in coordinates.
-/
import Canon.Riemannian.Curvature
import Canon.Riemannian.Witnesses

/-!
# Tests for the curvature tensor and the sectional curvature

General properties, on any real normed space:

* a constant metric is flat; multiplying the metric by a constant `c ≠ 0` divides the sectional
  curvatures by `c`; the sectional curvature is `0` on proportional vectors;
* the curvature tensor `R(u, v) w` is antisymmetric in `u`, `v`, satisfies the first Bianchi
  identity, vanishes for a constant metric and is unchanged when the metric is multiplied by a
  constant.

The metrics `dr² + f(r)² dμ² + h(r)² dλ²` of Purcell, Lemma 13.8 (`Riemannian.IsWarped`):

* their curvature tensor, which for hyperbolic space (`f = h = eʳ`) is
  `R(u, v) w = g(u, w) v - g(v, w) u`;
* their sectional curvatures: `-f''/f`, `-h''/h` and `-f'h'/(fh)` on the coordinate planes, and a
  convex combination of these on every plane; they depend only on the plane;
* hyperbolic space (`f = a eʳ`, `h = b eʳ`, or `f = a sinh r`, `h = b cosh r`) has curvature `-1`,
  the round sphere (`f = sin r`, `h = cos r`) has curvature `1`, flat space in cylindrical
  coordinates (`f = r`, `h = 1`) has curvature `0`, and the product of the hyperbolic plane and
  a line (`f = eʳ`, `h = 1`) has curvature `-1` on one coordinate plane and `0` on two others.
-/

namespace Riemannian

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {y : E}

/-- The curvature tensor of a constant metric vanishes. -/
theorem curvature_const (B : E →L[ℝ] E →L[ℝ] ℝ) (y u v w : E) :
    curvature (fun _ => B) y u v w = 0 :=
  Constant.curvature_eq_zero B y u v w

/-- The curvature tensor is antisymmetric in its first two arguments: `R(u, v) = -R(v, u)`. -/
theorem curvature_antisymm (g : E → E →L[ℝ] E →L[ℝ] ℝ) (y u v w : E) :
    curvature g y u v w = -curvature g y v u w := by
  unfold curvature
  abel

/-- The first Bianchi identity `R(u, v) w + R(v, w) u + R(w, u) v = 0`, for a family of symmetric
bilinear forms. -/
theorem curvature_bianchi (hg : ∀ z u v, g z u v = g z v u) (y u v w : E) :
    curvature g y u v w + curvature g y v w u + curvature g y w u v = 0 := by
  have hs : ∀ a b : E, (fun z => christoffel g z a b) = fun z => christoffel g z b a :=
    fun a b => funext fun z => LeviCivita.christoffel_symm hg z a b
  unfold curvature
  rw [hs w v, hs u w, hs v u, LeviCivita.christoffel_symm hg y w v,
    LeviCivita.christoffel_symm hg y u w, LeviCivita.christoffel_symm hg y v u]
  abel

/-- Multiplying the metric by a constant `c ≠ 0` does not change the curvature tensor. -/
theorem curvature_const_smul {c : ℝ} (hc : c ≠ 0) (g : E → E →L[ℝ] E →L[ℝ] ℝ) (y u v w : E) :
    curvature (fun z => c • g z) y u v w = curvature g y u v w :=
  LeviCivita.curvature_const_smul hc g y u v w

/-- A constant metric is flat. -/
theorem sectionalCurvature_const (B : E →L[ℝ] E →L[ℝ] ℝ) (y u v : E) :
    sectionalCurvature (fun _ => B) y u v = 0 :=
  Constant.sectionalCurvature_eq_zero B y u v

/-- Multiplying the metric by a constant `c ≠ 0` multiplies all sectional curvatures by `c⁻¹`. -/
theorem sectionalCurvature_const_smul {c : ℝ} (hc : c ≠ 0) (g : E → E →L[ℝ] E →L[ℝ] ℝ)
    (y u v : E) :
    sectionalCurvature (fun z => c • g z) y u v = c⁻¹ * sectionalCurvature g y u v :=
  LeviCivita.sectionalCurvature_const_smul hc g y u v

/-- The sectional curvature takes the value `0` on a pair of proportional vectors, which span no
plane. -/
theorem sectionalCurvature_smul_right (g : E → E →L[ℝ] E →L[ℝ] ℝ) (y u : E) (c : ℝ) :
    sectionalCurvature g y u (c • u) = 0 :=
  LeviCivita.sectionalCurvature_smul_right g y u c

end General

section Warped

variable {f h : ℝ → ℝ}
  {g : EuclideanSpace ℝ (Fin 3) →
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}

/-- The curvature tensor of the metric `dr² + f(r)² dμ² + h(r)² dλ²` at a point `y` where `f` and
`h` are twice continuously differentiable and do not vanish: the number `g(R(u, v) w, t)`. -/
theorem curvature_warped (hg : IsWarped f h g) {y : EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiffAt ℝ 2 f (y 0)) (hh : ContDiffAt ℝ 2 h (y 0)) (hf0 : f (y 0) ≠ 0)
    (hh0 : h (y 0) ≠ 0) (u v w t : EuclideanSpace ℝ (Fin 3)) :
    g y (curvature g y u v w) t =
      -(deriv (deriv f) (y 0) * f (y 0) * ((u 0 * v 1 - u 1 * v 0) * (t 0 * w 1 - t 1 * w 0))
        + deriv (deriv h) (y 0) * h (y 0) * ((u 0 * v 2 - u 2 * v 0) * (t 0 * w 2 - t 2 * w 0))
        + deriv f (y 0) * deriv h (y 0) * f (y 0) * h (y 0)
          * ((u 1 * v 2 - u 2 * v 1) * (t 1 * w 2 - t 2 * w 1))) := by
  rw [hg.eq]
  exact Warped.curvature_apply hf hh hf0 hh0 u v w t

/-- The curvature tensor of hyperbolic space, the metric `dr² + e^{2r} (dμ² + dλ²)`, paired with
a fourth vector: `g(R(u, v) w, t) = g(u, w) g(v, t) - g(v, w) g(u, t)`. -/
theorem curvature_hyperbolic_apply (hg : IsWarped Real.exp Real.exp g)
    (y u v w t : EuclideanSpace ℝ (Fin 3)) :
    g y (curvature g y u v w) t = g y u w * g y v t - g y v w * g y u t := by
  rw [curvature_warped hg Real.contDiff_exp.contDiffAt Real.contDiff_exp.contDiffAt
    (Real.exp_ne_zero _) (Real.exp_ne_zero _), hg, hg, hg, hg]
  simp only [Real.deriv_exp]
  ring

/-- Hyperbolic space has constant curvature `-1`: the curvature tensor of the metric
`dr² + e^{2r} (dμ² + dλ²)` is `R(u, v) w = g(u, w) v - g(v, w) u`. -/
theorem curvature_hyperbolic (hg : IsWarped Real.exp Real.exp g)
    (y u v w : EuclideanSpace ℝ (Fin 3)) :
    curvature g y u v w = g y u w • v - g y v w • u := by
  rw [← sub_eq_zero]
  set d := curvature g y u v w - (g y u w • v - g y v w • u) with hd
  have h0 : g y d d = 0 := by
    have key : ∀ t, g y d t = 0 := by
      intro t
      have h1 : g y d t =
          g y (curvature g y u v w) t - (g y u w * g y v t - g y v w * g y u t) := by
        simp [hd]
      rw [h1, curvature_hyperbolic_apply hg]
      ring
    exact key d
  rw [hg] at h0
  have e := Real.exp_pos (y 0)
  have h1 : d 0 = 0 := by
    nlinarith [sq_nonneg (d 0), sq_nonneg (Real.exp (y 0) * d 1), sq_nonneg (Real.exp (y 0) * d 2)]
  have h2 : Real.exp (y 0) * d 1 = 0 := by
    nlinarith [sq_nonneg (d 0), sq_nonneg (Real.exp (y 0) * d 1), sq_nonneg (Real.exp (y 0) * d 2)]
  have h3 : Real.exp (y 0) * d 2 = 0 := by
    nlinarith [sq_nonneg (d 0), sq_nonneg (Real.exp (y 0) * d 1), sq_nonneg (Real.exp (y 0) * d 2)]
  ext i
  fin_cases i
  · exact h1
  · exact (mul_eq_zero.1 h2).resolve_left e.ne'
  · exact (mul_eq_zero.1 h3).resolve_left e.ne'

/-- The sectional curvature of the metric `dr² + f(r)² dμ² + h(r)² dλ²` at the point `(r, s, t)`,
where `f` and `h` are twice continuously differentiable and do not vanish, on the pair of
vectors `(a, b, c)`, `(a', b', c')`: the quotient of
`-(f'' f (a b' - b a')² + h'' h (a c' - c a')² + f' h' f h (b c' - c b')²)` by
`f² (a b' - b a')² + h² (a c' - c a')² + f² h² (b c' - c b')²`. -/
theorem sectionalCurvature_warped (hg : IsWarped f h g) {r : ℝ} (hf : ContDiffAt ℝ 2 f r)
    (hh : ContDiffAt ℝ 2 h r) (hf0 : f r ≠ 0) (hh0 : h r ≠ 0) (s t a b c a' b' c' : ℝ) :
    sectionalCurvature g !₂[r, s, t] !₂[a, b, c] !₂[a', b', c'] =
      -(deriv (deriv f) r * f r * (a * b' - b * a') ^ 2
          + deriv (deriv h) r * h r * (a * c' - c * a') ^ 2
          + deriv f r * deriv h r * f r * h r * (b * c' - c * b') ^ 2)
        / (f r ^ 2 * (a * b' - b * a') ^ 2 + h r ^ 2 * (a * c' - c * a') ^ 2
          + f r ^ 2 * h r ^ 2 * (b * c' - c * b') ^ 2) := by
  rw [hg.eq, Warped.sectionalCurvature_eq (y := !₂[r, s, t]) hf hh hf0 hh0]
  simp

/-- The sectional curvature `K_{12} = -f''/f` of the source, on the plane of `∂_r` and `∂_μ`. -/
theorem sectionalCurvature_warped_dr_dmu (hg : IsWarped f h g) {r : ℝ}
    (hf : ContDiffAt ℝ 2 f r) (hh : ContDiffAt ℝ 2 h r) (hf0 : f r ≠ 0) (hh0 : h r ≠ 0)
    (s t : ℝ) :
    sectionalCurvature g !₂[r, s, t] !₂[1, 0, 0] !₂[0, 1, 0] = -deriv (deriv f) r / f r := by
  rw [sectionalCurvature_warped hg hf hh hf0 hh0]
  simp
  field_simp

/-- The sectional curvature `K_{13} = -h''/h` of the source, on the plane of `∂_r` and `∂_λ`. -/
theorem sectionalCurvature_warped_dr_dlambda (hg : IsWarped f h g) {r : ℝ}
    (hf : ContDiffAt ℝ 2 f r) (hh : ContDiffAt ℝ 2 h r) (hf0 : f r ≠ 0) (hh0 : h r ≠ 0)
    (s t : ℝ) :
    sectionalCurvature g !₂[r, s, t] !₂[1, 0, 0] !₂[0, 0, 1] = -deriv (deriv h) r / h r := by
  rw [sectionalCurvature_warped hg hf hh hf0 hh0]
  simp
  field_simp

/-- The sectional curvature `K_{23} = -f'h'/(fh)` of the source, on the plane of `∂_μ` and
`∂_λ`. -/
theorem sectionalCurvature_warped_dmu_dlambda (hg : IsWarped f h g) {r : ℝ}
    (hf : ContDiffAt ℝ 2 f r) (hh : ContDiffAt ℝ 2 h r) (hf0 : f r ≠ 0) (hh0 : h r ≠ 0)
    (s t : ℝ) :
    sectionalCurvature g !₂[r, s, t] !₂[0, 1, 0] !₂[0, 0, 1] =
      -(deriv f r * deriv h r) / (f r * h r) := by
  rw [sectionalCurvature_warped hg hf hh hf0 hh0]
  simp
  field_simp

/-- Purcell, Lemma 13.8: every sectional curvature of the metric `dr² + f(r)² dμ² + h(r)² dλ²`
is a convex combination of `-f''/f`, `-h''/h` and `-f'h'/(fh)`. -/
theorem sectionalCurvature_warped_convex (hg : IsWarped f h g) {r : ℝ}
    (hf : ContDiffAt ℝ 2 f r) (hh : ContDiffAt ℝ 2 h r) (hf0 : f r ≠ 0) (hh0 : h r ≠ 0)
    (s t : ℝ) {u v : EuclideanSpace ℝ (Fin 3)} (huv : LinearIndependent ℝ ![u, v]) :
    ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
      sectionalCurvature g !₂[r, s, t] u v =
        α * (-deriv (deriv f) r / f r) + β * (-deriv (deriv h) r / h r)
          + γ * (-(deriv f r * deriv h r) / (f r * h r)) := by
  rw [hg.eq]
  exact Warped.sectionalCurvature_convex (y := !₂[r, s, t]) hf hh hf0 hh0 huv

/-- Every sectional curvature of the metric `dr² + f(r)² dμ² + h(r)² dλ²` is a convex combination
of its three sectional curvatures on the coordinate planes. -/
theorem sectionalCurvature_warped_convex_coordinate (hg : IsWarped f h g) {r : ℝ}
    (hf : ContDiffAt ℝ 2 f r) (hh : ContDiffAt ℝ 2 h r) (hf0 : f r ≠ 0) (hh0 : h r ≠ 0)
    (s t : ℝ) {u v : EuclideanSpace ℝ (Fin 3)} (huv : LinearIndependent ℝ ![u, v]) :
    ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
      sectionalCurvature g !₂[r, s, t] u v =
        α * sectionalCurvature g !₂[r, s, t] !₂[1, 0, 0] !₂[0, 1, 0]
          + β * sectionalCurvature g !₂[r, s, t] !₂[1, 0, 0] !₂[0, 0, 1]
          + γ * sectionalCurvature g !₂[r, s, t] !₂[0, 1, 0] !₂[0, 0, 1] := by
  rw [sectionalCurvature_warped_dr_dmu hg hf hh hf0 hh0,
    sectionalCurvature_warped_dr_dlambda hg hf hh hf0 hh0,
    sectionalCurvature_warped_dmu_dlambda hg hf hh hf0 hh0]
  exact sectionalCurvature_warped_convex hg hf hh hf0 hh0 s t huv

/-- The sectional curvature of a warped metric depends only on the plane: it is the same on
`(a u + b v, c u + d v)` as on `(u, v)` when `a d - b c ≠ 0`. -/
theorem sectionalCurvature_warped_plane (hg : IsWarped f h g) {r : ℝ}
    (hf : ContDiffAt ℝ 2 f r) (hh : ContDiffAt ℝ 2 h r) (hf0 : f r ≠ 0) (hh0 : h r ≠ 0)
    (s t : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) {a b c d : ℝ} (hdet : a * d - b * c ≠ 0) :
    sectionalCurvature g !₂[r, s, t] (a • u + b • v) (c • u + d • v) =
      sectionalCurvature g !₂[r, s, t] u v := by
  rw [hg.eq]
  exact Warped.sectionalCurvature_plane (y := !₂[r, s, t]) hf hh hf0 hh0 u v hdet

/-- Hyperbolic space exists: the metric `dr² + e^{2r} (dμ² + dλ²)` on three-space has sectional
curvature `-1` on every pair of linearly independent vectors at every point. -/
theorem sectionalCurvature_hyperbolic :
    ∃ g : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
      IsWarped Real.exp Real.exp g ∧
        ∀ y u v, LinearIndependent ℝ ![u, v] → sectionalCurvature g y u v = -1 :=
  ⟨warpedMetric Real.exp Real.exp, isWarped_warpedMetric _ _,
    fun y _ _ huv => Warped.sectionalCurvature_exp y huv⟩

/-- The metric with `f = a eʳ` and `h = b eʳ`, which is hyperbolic near the boundary torus in
the source, has all sectional curvatures equal to `-1`. -/
theorem sectionalCurvature_warped_exp {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hg : IsWarped (fun r => a * Real.exp r) (fun r => b * Real.exp r) g)
    (y : EuclideanSpace ℝ (Fin 3)) {u v : EuclideanSpace ℝ (Fin 3)}
    (huv : LinearIndependent ℝ ![u, v]) :
    sectionalCurvature g y u v = -1 := by
  rw [hg.eq]
  exact Warped.sectionalCurvature_const_mul_exp ha hb y huv

/-- The metric with `f = a sinh r` and `h = b cosh r`, hyperbolic space in cylindrical
coordinates around a geodesic, has all sectional curvatures equal to `-1` off the axis `r = 0`. -/
theorem sectionalCurvature_warped_sinh_cosh {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hg : IsWarped (fun r => a * Real.sinh r) (fun r => b * Real.cosh r) g)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y 0 ≠ 0) {u v : EuclideanSpace ℝ (Fin 3)}
    (huv : LinearIndependent ℝ ![u, v]) :
    sectionalCurvature g y u v = -1 := by
  rw [hg.eq]
  exact Warped.sectionalCurvature_sinh_cosh ha hb hy huv

/-- The metric with `f = sin r` and `h = cos r`, the round three-sphere in Hopf coordinates, has
all sectional curvatures equal to `1`. -/
theorem sectionalCurvature_warped_sin_cos (hg : IsWarped Real.sin Real.cos g)
    {y : EuclideanSpace ℝ (Fin 3)} (hs : Real.sin (y 0) ≠ 0) (hc : Real.cos (y 0) ≠ 0)
    {u v : EuclideanSpace ℝ (Fin 3)} (huv : LinearIndependent ℝ ![u, v]) :
    sectionalCurvature g y u v = 1 := by
  rw [hg.eq]
  exact Warped.sectionalCurvature_sin_cos hs hc huv

/-- The metric with `f = r` and `h = 1`, flat space in cylindrical coordinates, has all sectional
curvatures equal to `0` off the axis `r = 0`. -/
theorem sectionalCurvature_warped_cylindrical (hg : IsWarped (fun r => r) (fun _ => 1) g)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y 0 ≠ 0) {u v : EuclideanSpace ℝ (Fin 3)}
    (huv : LinearIndependent ℝ ![u, v]) :
    sectionalCurvature g y u v = 0 := by
  rw [hg.eq]
  exact Warped.sectionalCurvature_id_one hy huv

/-- Flat space in cylindrical coordinates, at the point `(1, 0, 0)` on the plane of `∂_r` and
`∂_μ`: here the derivatives of the Christoffel symbols and their products cancel. -/
theorem sectionalCurvature_cylindrical_dr_dmu (hg : IsWarped (fun r => r) (fun _ => 1) g) :
    sectionalCurvature g !₂[1, 0, 0] !₂[1, 0, 0] !₂[0, 1, 0] = 0 := by
  rw [sectionalCurvature_warped (r := 1) hg contDiffAt_id contDiffAt_const one_ne_zero one_ne_zero]
  simp

/-- The curvature of hyperbolic space on a pair of vectors that is not orthonormal: at the origin,
on `u = ∂_r + 2 ∂_μ` and `v = ∂_μ`, where `g(u, u) = 5`, `g(v, v) = 1` and `g(u, v) = 2`. -/
theorem sectionalCurvature_hyperbolic_oblique (hg : IsWarped Real.exp Real.exp g) :
    sectionalCurvature g !₂[0, 0, 0] !₂[1, 2, 0] !₂[0, 1, 0] = -1 := by
  rw [sectionalCurvature_warped hg Real.contDiff_exp.contDiffAt Real.contDiff_exp.contDiffAt
    (Real.exp_ne_zero _) (Real.exp_ne_zero _)]
  simp

/-- The product metric `dr² + e^{2r} dμ² + dλ²` of the hyperbolic plane and a line has curvature
`-1` on the plane of `∂_r` and `∂_μ`. -/
theorem sectionalCurvature_product_dr_dmu (hg : IsWarped Real.exp (fun _ => 1) g) (r s t : ℝ) :
    sectionalCurvature g !₂[r, s, t] !₂[1, 0, 0] !₂[0, 1, 0] = -1 := by
  rw [sectionalCurvature_warped_dr_dmu hg Real.contDiff_exp.contDiffAt contDiffAt_const
    (Real.exp_ne_zero _) one_ne_zero]
  simp

/-- The product metric `dr² + e^{2r} dμ² + dλ²` has curvature `0` on the plane of `∂_r` and
`∂_λ`: its sectional curvature is not constant. -/
theorem sectionalCurvature_product_dr_dlambda (hg : IsWarped Real.exp (fun _ => 1) g)
    (r s t : ℝ) :
    sectionalCurvature g !₂[r, s, t] !₂[1, 0, 0] !₂[0, 0, 1] = 0 := by
  rw [sectionalCurvature_warped_dr_dlambda hg Real.contDiff_exp.contDiffAt contDiffAt_const
    (Real.exp_ne_zero _) one_ne_zero]
  simp

end Warped

end Riemannian
