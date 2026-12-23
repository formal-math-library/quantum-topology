import Canon.Lemmas.Links.Hyperbolic.Busemann
import Canon.Published.Hyperbolic.Busemann

/-!
# Tests for Busemann functions, horospheres and horoballs

The limit that defines a Busemann function exists and is computed in coordinates; along a ray that
ends in the point at infinity the function decreases with speed one. In the upper half-space model
the horospheres at `∞` are the horizontal planes, and those at a point of the bounding plane are the
Euclidean spheres that touch it there.
-/

noncomputable section

open Filter Hyperbolic Topology

namespace Published.Hyperbolic

namespace BusemannSanity

variable {n : ℕ}

/-- The difference of the distances converges to the Busemann function. -/
theorem tendsto_dist_sub_dist_busemann (p : OnePoint (EuclideanSpace ℝ (Fin n)))
    (o x : HalfSpaceModel n) :
    Tendsto (fun y => dist x y - dist o y) (nhdsAtInfinity p) (𝓝 (busemann p o x)) :=
  tendsto_busemann p o x

/-- The limit of `cosh d(x, y) / cosh d(o, y)` is the exponential of the Busemann function. -/
theorem tendsto_cosh_busemann (p : OnePoint (EuclideanSpace ℝ (Fin n))) (o x : HalfSpaceModel n) :
    Tendsto (fun y => Real.cosh (dist x y) / Real.cosh (dist o y)) (nhdsAtInfinity p)
      (𝓝 (Real.exp (busemann p o x))) := by
  rw [exp_busemann]
  exact tendsto_cosh_div_cosh p x o

/-- At the point `∞` the Busemann function is the difference of the logarithms of the heights. -/
theorem busemann_infty (o x : HalfSpaceModel n) :
    busemann OnePoint.infty o x = Real.log o.height - Real.log x.height := by
  have ho : 0 < o.height := o.2
  have hx : 0 < x.height := x.2
  rw [busemann_eq_log, ← Real.log_div ho.ne' hx.ne']
  congr 1
  change x.height⁻¹ / o.height⁻¹ = _
  field_simp

/-- At a point `a` of the bounding plane and for the normalisation at `(a, 1)` the Busemann function
has the value `log r` at `(a, r)`. -/
theorem busemann_coe (a : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    busemann (a : OnePoint (EuclideanSpace ℝ (Fin n))) (point a 1 one_pos) (point a r hr) =
      Real.log r := by
  rw [busemann_eq_log, horoLevel_coe_point, horoLevel_coe_point, sub_self, norm_zero]
  congr 1
  field_simp
  ring

/-- The change of the normalisation. -/
theorem busemann_add (p : OnePoint (EuclideanSpace ℝ (Fin n))) (o x y : HalfSpaceModel n) :
    busemann p o x + busemann p x y = busemann p o y := by
  have ho := horoLevel_pos p o
  have hx := horoLevel_pos p x
  refine Real.exp_injective ?_
  rw [Real.exp_add, exp_busemann, exp_busemann, exp_busemann]
  field_simp

/-- The values at two points differ at most by their distance. -/
theorem abs_busemann_sub_le (p : OnePoint (EuclideanSpace ℝ (Fin n))) (o x y : HalfSpaceModel n) :
    |busemann p o x - busemann p o y| ≤ dist x y := by
  refine le_of_tendsto ((tendsto_busemann p o x).sub (tendsto_busemann p o y)).abs
    (Eventually.of_forall fun z => ?_)
  rw [sub_sub_sub_cancel_right]
  exact abs_dist_sub_le x y z

/-- The Busemann function of the endpoint of a ray, normalised at the origin of the ray, is the
limit of `d(x, y) - t` for the point `y` of the ray at the time `t`, and it is `-t` at this
point. -/
theorem busemann_ray {f : ℝ → HalfSpaceModel n} {p : OnePoint (EuclideanSpace ℝ (Fin n))}
    (hf : ∀ s t, 0 ≤ s → 0 ≤ t → dist (f s) (f t) = |s - t|)
    (hp : Tendsto f atTop (nhdsAtInfinity p)) :
    (∀ x, Tendsto (fun t => dist x (f t) - t) atTop (𝓝 (busemann p (f 0) x))) ∧
      ∀ t, 0 ≤ t → busemann p (f 0) (f t) = -t := by
  have h : ∀ x, Tendsto (fun t => dist x (f t) - t) atTop (𝓝 (busemann p (f 0) x)) := fun x => by
    refine ((tendsto_busemann p (f 0) x).comp hp).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [Function.comp_apply, hf 0 t le_rfl ht, zero_sub, abs_neg, abs_of_nonneg ht]
  refine ⟨h, fun s hs => tendsto_nhds_unique (h (f s)) (tendsto_const_nhds.congr' ?_)⟩
  filter_upwards [eventually_ge_atTop s] with t ht
  rw [hf s t hs (hs.trans ht), abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht)]
  ring

/-- The horosphere at `∞` through a point is the horizontal plane through it. -/
theorem mem_horosphere_infty_iff (o x : HalfSpaceModel n) :
    x ∈ horosphere OnePoint.infty o ↔ x.height = o.height :=
  mem_horosphere_infty

/-- The difference of the levels of a point and of `(a, 2 r)` at the point `a`. -/
theorem horoLevel_sub (a : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) (x : HalfSpaceModel n) :
    horoLevel a x - horoLevel a (point a (2 * r) (mul_pos two_pos hr)) =
      (dist x.1 (vector a r) ^ 2 - r ^ 2) / x.height := by
  have hx : 0 < x.height := x.2
  have h1 : dist x.1 (vector a r) ^ 2 = ‖base x - a‖ ^ 2 + (x.height - r) ^ 2 := by
    rw [dist_eq_norm, ← vector_base_height x, norm_vector_sub_sq]
  have h2 : horoLevel a x = (‖base x - a‖ ^ 2 + x.height ^ 2) / x.height := by
    rw [← horoLevel_coe_point a (base x) hx]
    exact congrArg _ (ext_point (base_point _ hx).symm (height_point _ hx).symm)
  rw [h1, h2, horoLevel_coe_point, sub_self, norm_zero]
  field_simp
  ring

/-- The horospheres at a point `a` of the bounding plane are the Euclidean spheres that touch it
there: the one through `(a, 2 r)` has the radius `r` and the centre `(a, r)`. -/
theorem mem_horosphere_coe_iff (a : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r)
    (x : HalfSpaceModel n) :
    x ∈ horosphere a (point a (2 * r) (mul_pos two_pos hr)) ↔ dist x.1 (vector a r) = r := by
  have hx : 0 < x.height := x.2
  rw [mem_horosphere_iff, ← sub_eq_zero, horoLevel_sub a hr, div_eq_zero_iff, or_iff_left hx.ne',
    sub_eq_zero, sq_eq_sq₀ dist_nonneg hr.le]

/-- The horoball at `∞` consists of the points above the horosphere. -/
theorem mem_horoball_infty_iff (o x : HalfSpaceModel n) :
    x ∈ horoball OnePoint.infty o ↔ o.height < x.height :=
  mem_horoball_infty

/-- The horoballs at a point `a` of the bounding plane are the Euclidean balls that touch it
there. -/
theorem mem_horoball_coe_iff (a : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r)
    (x : HalfSpaceModel n) :
    x ∈ horoball a (point a (2 * r) (mul_pos two_pos hr)) ↔ dist x.1 (vector a r) < r := by
  have hx : 0 < x.height := x.2
  rw [mem_horoball_iff, ← sub_neg, horoLevel_sub a hr, div_lt_iff₀ hx, zero_mul, sub_neg,
    sq_lt_sq₀ dist_nonneg hr.le]

/-- The isometries carry horospheres and horoballs to horospheres and horoballs. -/
theorem image_horosphere_horoball (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n)
    (p : OnePoint (EuclideanSpace ℝ (Fin n))) (o : HalfSpaceModel n) :
    g '' horosphere p o = horosphere (boundaryMap g p) (g o) ∧
      g '' horoball p o = horoball (boundaryMap g p) (g o) :=
  ⟨image_horosphere g p o, image_horoball g p o⟩

end BusemannSanity

end Published.Hyperbolic

end
