/-
Tests for the vector potential of a magnetic monopole.
-/
import Canon.Published3.Analysis.MonopolePotential
import Canon.Lemmas.Links3.Analysis.MonopolePotential
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Tests for the vector potential of a magnetic monopole

* Dirac's formula: the length is `tan (θ / 2) / |x|`, and the potential points along the circles of
  latitude, counterclockwise seen from the axis.
* The curl is the field of a monopole of unit strength.
* The circulation around a circle of latitude is the solid angle of the cap around the axis: `2π`
  for the equator, and nearly the whole flux `4π` for a small circle around the string.
* The potentials of two axes have circulations that differ by an integer multiple of `4π`.
* The axis counts only through its direction, an isometry of the space carries the potential to
  itself up to the sign of its determinant, and on the string the value is zero.
-/

namespace Published3.MonopolePotentialSanity

open Monopole Real
open scoped RealInnerProductSpace Matrix Topology

/-! ### The direction and the length -/

/-- The potential points along the circles of latitude: it is orthogonal to the axis and to the
position. -/
theorem inner_axis_position (a x : E) :
    ⟪monopolePotential a x, a⟫ = 0 ∧ ⟪monopolePotential a x, x⟫ = 0 := by
  constructor <;>
  · rw [inner_monopolePotential]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val]
    ring

/-- **Dirac's formula**: at distance `r` from the monopole and at the angle `θ` from the axis, the
potential has length `tan (θ / 2) / r`. -/
theorem norm_monopolePotential {a x : E} (ha : a ≠ 0) (hx : x ≠ 0)
    (h : InnerProductGeometry.angle a x ≠ π) :
    ‖monopolePotential a x‖ = tan (InnerProductGeometry.angle a x / 2) / ‖x‖ := by
  set θ := InnerProductGeometry.angle a x with hθ
  have h0 : 0 ≤ θ := InnerProductGeometry.angle_nonneg a x
  have h1 : θ < π := lt_of_le_of_ne (InnerProductGeometry.angle_le_pi a x) h
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hi : ⟪a, x⟫ = ‖a‖ * ‖x‖ * cos θ := by
    rw [hθ, ← InnerProductGeometry.cos_angle_mul_norm_mul_norm]
    ring
  have hc : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs : 0 ≤ sin (θ / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hcos : cos θ = 2 * cos (θ / 2) ^ 2 - 1 := by
    rw [← cos_two_mul]
    congr 1
    ring
  have hsc := sin_sq_add_cos_sq (θ / 2)
  have hcross : ‖(WithLp.toLp 2 (⇑a ⨯₃ ⇑x) : E)‖ =
      ‖a‖ * ‖x‖ * (2 * sin (θ / 2) * cos (θ / 2)) := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), norm_cross_sq, hi, hcos]
    have : sin (θ / 2) ^ 2 = 1 - cos (θ / 2) ^ 2 := by linarith
    calc _ = ‖a‖ ^ 2 * ‖x‖ ^ 2 * (4 * (1 - cos (θ / 2) ^ 2) * cos (θ / 2) ^ 2) := by ring
      _ = _ := by rw [← this]; ring
  rw [monopolePotential, norm_smul, hcross, hi, hcos, Real.norm_eq_abs, abs_of_nonneg (by
    have : 0 ≤ ‖a‖ * ‖x‖ + ‖a‖ * ‖x‖ * (2 * cos (θ / 2) ^ 2 - 1) := by
      have : 0 ≤ ‖a‖ * ‖x‖ * (2 * cos (θ / 2) ^ 2) := by positivity
      linarith
    positivity), tan_eq_sin_div_cos]
  have : ‖a‖ * ‖x‖ + ‖a‖ * ‖x‖ * (2 * cos (θ / 2) ^ 2 - 1) =
      ‖a‖ * ‖x‖ * (2 * cos (θ / 2) ^ 2) := by ring
  rw [this]
  field_simp

/-- The length of the point `(3, 0, 4)`. -/
theorem norm_point : ‖(!₂[3, 0, 4] : E)‖ = 5 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Matrix.cons_val, Real.norm_eq_abs, sq_abs]
  norm_num

/-- A value: half the angle from the third axis to the point `(3, 0, 4)` has the tangent `1/3`, and
the potential at that point is directed to the east and has length `1/15`. -/
theorem monopolePotential_value :
    monopolePotential (EuclideanSpace.single 2 1) !₂[3, 0, 4] = !₂[0, 1 / 15, 0] := by
  ext i
  fin_cases i <;>
    simp [monopolePotential, norm_point, cross_apply, EuclideanSpace.inner_single_left]
  norm_num

/-! ### The curl -/

/-- **The curl is the field of the monopole.**  Away from the string, the antisymmetrised derivative
of the potential, read on two vectors `u` and `v`, is the flux of the field `x / |x|³` through the
parallelogram of `u` and `v`. -/
theorem curl_monopolePotential {a x : E} (h : 0 < ‖a‖ * ‖x‖ + ⟪a, x⟫) (u v : E) :
    deriv (fun s : ℝ => ⟪monopolePotential a (x + s • u), v⟫) 0 -
        deriv (fun s : ℝ => ⟪monopolePotential a (x + s • v), u⟫) 0 =
      Matrix.det (Matrix.of ![⇑x, ⇑u, ⇑v]) / ‖x‖ ^ 3 := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp at h
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  wlog h1 : ‖a‖ = 1 generalizing a
  · have := this (a := ‖a‖⁻¹ • a) (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ha'.ne', real_inner_smul_left]
      have : 0 < ‖a‖⁻¹ * (‖a‖ * ‖x‖ + ⟪a, x⟫) := by positivity
      rwa [mul_add, ← mul_assoc, inv_mul_cancel₀ ha'.ne'] at this) (by simp [ha]) (by simp [ha])
      (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ha'.ne'])
    simpa only [monopolePotential_smul (inv_pos.2 ha')] using this
  have key : ∀ u v : E, deriv (fun s : ℝ => ⟪monopolePotential a (x + s • u), v⟫) 0 =
      GaussLinking.monopoleDeriv (Knot.coords3 a) (Knot.coords3 x) (Knot.coords3 u)
        (Knot.coords3 v) := by
    intro u v
    have hl : HasDerivAt (fun s : ℝ => Knot.coords3 (x + s • u)) (Knot.coords3 u) 0 := by
      have h₀ : HasDerivAt (fun s : ℝ => x + s • u) u 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
      exact Knot.coords3.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h₀
    have hp : 0 < √(GaussLinking.dot3 (Knot.coords3 (x + (0 : ℝ) • u))
        (Knot.coords3 (x + (0 : ℝ) • u))) +
          GaussLinking.dot3 (Knot.coords3 a) (Knot.coords3 (x + (0 : ℝ) • u)) := by
      rw [sqrt_dot3_coords, dot3_coords, zero_smul, add_zero]
      rwa [h1, one_mul] at h
    have := GaussLinking.hasDerivAt_monopole (Knot.coords3 a) (Knot.coords3 v) hl hp
    simp only [inner_eq_monopole h1]
    simpa using this.deriv
  rw [key, key, GaussLinking.monopoleDeriv_sub_monopoleDeriv (by
      rw [dot3_coords, real_inner_self_eq_norm_sq, h1, one_pow]) (by
      rw [sqrt_dot3_coords, dot3_coords]
      rwa [h1, one_mul] at h), GaussLinking.gaussIntegrand, sqrt_dot3_coords]
  congr 1
  simp [Matrix.det_fin_three, GaussLinking.det3, Knot.coords3_apply]
  ring

/-! ### Circulation -/

/-- **The circulation is a solid angle**: around the circle of latitude at the angle `θ` from the
axis the potential has the circulation `2π (1 - cos θ)`, the area of the cap of the unit sphere that
the circle bounds around the axis. -/
theorem circulation_latitude {θ : ℝ} (h : cos θ ≠ -1) :
    ∫ t in (0 : ℝ)..2 * π,
        ⟪monopolePotential (EuclideanSpace.single 2 1) (latitude θ t), deriv (latitude θ) t⟫ =
      2 * π * (1 - cos θ) :=
  Monopole.circulation_latitude h

/-- The equator bounds a solid angle of `2π`, half of the sphere. -/
theorem circulation_equator :
    ∫ t in (0 : ℝ)..2 * π,
        ⟪monopolePotential (EuclideanSpace.single 2 1) (latitude (π / 2) t),
          deriv (latitude (π / 2)) t⟫ = 2 * π := by
  rw [circulation_latitude (by simp)]
  simp

/-- **The string carries the flux back**: the circulation around smaller and smaller circles around
the string tends to `4π`, the whole flux of the monopole. -/
theorem tendsto_circulation_string :
    Filter.Tendsto (fun θ => ∫ t in (0 : ℝ)..2 * π,
        ⟪monopolePotential (EuclideanSpace.single 2 1) (latitude θ t), deriv (latitude θ) t⟫)
      (𝓝[<] π) (𝓝 (4 * π)) := by
  have h : Filter.Tendsto (fun θ => 2 * π * (1 - cos θ)) (𝓝[<] π) (𝓝 (4 * π)) := by
    have : Continuous fun θ => 2 * π * (1 - cos θ) := by fun_prop
    have h := this.tendsto π
    rw [cos_pi, show 2 * π * (1 - -1) = 4 * π by ring] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT pi_pos] with θ hθ
  refine (circulation_latitude fun h => ?_).symm
  have := cos_lt_cos_of_nonneg_of_le_pi hθ.1.le le_rfl hθ.2
  rw [cos_pi, h] at this
  exact lt_irrefl _ this

/-- **The choice of the string**: the potentials of two axes have, around a closed curve that meets
neither string, circulations that differ by an integer multiple of the flux `4π`. -/
theorem circulation_sub_circulation {γ : ℝ → E} {T : ℝ} (hγ : ContDiff ℝ 1 γ) (hT : γ T = γ 0)
    {a b : E} (h₁ : ∀ t, 0 < ‖a‖ * ‖γ t‖ + ⟪a, γ t⟫) (h₂ : ∀ t, 0 < ‖b‖ * ‖γ t‖ + ⟪b, γ t⟫) :
    ∃ k : ℤ, (∫ t in (0 : ℝ)..T, ⟪monopolePotential a (γ t), deriv γ t⟫) -
      ∫ t in (0 : ℝ)..T, ⟪monopolePotential b (γ t), deriv γ t⟫ = k * (4 * π) :=
  Monopole.circulation_sub_circulation hγ hT h₁ h₂

/-! ### Symmetry and the string -/

/-- The length of the axis does not matter. -/
theorem monopolePotential_smul {c : ℝ} (hc : 0 < c) (a x : E) :
    monopolePotential (c • a) x = monopolePotential a x :=
  Monopole.monopolePotential_smul hc a x

/-- **An isometry of the space carries the potential to itself**, up to the sign of its
determinant. -/
theorem inner_monopolePotential_isometry (φ : E ≃ₗᵢ[ℝ] E) (a x v : E) :
    ⟪monopolePotential (φ a) (φ x), φ v⟫ =
      LinearMap.det (φ.toLinearEquiv : E →ₗ[ℝ] E) * ⟪monopolePotential a x, v⟫ :=
  Monopole.inner_monopolePotential_isometry φ a x v

/-- On the string, the end point included, the value is zero, by convention. -/
theorem monopolePotential_string (a : E) (s : ℝ) : monopolePotential a (-(s • a)) = 0 := by
  have h : (WithLp.toLp 2 (⇑a ⨯₃ ⇑(-(s • a))) : E) = 0 := by
    ext i
    fin_cases i <;> simp [cross_apply] <;> ring
  rw [monopolePotential, h, smul_zero]

end Published3.MonopolePotentialSanity
