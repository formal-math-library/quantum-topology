/-
Tests for the axes of an isometry.
-/
import Canon.Published3.Geometry.IsometryAxis
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

/-!
# Tests for the axes of an isometry

* The points of an axis are moved by the least distance: an isometry with an axis of translation
  length `ℓ` moves every point at least by `ℓ`. So an isometry with a fixed point has no axis, and
  neither has the translation `z ↦ z + 1` of the hyperbolic plane.
* The axes of a power, of the inverse and of a conjugate.
* Examples: a translation of a normed space by a vector `v` has the lines in the direction of `v` as
  axes, and the dilation `z ↦ 2 z` of the hyperbolic plane has the imaginary half-line.
-/

namespace Published3

open Filter Topology UpperHalfPlane

section General

variable {X : Type*} [PseudoMetricSpace X] {g : X → X} {c : ℝ → X}

/-- An isometry that translates a geodesic line by the length `ℓ` moves every point at least by
`ℓ`. -/
theorem le_dist_of_translates (hg : Isometry g) (hc : Isometry c) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (h : ∀ t, g (c t) = c (t + ℓ)) (x : X) : ℓ ≤ dist x (g x) := by
  have hit : ∀ n : ℕ, Isometry g^[n] := fun n => by
    induction n with
    | zero => exact isometry_id
    | succ n ih => exact ih.comp hg
  have h1 : ∀ n : ℕ, g^[n] (c 0) = c (n * ℓ) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, h]
      push_cast
      ring_nf
  have h2 : ∀ n : ℕ, dist x (g^[n] x) ≤ n * dist x (g x) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have h3 : dist (g^[n] x) (g^[n + 1] x) = dist x (g x) := by
        rw [Function.iterate_succ_apply]
        exact (hit n).dist_eq _ _
      push_cast
      linarith [dist_triangle x (g^[n] x) (g^[n + 1] x)]
  by_contra! hlt
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * dist x (c 0) / (ℓ - dist x (g x)))
  rw [div_lt_iff₀ (by linarith)] at hn
  have h4 : dist (c 0) (g^[n] (c 0)) = n * ℓ := by
    rw [h1, hc.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
  have h5 : dist (g^[n] x) (g^[n] (c 0)) = dist x (c 0) := (hit n).dist_eq _ _
  have h6 := dist_triangle4 (c 0) x (g^[n] x) (g^[n] (c 0))
  rw [h4, h5, dist_comm (c 0) x] at h6
  linarith [h2 n]

/-- An isometry with a fixed point has no axis. -/
theorem not_isAxis_of_apply_eq (hg : Isometry g) {x : X} (hx : g x = x) (c : ℝ → X) :
    ¬ IsAxis g c := by
  rintro ⟨hc, ℓ, hℓ, h⟩
  have := le_dist_of_translates hg hc hℓ h x
  rw [hx, dist_self] at this
  exact hℓ.not_ge this

/-- An axis of an isometry is an axis of its positive powers. -/
theorem IsAxis.iterate (h : IsAxis g c) {n : ℕ} (hn : 0 < n) : IsAxis g^[n] c := by
  obtain ⟨hc, ℓ, hℓ, h⟩ := h
  refine ⟨hc, n * ℓ, by positivity, fun t => ?_⟩
  induction n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ n ih =>
    rcases n.eq_zero_or_pos with rfl | hn'
    · simp [h]
    · rw [Function.iterate_succ_apply', ih hn', h]
      push_cast
      ring_nf

/-- The reversed line is an axis of the inverse of the isometry. -/
theorem IsAxis.symm {g : X ≃ᵢ X} (h : IsAxis g c) : IsAxis g.symm fun t => c (-t) := by
  obtain ⟨hc, ℓ, hℓ, h⟩ := h
  refine ⟨hc.comp (isometry_neg), ℓ, hℓ, fun t => ?_⟩
  rw [g.symm_apply_eq, h]
  ring_nf

/-- An isometry `k` carries the axes of `g` to those of the conjugate `k g k⁻¹`. -/
theorem IsAxis.conj {g k : X ≃ᵢ X} (h : IsAxis g c) : IsAxis (k * g * k⁻¹) (k ∘ c) := by
  obtain ⟨hc, ℓ, hℓ, h⟩ := h
  refine ⟨k.isometry.comp hc, ℓ, hℓ, fun t => ?_⟩
  change k (g (k.symm (k (c t)))) = k (c (t + ℓ))
  rw [k.symm_apply_apply, h]

end General

/-- The lines in the direction of `v` are axes of the translation by `v`. -/
theorem isAxis_add {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {v : V} (hv : v ≠ 0)
    (p : V) : IsAxis (fun x => x + v) fun t => p + (t * ‖v‖⁻¹) • v := by
  have hn := norm_pos_iff.2 hv
  refine ⟨Isometry.of_dist_eq fun s t => ?_, ‖v‖, hn, fun t => ?_⟩
  · rw [dist_add_left, dist_eq_norm, ← sub_smul, ← sub_mul, norm_smul, norm_mul, norm_inv,
      norm_norm, mul_assoc, inv_mul_cancel₀ hn.ne', mul_one, Real.dist_eq, Real.norm_eq_abs]
  · change p + (t * ‖v‖⁻¹) • v + v = p + ((t + ‖v‖) * ‖v‖⁻¹) • v
    rw [add_mul, mul_inv_cancel₀ hn.ne', add_smul, one_smul, add_assoc]

/-- A line with the wrong speed is not an axis. -/
theorem not_isAxis_two_mul : ¬ IsAxis (fun x : ℝ => x + 1) fun t => 2 * t := by
  intro h
  have h1 := h.1.dist_eq 0 1
  norm_num [Real.dist_eq] at h1

/-- The identity of the real line has no axis. -/
theorem not_isAxis_id : ¬ IsAxis (id : ℝ → ℝ) id :=
  not_isAxis_of_apply_eq isometry_id (x := 0) rfl id

/-- The imaginary half-line is an axis of the dilation `z ↦ 2 z` of the hyperbolic plane. -/
theorem isAxis_dilation : IsAxis (fun z : ℍ => (⟨2, two_pos⟩ : {x : ℝ // 0 < x}) • z)
    fun t => ⟨⟨0, Real.exp t⟩, Real.exp_pos t⟩ := by
  refine ⟨isometry_vertical_line 0, Real.log 2, Real.log_pos one_lt_two, fun t => ?_⟩
  refine UpperHalfPlane.ext (Complex.ext ?_ ?_)
  · simp
  · simp [Real.exp_add, Real.exp_log, mul_comm]

/-- The translation `z ↦ z + 1` of the hyperbolic plane has no axis: it moves the points `i y` by
distances that tend to zero. -/
theorem not_isAxis_vadd (c : ℝ → ℍ) : ¬ IsAxis (fun z : ℍ => (1 : ℝ) +ᵥ z) c := by
  rintro ⟨hc, ℓ, hℓ, h⟩
  have hy : 0 < 2 / ℓ := by positivity
  let z : ℍ := ⟨⟨0, 2 / ℓ⟩, hy⟩
  have h1 := le_dist_of_translates (isometry_real_vadd 1) hc hℓ h z
  have h2 := dist_le_dist_coe_div_sqrt z ((1 : ℝ) +ᵥ z)
  have h3 : dist (z : ℂ) ((1 : ℝ) +ᵥ z : ℍ) = 1 := by
    rw [coe_vadd, dist_eq_norm]
    simp
  rw [h3, vadd_im, Real.sqrt_mul_self z.im_pos.le, show z.im = 2 / ℓ from rfl, one_div_div] at h2
  linarith

end Published3
