import Canon.Topology.Covering.ExponentialMap
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.Basic

/-!
# Tests for the exponential covering map

Values at the quarter turns, the period, the fibres, surjectivity, the comparison with
`Circle.exp` and with the complex exponential, the helix, and the covering property.
-/

namespace ExponentialCovering

open Real

/-- The underlying point of the plane is `(cos 2πs, sin 2πs)`. -/
theorem coe_map (s : ℝ) :
    (exponentialCoveringMap s : ℝ × ℝ) = (Real.cos (2 * π * s), Real.sin (2 * π * s)) :=
  rfl

/-- Every value satisfies the equation `x ^ 2 + y ^ 2 = 1` of the circle. -/
theorem map_sq_add_sq (s : ℝ) :
    (exponentialCoveringMap s : ℝ × ℝ).1 ^ 2 + (exponentialCoveringMap s : ℝ × ℝ).2 ^ 2 = 1 :=
  (exponentialCoveringMap s).2

/-- The base point: `p 0 = (1, 0)`. -/
theorem map_zero : (exponentialCoveringMap 0 : ℝ × ℝ) = (1, 0) := by
  simp [coe_map]

/-- A quarter turn: `p (1/4) = (0, 1)`, so the circle is run through counterclockwise. -/
theorem map_quarter : (exponentialCoveringMap (1 / 4) : ℝ × ℝ) = (0, 1) := by
  have h : 2 * π * (1 / 4) = π / 2 := by ring
  rw [coe_map, h, Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- Half a turn: `p (1/2) = (-1, 0)`. -/
theorem map_half : (exponentialCoveringMap (1 / 2) : ℝ × ℝ) = (-1, 0) := by
  have h : 2 * π * (1 / 2) = π := by ring
  rw [coe_map, h, Real.cos_pi, Real.sin_pi]

/-- Three quarters of a turn: `p (3/4) = (0, -1)`. -/
theorem map_three_quarters : (exponentialCoveringMap (3 / 4) : ℝ × ℝ) = (0, -1) := by
  have h : 2 * π * (3 / 4) = π / 2 + π := by ring
  rw [coe_map, h, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two,
    neg_zero]

/-- Two real numbers have the same image exactly when they differ by an integer. -/
theorem map_eq_map_iff (s t : ℝ) :
    exponentialCoveringMap s = exponentialCoveringMap t ↔ ∃ n : ℤ, s - t = n := by
  rw [Subtype.ext_iff, coe_map, coe_map, Prod.mk.injEq]
  constructor
  · rintro ⟨hc, hs⟩
    have h1 : Real.cos (2 * π * s - 2 * π * t) = 1 := by
      rw [Real.cos_sub, hc, hs, ← sq, ← sq, Real.cos_sq_add_sin_sq]
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp h1
    refine ⟨n, ?_⟩
    have hpi : (2 * π) ≠ 0 := by positivity
    have : (2 * π) * (s - t) = (2 * π) * n := by linarith
    exact mul_left_cancel₀ hpi this
  · rintro ⟨n, hn⟩
    have h : 2 * π * s = 2 * π * t + n * (2 * π) := by
      have : s = t + n := by linarith
      rw [this]; ring
    rw [h]
    exact ⟨Real.cos_add_int_mul_two_pi _ n, Real.sin_add_int_mul_two_pi _ n⟩

/-- The map has period `1`. -/
theorem map_add_one (s : ℝ) : exponentialCoveringMap (s + 1) = exponentialCoveringMap s :=
  (map_eq_map_iff _ _).mpr ⟨1, by simp⟩

/-- The map is not injective: `0` and `1` have the same image. -/
theorem map_not_injective : ¬ Function.Injective exponentialCoveringMap := by
  intro h
  have := h (map_add_one 0)
  norm_num at this

/-- No number smaller than `1` is a period: `0` and `1/2` have different images. -/
theorem map_half_ne_map_zero : exponentialCoveringMap (1 / 2) ≠ exponentialCoveringMap 0 := by
  rw [Ne, map_eq_map_iff]
  rintro ⟨n, hn⟩
  have h2 : (2 : ℝ) * n = 1 := by linarith
  have h3 : (2 : ℤ) * n = 1 := by exact_mod_cast h2
  omega

/-- The fibre over the base point `(1, 0)` is the set of integers. -/
theorem map_preimage_base :
    exponentialCoveringMap ⁻¹' {exponentialCoveringMap 0} = Set.range ((↑) : ℤ → ℝ) := by
  ext s
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_range, map_eq_map_iff, sub_zero]
  exact ⟨fun ⟨n, hn⟩ => ⟨n, hn.symm⟩, fun ⟨n, hn⟩ => ⟨n, hn.symm⟩⟩

/-- The map is onto the circle. -/
theorem map_surjective : Function.Surjective exponentialCoveringMap := by
  rintro ⟨⟨x, y⟩, hxy⟩
  have hxy' : x ^ 2 + y ^ 2 = 1 := hxy
  have hz : ‖(⟨x, y⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp [hxy']
  have hne : (⟨x, y⟩ : ℂ) ≠ 0 := by
    intro h0; rw [h0] at hz; simp at hz
  refine ⟨Complex.arg ⟨x, y⟩ / (2 * π), Subtype.ext ?_⟩
  have hpi : (2 * π) ≠ 0 := by positivity
  rw [coe_map, mul_div_cancel₀ _ hpi, Complex.cos_arg hne, Complex.sin_arg, hz]
  simp

/-- The map is continuous. -/
theorem map_continuous : Continuous exponentialCoveringMap := by
  unfold exponentialCoveringMap point
  fun_prop

/-- Identifying the plane with `ℂ` by `(x, y) ↦ x + iy`, the map is `s ↦ e^{2πis}`. -/
theorem map_eq_exp (s : ℝ) :
    (((exponentialCoveringMap s : ℝ × ℝ).1 : ℂ) + (exponentialCoveringMap s : ℝ × ℝ).2 * Complex.I)
      = Complex.exp (2 * π * s * Complex.I) := by
  rw [coe_map, Complex.exp_mul_I]
  push_cast
  ring_nf

/-- The helix `s ↦ (cos 2πs, sin 2πs, s)` in three-space. -/
noncomputable def helix (s : ℝ) : ℝ × ℝ × ℝ :=
  (Real.cos (2 * π * s), Real.sin (2 * π * s), s)

/-- The helix is a copy of the line: it is injective. -/
theorem helix_injective : Function.Injective helix := fun _ _ h =>
  congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) h

/-- The map is the helix followed by the projection `(x, y, z) ↦ (x, y)`. -/
theorem map_eq_proj_helix (s : ℝ) :
    (exponentialCoveringMap s : ℝ × ℝ) = ((helix s).1, (helix s).2.1) :=
  rfl

/-- The unit circle of `ℂ` in Mathlib is homeomorphic to the unit circle of the plane by
`z ↦ (re z, im z)`. -/
noncomputable def circleHomeomorph : Circle ≃ₜ circle where
  toFun z := ⟨((z : ℂ).re, (z : ℂ).im), by
    have h := Circle.normSq_coe z
    rw [Complex.normSq_apply] at h
    change (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1
    nlinarith [h]⟩
  invFun q := ⟨⟨q.1.1, q.1.2⟩, by
    have h : q.1.1 ^ 2 + q.1.2 ^ 2 = 1 := q.2
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
      Complex.norm_eq_sqrt_sq_add_sq, h, Real.sqrt_one]⟩
  left_inv z := by ext; rfl
  right_inv q := by ext <;> rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun q : circle => (q.1.1 : ℂ) + (q.1.2 : ℂ) * Complex.I := by fun_prop
    convert h1 using 2 with q
    apply Complex.ext <;> simp

/-- Under this identification the map is `s ↦ Circle.exp (2πs)`, Mathlib's exponential map of
the circle reparametrised to period `1`. -/
theorem circleHomeomorph_exp (s : ℝ) :
    circleHomeomorph (Circle.exp (2 * π * s)) = exponentialCoveringMap s := by
  apply Subtype.ext
  rw [coe_map]
  change (((Circle.exp (2 * π * s) : Circle) : ℂ).re, ((Circle.exp (2 * π * s) : Circle) : ℂ).im) = _
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The map is a covering map. -/
theorem map_isCoveringMap : IsCoveringMap exponentialCoveringMap := by
  have hpi : (2 * π) ≠ 0 := by positivity
  have h : exponentialCoveringMap =
      circleHomeomorph ∘ (Circle.exp ∘ Homeomorph.mulLeft₀ (2 * π) hpi) := by
    funext s
    exact (circleHomeomorph_exp s).symm
  rw [h]
  exact (Circle.isCoveringMap_exp.comp_homeomorph _).homeomorph_comp _

/-- Each fibre is a translate of the integers, hence discrete and infinite: the covering has
infinitely many sheets. -/
theorem map_preimage_infinite (s : ℝ) :
    (exponentialCoveringMap ⁻¹' {exponentialCoveringMap s}).Infinite := by
  have hsub : Set.range (fun n : ℤ => s + n) ⊆
      exponentialCoveringMap ⁻¹' {exponentialCoveringMap s} := by
    rintro _ ⟨n, rfl⟩
    exact (map_eq_map_iff _ _).mpr ⟨n, by simp⟩
  refine Set.Infinite.mono hsub (Set.infinite_range_of_injective ?_)
  intro a b hab
  have : (a : ℝ) = b := by simpa using hab
  exact_mod_cast this

end ExponentialCovering
