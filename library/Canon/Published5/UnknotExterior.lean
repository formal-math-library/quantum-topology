/-
The exterior of the unknot in the 3-sphere, and the homeomorphism that makes it a solid torus.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The exterior of the unknot is a solid torus

The 3-sphere is the unit sphere of `ℝ⁴ = EuclideanSpace ℝ (Fin 4)`, which is read as `ℂ²` through
`z = x₀ + x₁ i` and `w = x₂ + x₃ i`.  The unknot is the great circle `w = 0`, the set
`Knot.sphereUnknot`.  The points with `|w|² < 1 / 2` form an open tube around it, an open solid
torus, and the exterior is what is left of the sphere.  It is a solid torus too: the two solid
tori make up the Heegaard splitting of genus one of the sphere.

## Main definitions

* `Published5.unknotExterior`: the exterior of the unknot.
* `Published5.unknotExteriorHomeomorph`: the homeomorphism `(z, w) ↦ (z / |w|, w / |w|)` of the
  exterior of the unknot onto the solid torus `D² × S¹`.
-/

open Metric

namespace Published5

/-- The first complex coordinate `z = x₀ + x₁ i` of a point of `ℝ⁴`. -/
noncomputable def zCoord (x : EuclideanSpace ℝ (Fin 4)) : ℂ := x 0 + x 1 * Complex.I

/-- The second complex coordinate `w = x₂ + x₃ i` of a point of `ℝ⁴`. -/
noncomputable def wCoord (x : EuclideanSpace ℝ (Fin 4)) : ℂ := x 2 + x 3 * Complex.I

/-- The **exterior of the unknot**: the complement in the 3-sphere of the open tube `|w|² < 1 / 2`
around the great circle `w = 0`.

See more: kegel-legendrian-knot-complement p.5
Convention: the unknot is the great circle `w = 0`, and the open tube removed is `|w|² < 1 / 2`. -/
def unknotExterior : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | ‖wCoord x‖ ^ 2 < 1 / 2}ᶜ

/-- The squares of the norms of the two complex coordinates add up to that of the point. -/
theorem norm_sq_eq_add (x : EuclideanSpace ℝ (Fin 4)) :
    ‖x‖ ^ 2 = ‖zCoord x‖ ^ 2 + ‖wCoord x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, zCoord, wCoord, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I, Complex.normSq_add_mul_I]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

/-- On the 3-sphere the squares of the norms of the two complex coordinates add up to `1`. -/
theorem norm_sq_add_norm_sq (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ‖zCoord x‖ ^ 2 + ‖wCoord x‖ ^ 2 = 1 := by
  rw [← norm_sq_eq_add, norm_eq_of_mem_sphere, one_pow]

/-- The exterior consists of the points with `|z| ≤ |w|`. -/
theorem mem_unknotExterior {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    x ∈ unknotExterior ↔ ‖zCoord x‖ ≤ ‖wCoord x‖ := by
  have h1 := norm_sq_add_norm_sq x
  have h2 : x ∈ unknotExterior ↔ 1 / 2 ≤ ‖wCoord x‖ ^ 2 := not_lt (α := ℝ)
  rw [h2, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  constructor <;> intro h <;> linarith

/-- The second coordinate does not vanish on the exterior. -/
theorem norm_wCoord_pos (x : unknotExterior) : 0 < ‖wCoord x.1‖ := by
  refine (norm_nonneg _).lt_of_ne fun h => x.2 ?_
  change ‖wCoord x.1‖ ^ 2 < 1 / 2
  rw [← h]
  norm_num

/-- The first complex coordinate of a multiple of `(z, w)`. -/
theorem zCoord_smul_vec (a : ℝ) (z w : ℂ) :
    zCoord (a • !₂[z.re, z.im, w.re, w.im]) = a * z := by
  apply Complex.ext <;> simp [zCoord]

/-- The second complex coordinate of a multiple of `(z, w)`. -/
theorem wCoord_smul_vec (a : ℝ) (z w : ℂ) :
    wCoord (a • !₂[z.re, z.im, w.re, w.im]) = a * w := by
  apply Complex.ext <;> simp [wCoord]

/-- The point of the 3-sphere on the ray from the origin through the point `(z, u)` of `ℂ²`, for
`u` on the unit circle: its complex coordinates are `z / √(1 + |z|²)` and `u / √(1 + |z|²)`. -/
noncomputable def rayPoint (z : ℂ) (u : Circle) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨(√(1 + ‖z‖ ^ 2))⁻¹ • !₂[z.re, z.im, (u : ℂ).re, (u : ℂ).im], by
    have h : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_eq_add,
      zCoord_smul_vec, wCoord_smul_vec, norm_mul, norm_mul, Circle.norm_coe, mul_pow, mul_pow,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt h.le]
    field_simp
    ring⟩

/-- The first complex coordinate of the point on the ray through `(z, u)`. -/
theorem zCoord_rayPoint (z : ℂ) (u : Circle) :
    zCoord (rayPoint z u) = ((√(1 + ‖z‖ ^ 2))⁻¹ : ℝ) * z :=
  zCoord_smul_vec _ _ _

/-- The second complex coordinate of the point on the ray through `(z, u)`. -/
theorem wCoord_rayPoint (z : ℂ) (u : Circle) :
    wCoord (rayPoint z u) = ((√(1 + ‖z‖ ^ 2))⁻¹ : ℝ) * u :=
  wCoord_smul_vec _ _ _

/-- The norm of the second coordinate of the point on the ray through `(z, u)`. -/
theorem norm_wCoord_rayPoint (z : ℂ) (u : Circle) :
    ‖wCoord (rayPoint z u)‖ = (√(1 + ‖z‖ ^ 2))⁻¹ := by
  rw [wCoord_rayPoint, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]

/-- For `z` in the closed unit disc the point on the ray through `(z, u)` is in the exterior. -/
theorem rayPoint_mem {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) (u : Circle) :
    rayPoint z u ∈ unknotExterior := by
  have h := inv_nonneg.2 (Real.sqrt_nonneg (1 + ‖z‖ ^ 2))
  rw [mem_unknotExterior, norm_wCoord_rayPoint, zCoord_rayPoint, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg h]
  exact mul_le_of_le_one_right h (mem_closedBall_zero_iff.1 hz)

/-- The factor `√(1 + |z / |w||²)` of a point of the exterior is `1 / |w|`. -/
theorem sqrt_one_add_norm_sq (x : unknotExterior) :
    √(1 + ‖zCoord x.1 / (‖wCoord x.1‖ : ℂ)‖ ^ 2) = ‖wCoord x.1‖⁻¹ := by
  have h1 := norm_sq_add_norm_sq x.1
  have h2 := norm_wCoord_pos x
  rw [norm_div, Complex.norm_real, norm_norm, Real.sqrt_eq_iff_mul_self_eq (by positivity)
    (by positivity)]
  field_simp
  linarith

/-- Two points of the 3-sphere with the same complex coordinates are equal. -/
theorem ext_coords {x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hz : zCoord x = zCoord y)
    (hw : wCoord x = wCoord y) : x = y := by
  ext i
  have h0 := congrArg Complex.re hz
  have h1 := congrArg Complex.im hz
  have h2 := congrArg Complex.re hw
  have h3 := congrArg Complex.im hw
  simp only [zCoord, wCoord, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    add_zero, zero_add] at h0 h1 h2 h3
  fin_cases i <;> assumption

/-- The **homeomorphism of the exterior of the unknot onto the solid torus** `D² × S¹`: the point
with the complex coordinates `z` and `w` goes to `(z / |w|, w / |w|)`.  Its inverse sends `(z, u)`
to the point of the sphere on the ray through `(z, u)`.

See more: kegel-legendrian-knot-complement p.5
Convention: the source names no homeomorphism and writes the factors as `S¹ × D²`; here it is `(z, w) ↦ (z / |w|, w / |w|)`, with the disc first. -/
noncomputable def unknotExteriorHomeomorph :
    unknotExterior ≃ₜ closedBall (0 : ℂ) 1 × Circle where
  toFun x :=
    (⟨zCoord x.1 / ‖wCoord x.1‖, by
      rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, norm_norm]
      exact div_le_one_of_le₀ (mem_unknotExterior.1 x.2) (norm_nonneg _)⟩,
    ⟨wCoord x.1 / ‖wCoord x.1‖, mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm]
      exact div_self (norm_wCoord_pos x).ne')⟩)
  invFun p := ⟨rayPoint p.1 p.2, rayPoint_mem p.1.2 p.2⟩
  left_inv x := by
    have h : (‖wCoord x.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_wCoord_pos x).ne'
    refine Subtype.ext (ext_coords ?_ ?_)
    · rw [zCoord_rayPoint, sqrt_one_add_norm_sq, inv_inv, mul_div_cancel₀ _ h]
    · rw [wCoord_rayPoint, sqrt_one_add_norm_sq, inv_inv]
      exact mul_div_cancel₀ _ h
  right_inv p := by
    have h1 : (0 : ℝ) < √(1 + ‖(p.1 : ℂ)‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
    have h2 : (((√(1 + ‖(p.1 : ℂ)‖ ^ 2))⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (inv_pos.2 h1).ne'
    refine Prod.ext (Subtype.ext ?_) (Circle.ext ?_)
    · change zCoord (rayPoint p.1 p.2) / (‖wCoord (rayPoint p.1 p.2)‖ : ℂ) = p.1
      rw [zCoord_rayPoint, norm_wCoord_rayPoint, mul_div_cancel_left₀ _ h2]
    · change wCoord (rayPoint p.1 p.2) / (‖wCoord (rayPoint p.1 p.2)‖ : ℂ) = p.2
      rw [norm_wCoord_rayPoint, wCoord_rayPoint, mul_div_cancel_left₀ _ h2]
  continuous_toFun := by
    have h1 : Continuous fun x : unknotExterior => zCoord x.1 := by
      unfold zCoord
      fun_prop
    have h2 : Continuous fun x : unknotExterior => wCoord x.1 := by
      unfold wCoord
      fun_prop
    have h3 : Continuous fun x : unknotExterior => (‖wCoord x.1‖ : ℂ) :=
      Complex.continuous_ofReal.comp h2.norm
    have h4 : ∀ x : unknotExterior, (‖wCoord x.1‖ : ℂ) ≠ 0 := fun x =>
      Complex.ofReal_ne_zero.2 (norm_wCoord_pos x).ne'
    exact ((h1.div h3 h4).subtype_mk _).prodMk ((h2.div h3 h4).subtype_mk _)
  continuous_invFun := by
    have h1 : ∀ p : closedBall (0 : ℂ) 1 × Circle, √(1 + ‖(p.1 : ℂ)‖ ^ 2) ≠ 0 := fun p =>
      (Real.sqrt_pos.2 (by positivity)).ne'
    have h2 : Continuous fun p : closedBall (0 : ℂ) 1 × Circle => (√(1 + ‖(p.1 : ℂ)‖ ^ 2))⁻¹ :=
      Continuous.inv₀ (by fun_prop) h1
    have h3 : Continuous fun p : closedBall (0 : ℂ) 1 × Circle =>
        (!₂[(p.1 : ℂ).re, (p.1 : ℂ).im, (p.2 : ℂ).re, (p.2 : ℂ).im] :
          EuclideanSpace ℝ (Fin 4)) := by
      fun_prop
    exact ((h2.smul h3).subtype_mk _).subtype_mk _

end Published5
