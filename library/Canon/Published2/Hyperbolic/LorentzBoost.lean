import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Dynamics.Flow

/-!
# Lorentz boosts and the hyperbolic transformations of the sphere

Let `E` be a real inner product space.  Minkowski space is the product `E × ℝ` of space and time
with the quadratic form `‖x‖² - s²`.  The Lorentz boosts in the direction of a unit vector `v` of
`E` are the hyperbolic rotations in the plane spanned by `v` and the time axis.

A line through the origin of Minkowski space that is not horizontal contains exactly one point
`(x, 1)`, so that the linear automorphisms of Minkowski space act on `E` as projective
transformations.  Those that preserve the form map the unit sphere, whose points stand for the
lines of the light cone, and the unit ball, the projective model of hyperbolic space, onto
themselves.  The boosts in the direction of `v` act on the unit sphere as a one-parameter group of
Möbius transformations with the fixed points `v` and `-v`.

## Main definitions

* `Published2.LorentzBoost.boost v t`: the Lorentz boost of rapidity `t` in the direction of `v`.
* `Published2.LorentzBoost.projectiveMap A`: the projective transformation of `E` given by a linear
  automorphism `A` of Minkowski space.
* `Published2.LorentzBoost.sphereMap v t`: the Möbius transformation of the unit sphere given by the
  boost of rapidity `t` in the direction of `v`.
* `Published2.LorentzBoost.sphereFlow v`: the one-parameter group of these transformations.
-/

noncomputable section

open Metric Real
open scoped RealInnerProductSpace

namespace Published2.LorentzBoost

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem inner_self (v : sphere (0 : E) 1) : ⟪(v : E), v⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 v.2, one_pow]

/-- The *Lorentz boost* of rapidity `t` in the direction of the unit vector `v`: the linear
automorphism of Minkowski space `E × ℝ`, space first and time last, that fixes the spatial vectors
orthogonal to `v` and acts on the plane spanned by `v` and the time axis as a hyperbolic rotation.
It sends `(v, 0)` to `(cosh t v, sinh t)` and `(0, 1)` to `(sinh t v, cosh t)`.

See more: standard notion (Lorentz boost)
Convention: an observer at rest is moved in the direction of `v` for `t > 0`; the time axis is the last factor. -/
def boost (v : sphere (0 : E) 1) (t : ℝ) : (E × ℝ) ≃L[ℝ] (E × ℝ) where
  toFun p := (p.1 + ((cosh t - 1) * ⟪(v : E), p.1⟫ + sinh t * p.2) • (v : E),
    sinh t * ⟪(v : E), p.1⟫ + cosh t * p.2)
  invFun p := (p.1 + ((cosh t - 1) * ⟪(v : E), p.1⟫ - sinh t * p.2) • (v : E),
    cosh t * p.2 - sinh t * ⟪(v : E), p.1⟫)
  map_add' p q := by
    ext
    · simp only [Prod.fst_add, Prod.snd_add, inner_add_right]
      module
    · simp only [Prod.fst_add, Prod.snd_add, inner_add_right]
      ring
  map_smul' c p := by
    ext
    · simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_right, smul_eq_mul, RingHom.id_apply]
      module
    · simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_right, smul_eq_mul, RingHom.id_apply]
      ring
  left_inv p := by
    have h := cosh_sq t
    ext
    · simp only [inner_add_right, inner_smul_right, inner_self]
      linear_combination (norm := module) (h * ⟪(v : E), p.1⟫) • (v : E)
    · simp only [inner_add_right, inner_smul_right, inner_self]
      linear_combination p.2 * h
  right_inv p := by
    have h := cosh_sq t
    ext
    · simp only [inner_add_right, inner_smul_right, inner_self]
      linear_combination (norm := module) (h * ⟪(v : E), p.1⟫) • (v : E)
    · simp only [inner_add_right, inner_smul_right, inner_self]
      linear_combination p.2 * h
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem boost_apply (v : sphere (0 : E) 1) (t : ℝ) (p : E × ℝ) :
    boost v t p = (p.1 + ((cosh t - 1) * ⟪(v : E), p.1⟫ + sinh t * p.2) • (v : E),
      sinh t * ⟪(v : E), p.1⟫ + cosh t * p.2) := rfl

private theorem boost_add (v : sphere (0 : E) 1) (s t : ℝ) (p : E × ℝ) :
    boost v (s + t) p = boost v s (boost v t p) := by
  simp only [boost_apply, inner_add_right, inner_smul_right, inner_self, cosh_add, sinh_add]
  ext
  · module
  · ring

private theorem norm_fst_sq (v : sphere (0 : E) 1) (t : ℝ) (p : E × ℝ) :
    ‖(boost v t p).1‖ ^ 2 = ‖p.1‖ ^ 2 - p.2 ^ 2 + (boost v t p).2 ^ 2 := by
  have h := cosh_sq t
  simp only [boost_apply]
  rw [norm_add_sq_real, inner_smul_right, norm_smul, mem_sphere_zero_iff_norm.1 v.2, mul_one,
    norm_eq_abs, sq_abs, real_inner_comm (v : E) p.1]
  linear_combination (⟪(v : E), p.1⟫ ^ 2 - p.2 ^ 2) * h

private theorem snd_pos (v : sphere (0 : E) 1) (t : ℝ) (x : sphere (0 : E) 1) :
    0 < (boost v t (x, 1)).2 := by
  have h := abs_le.1 ((abs_real_inner_le_norm (v : E) x).trans_eq
    (by rw [mem_sphere_zero_iff_norm.1 v.2, mem_sphere_zero_iff_norm.1 x.2, one_mul]))
  have h1 : 0 < cosh t + sinh t := by rw [cosh_add_sinh]; exact exp_pos t
  have h2 : 0 < cosh t - sinh t := by rw [cosh_sub_sinh]; exact exp_pos (-t)
  simp only [boost_apply, mul_one]
  rcases h.2.lt_or_eq with h3 | h3
  · linarith [mul_pos (sub_pos.2 h3) h2, mul_nonneg (neg_le_iff_add_nonneg'.1 h.1) h1.le]
  · rwa [h3, mul_one, add_comm]

/-- The *projective transformation* of the space `E` given by a linear automorphism `A` of Minkowski
space.  A point `x` of `E` stands for the line through `(x, 1)` in Minkowski space, and its image
for the image of this line: the space part of `A (x, 1)`, divided by its time part.

If `A` preserves the quadratic form of Minkowski space, then this maps the open unit ball, the
projective model of hyperbolic space, onto itself by an isometry, and the unit sphere by a Möbius
transformation.

See more: thurston-gt3m-notes p.26
Convention: a point whose image is at infinity is sent to `0`; if `A` preserves the quadratic form, this happens only outside the closed unit ball. -/
def projectiveMap (A : (E × ℝ) ≃L[ℝ] (E × ℝ)) (x : E) : E :=
  (A (x, 1)).2⁻¹ • (A (x, 1)).1

private theorem norm_projectiveMap (v : sphere (0 : E) 1) (t : ℝ) (x : sphere (0 : E) 1) :
    ‖projectiveMap (boost v t) x‖ = 1 := by
  have h := snd_pos v t x
  have h1 := norm_fst_sq v t (x, 1)
  rw [mem_sphere_zero_iff_norm.1 x.2, sub_self, zero_add] at h1
  rw [projectiveMap, norm_smul, norm_inv, norm_eq_abs, abs_of_pos h,
    (sq_eq_sq₀ (norm_nonneg _) h.le).1 h1, inv_mul_cancel₀ h.ne']

private theorem projectiveMap_add (v : sphere (0 : E) 1) (s t : ℝ) (x : sphere (0 : E) 1) :
    projectiveMap (boost v (s + t)) x =
      projectiveMap (boost v s) (projectiveMap (boost v t) x) := by
  have h := (snd_pos v t x).ne'
  have h1 : (projectiveMap (boost v t) x, (1 : ℝ)) = (boost v t (x, 1)).2⁻¹ • boost v t (x, 1) := by
    ext
    · rfl
    · exact (inv_mul_cancel₀ h).symm
  rw [projectiveMap, projectiveMap, h1, map_smul, ← boost_add, Prod.smul_fst, Prod.smul_snd,
    smul_smul, smul_eq_mul, mul_inv, inv_inv, mul_comm _ (boost v (s + t) _).2⁻¹, mul_assoc,
    mul_inv_cancel₀ h, mul_one]

private theorem projectiveMap_zero (v : sphere (0 : E) 1) (x : E) :
    projectiveMap (boost v 0) x = x := by
  simp [projectiveMap, boost_apply]

private theorem continuous_projectiveMap (v : sphere (0 : E) 1) :
    Continuous fun p : ℝ × sphere (0 : E) 1 => projectiveMap (boost v p.1) p.2 := by
  have h : ∀ p : ℝ × sphere (0 : E) 1, sinh p.1 * ⟪(v : E), p.2⟫ + cosh p.1 ≠ 0 := fun p => by
    simpa [boost_apply] using (snd_pos v p.1 p.2).ne'
  simp only [projectiveMap, boost_apply, mul_one]
  fun_prop (disch := assumption)

/-- The *Möbius transformation of the unit sphere* of `E` given by the Lorentz boost of rapidity `t`
in the direction of the unit vector `v`.  The boost permutes the lines of the light cone, and these
correspond to the points of the sphere: the line through `(x, 1)` to the point `x`.  The
transformation is conformal and a homeomorphism of the sphere onto itself.

See more: standard notion (Möbius transformation of the sphere induced by a Lorentz boost)
Convention: the lines of the light cone are cut at height one. -/
def sphereMap (v : sphere (0 : E) 1) (t : ℝ) : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1 where
  toFun x := ⟨projectiveMap (boost v t) x, mem_sphere_zero_iff_norm.2 (norm_projectiveMap v t x)⟩
  invFun x := ⟨projectiveMap (boost v (-t)) x,
    mem_sphere_zero_iff_norm.2 (norm_projectiveMap v (-t) x)⟩
  left_inv x := Subtype.ext <|
    (projectiveMap_add v (-t) t x).symm.trans (by rw [neg_add_cancel, projectiveMap_zero])
  right_inv x := Subtype.ext <|
    (projectiveMap_add v t (-t) x).symm.trans (by rw [add_neg_cancel, projectiveMap_zero])
  continuous_toFun :=
    ((continuous_projectiveMap v).comp (Continuous.prodMk_right t)).subtype_mk _
  continuous_invFun :=
    ((continuous_projectiveMap v).comp (Continuous.prodMk_right (-t))).subtype_mk _

/-- The *one-parameter group of hyperbolic Möbius transformations* of the unit sphere of `E` with
the fixed points `v` and `-v`: at the time `t` it is the transformation given by the Lorentz boost
of rapidity `t` in the direction of `v`.  With growing time it moves every point other than the
two fixed ones away from `-v` towards `v`.

See more: standard notion (one-parameter group of hyperbolic Möbius transformations)
Convention: `v` attracts for positive times; the parameter is the rapidity, by which points of the axis from `-v` to `v` move in hyperbolic space. -/
def sphereFlow (v : sphere (0 : E) 1) : Flow ℝ (sphere (0 : E) 1) where
  toFun t := sphereMap v t
  cont' := (continuous_projectiveMap v).subtype_mk _
  map_add' s t x := Subtype.ext (projectiveMap_add v s t x)
  map_zero' x := Subtype.ext (projectiveMap_zero v x)

end Published2.LorentzBoost
