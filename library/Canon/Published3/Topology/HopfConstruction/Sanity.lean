/-
Tests for the Hopf construction.
-/
import Canon.Published3.Topology.HopfConstruction
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.UnitBall

/-!
# Tests for the Hopf construction

Its values at all points of the join of two spheres, the inverse images of the poles, the bilinear
case with the Hopf map `S³ → S²` and the map of degree two of the circle, and a constant map, for
which the construction is not surjective.
-/

namespace Published3.HopfConstructionSanity

open Metric

open scoped ComplexConjugate

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  (φ : C(sphere (0 : E) 1 × sphere (0 : F) 1, sphere (0 : G) 1))

/-- The radial extension at multiples of unit vectors. -/
theorem radialExtension_smul (u : sphere (0 : E) 1) (v : sphere (0 : F) 1) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : radialExtension φ (a • u.1) (b • v.1) = (a * b) • (φ (u, v)).1 := by
  rcases ha.eq_or_lt with rfl | ha
  · simp [radialExtension]
  rcases hb.eq_or_lt with rfl | hb
  · simp [radialExtension]
  have hu := norm_eq_of_mem_sphere u
  have hv := norm_eq_of_mem_sphere v
  have h : a • u.1 ≠ 0 ∧ b • v.1 ≠ 0 :=
    ⟨smul_ne_zero ha.ne' (norm_ne_zero_iff.1 (by simp)),
      smul_ne_zero hb.ne' (norm_ne_zero_iff.1 (by simp))⟩
  rw [radialExtension, dif_pos h]
  simp only [norm_smul, hu, hv, mul_one, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le,
    NormedSpace.normalize_smul_of_pos ha, NormedSpace.normalize_smul_of_pos hb,
    NormedSpace.normalize_eq_self_of_norm_eq_one hu,
    NormedSpace.normalize_eq_self_of_norm_eq_one hv]

/-- The value at the point `(a u, b v)` of the join, for unit vectors `u` and `v` and `a, b ≥ 0`
with `a² + b² = 1`. -/
theorem apply_join (u : sphere (0 : E) 1) (v : sphere (0 : F) 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (p : sphere (0 : WithLp 2 (E × F)) 1) (hp : p.1 = WithLp.toLp 2 (a • u.1, b • v.1)) :
    (hopfConstruction φ p).1 =
      WithLp.toLp 2 ((2 * a * b) • (φ (u, v)).1, b ^ 2 - a ^ 2) := by
  change WithLp.toLp 2 _ = _
  rw [hp, WithLp.toLp_fst, WithLp.toLp_snd, radialExtension_smul φ u v ha hb, smul_smul, mul_assoc,
    norm_smul, norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one, mul_one,
    Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- The norms of the two components of a point of the join. -/
theorem norm_sq_add_norm_sq (p : sphere (0 : WithLp 2 (E × F)) 1) :
    ‖p.1.fst‖ ^ 2 + ‖p.1.snd‖ ^ 2 = 1 := by
  rw [← WithLp.prod_norm_sq_eq_of_L2, norm_eq_of_mem_sphere p, one_pow]

/-- Exactly the first sphere goes to the lower pole. -/
theorem apply_eq_neg_one_iff (p : sphere (0 : WithLp 2 (E × F)) 1) :
    (hopfConstruction φ p).1 = WithLp.toLp 2 (0, -1) ↔ p.1.snd = 0 := by
  have hp := norm_sq_add_norm_sq p
  constructor
  · intro h
    have h₂ : ‖p.1.snd‖ ^ 2 - ‖p.1.fst‖ ^ 2 = -1 := congrArg WithLp.snd h
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
  · intro h
    change WithLp.toLp 2 (_, _) = _
    rw [h, norm_zero] at hp ⊢
    rw [radialExtension, dif_neg fun h' => h'.2 rfl, smul_zero]
    congr 2
    linarith

/-- Exactly the second sphere goes to the upper pole. -/
theorem apply_eq_one_iff (p : sphere (0 : WithLp 2 (E × F)) 1) :
    (hopfConstruction φ p).1 = WithLp.toLp 2 (0, 1) ↔ p.1.fst = 0 := by
  have hp := norm_sq_add_norm_sq p
  constructor
  · intro h
    have h₂ : ‖p.1.snd‖ ^ 2 - ‖p.1.fst‖ ^ 2 = 1 := congrArg WithLp.snd h
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
  · intro h
    change WithLp.toLp 2 (_, _) = _
    rw [h, norm_zero] at hp ⊢
    rw [radialExtension, dif_neg fun h' => h'.1 rfl, smul_zero]
    congr 2
    linarith

/-- If `φ` is the restriction of a bilinear map `B`, the construction is
`(x, y) ↦ (2 B(x, y), ‖y‖² - ‖x‖²)`. -/
theorem apply_of_bilinear (B : E →ₗ[ℝ] F →ₗ[ℝ] G) (hB : ∀ u v, (φ (u, v)).1 = B u.1 v.1)
    (p : sphere (0 : WithLp 2 (E × F)) 1) :
    (hopfConstruction φ p).1 =
      WithLp.toLp 2 ((2 : ℝ) • B p.1.fst p.1.snd, ‖p.1.snd‖ ^ 2 - ‖p.1.fst‖ ^ 2) := by
  have h : radialExtension φ p.1.fst p.1.snd = B p.1.fst p.1.snd := by
    unfold radialExtension
    split_ifs with h
    · conv_rhs => rw [← NormedSpace.norm_smul_normalize p.1.fst,
        ← NormedSpace.norm_smul_normalize p.1.snd]
      rw [hB, map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm]
    · rcases not_and_or.1 h with h | h <;> simp [not_not.1 h]
  change WithLp.toLp 2 (_, _) = _
  rw [h]

/-- The *Hopf map* `S³ → S²`: for `φ(u, v) = u v̄` the construction is
`(z, w) ↦ (2 z w̄, |w|² - |z|²)`. -/
theorem hopf_map (φ : C(sphere (0 : ℂ) 1 × sphere (0 : ℂ) 1, sphere (0 : ℂ) 1))
    (hφ : ∀ u v, (φ (u, v)).1 = u.1 * conj v.1) (p : sphere (0 : WithLp 2 (ℂ × ℂ)) 1) :
    (hopfConstruction φ p).1 =
      WithLp.toLp 2 (2 * (p.1.fst * conj p.1.snd), ‖p.1.snd‖ ^ 2 - ‖p.1.fst‖ ^ 2) := by
  rw [apply_of_bilinear φ ((LinearMap.mul ℝ ℂ).compl₂ Complex.conjLIE.toLinearMap) hφ,
    Complex.real_smul]
  rfl

/-- The multiplication of `S⁰ = {1, -1}` gives the map `(x, y) ↦ (2 x y, y² - x²)` of the circle,
which winds twice around it. -/
theorem zero_sphere (φ : C(sphere (0 : ℝ) 1 × sphere (0 : ℝ) 1, sphere (0 : ℝ) 1))
    (hφ : ∀ u v, (φ (u, v)).1 = u.1 * v.1) (p : sphere (0 : WithLp 2 (ℝ × ℝ)) 1) :
    (hopfConstruction φ p).1 =
      WithLp.toLp 2 (2 * (p.1.fst * p.1.snd), p.1.snd ^ 2 - p.1.fst ^ 2) := by
  rw [apply_of_bilinear φ (LinearMap.mul ℝ ℝ) hφ, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]
  rfl

/-- For a constant map with value `c` the point `(-c, 0)` is no value. -/
theorem const_ne (c : sphere (0 : G) 1) (p : sphere (0 : WithLp 2 (E × F)) 1) :
    (hopfConstruction (.const (sphere (0 : E) 1 × sphere (0 : F) 1) c) p).1 ≠
      WithLp.toLp 2 (-c.1, 0) := by
  intro h
  have h₁ : (2 : ℝ) • radialExtension _ p.1.fst p.1.snd = -c.1 := congrArg WithLp.fst h
  unfold radialExtension at h₁
  have hc : c.1 ≠ 0 := norm_ne_zero_iff.1 (by simp)
  split_ifs at h₁ with h'
  · rw [smul_smul, ContinuousMap.const_apply, ← neg_one_smul ℝ c.1] at h₁
    have h₂ := smul_left_injective ℝ hc h₁
    have h₃ := mul_nonneg (norm_nonneg p.1.fst) (norm_nonneg p.1.snd)
    linarith
  · rw [smul_zero] at h₁
    exact hc (neg_eq_zero.1 h₁.symm)

end Published3.HopfConstructionSanity
