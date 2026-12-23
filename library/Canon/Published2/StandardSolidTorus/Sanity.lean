/-
Tests for the standard solid torus in Euclidean 3-space.
-/
import Canon.Knot.Peripheral
import Canon.Lemmas.Knot.StandardTube
import Canon.Published2.StandardSolidTorus
import Canon.Published2.Torus.Revolution

/-!
# Tests for the standard solid torus

The solid torus in coordinates; it is a tube of the round circle, parametrized by `S¹ × D²`; the
trefoil lies on the boundary of the solid torus of radii `2` and `1`, outside every thinner one; the
origin lies outside.
-/

namespace Published2.StandardSolidTorusSanity

open StandardSolidTorus

/-- Value. The points of the solid torus are those whose distances `ρ` from the vertical axis and
`|x₂|` from the horizontal plane satisfy `(ρ - R)² + x₂² ≤ r²`. -/
theorem mem_solidTorus_iff {R r : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r) (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ solidTorus R r ↔ (√(x 0 ^ 2 + x 1 ^ 2) - R) ^ 2 + x 2 ^ 2 ≤ r ^ 2 := by
  have hcpt : IsCompact {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ = R ∧ x 2 = 0} := by
    have h : {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ = R ∧ x 2 = 0} =
        Metric.sphere 0 R ∩ {x | x 2 = 0} := by
      ext y; simp
    rw [h]
    exact (isCompact_sphere _ _).inter_right (isClosed_eq (by fun_prop) continuous_const)
  have hmem : x ∈ solidTorus R r ↔ ∃ c : EuclideanSpace ℝ (Fin 3),
      (‖c‖ = R ∧ c 2 = 0) ∧ dist x c ≤ r := by
    rw [solidTorus, hcpt.cthickening_eq_biUnion_closedBall hr]
    simp only [Set.mem_iUnion, Metric.mem_closedBall, Set.mem_ofPred_eq, exists_prop]
  have hdist (c : EuclideanSpace ℝ (Fin 3)) (hc : c 2 = 0) :
      dist x c ^ 2 = (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 + x 2 ^ 2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
    simp [Real.dist_eq, sq_abs, hc]
  have hnorm (c : EuclideanSpace ℝ (Fin 3)) (hc : c 2 = 0) :
      ‖c‖ ^ 2 = c 0 ^ 2 + c 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [hc]
  have hs : √(x 0 ^ 2 + x 1 ^ 2) ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ √(x 0 ^ 2 + x 1 ^ 2) := Real.sqrt_nonneg _
  rw [hmem]
  constructor
  · rintro ⟨c, ⟨hc1, hc2⟩, hd⟩
    have h1 : dist x c ^ 2 ≤ r ^ 2 := by gcongr
    rw [hdist c hc2] at h1
    have h2 := hnorm c hc2
    rw [hc1] at h2
    have h3 : x 0 * c 0 + x 1 * c 1 ≤ √(x 0 ^ 2 + x 1 ^ 2) * R := by
      refine le_of_abs_le (abs_le_of_sq_le_sq ?_ (by positivity))
      rw [mul_pow, hs, h2]
      nlinarith [sq_nonneg (x 0 * c 1 - x 1 * c 0)]
    nlinarith
  · intro h
    obtain ⟨c, hc2, hcR, hd⟩ : ∃ c : EuclideanSpace ℝ (Fin 3), c 2 = 0 ∧ c 0 ^ 2 + c 1 ^ 2 = R ^ 2 ∧
        x 0 * c 0 + x 1 * c 1 = √(x 0 ^ 2 + x 1 ^ 2) * R := by
      rcases hs0.eq_or_lt with h0 | h0
      · refine ⟨!₂[R, 0, 0], by simp, by simp, ?_⟩
        have hx : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
        rw [← h0]
        simp [hx]
      · refine ⟨!₂[R * x 0 / √(x 0 ^ 2 + x 1 ^ 2), R * x 1 / √(x 0 ^ 2 + x 1 ^ 2), 0],
          by simp, ?_, ?_⟩
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [div_pow, div_pow, ← add_div, mul_pow, mul_pow, ← mul_add, mul_div_assoc, hs,
            div_self (hs ▸ (pow_pos h0 2).ne'), mul_one]
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          field_simp
          rw [hs]
    refine ⟨c, ⟨?_, hc2⟩, ?_⟩
    · rw [← sq_eq_sq₀ (norm_nonneg _) hR, hnorm c hc2, hcR]
    · refine (sq_le_sq₀ dist_nonneg hr).1 ?_
      rw [hdist c hc2]
      nlinarith

/-- The tube of radius `r` around the circle of radius `R` fills the solid torus. -/
private theorem range_tube {R r : ℝ} (hr : 0 < r) (hR : r < R) :
    (Set.range fun p : Circle × Metric.closedBall (0 : ℂ) 1 =>
      (!₂[(R + r * (p.2 : ℂ).re) * (p.1 : ℂ).re, (R + r * (p.2 : ℂ).re) * (p.1 : ℂ).im,
        r * (p.2 : ℂ).im] : EuclideanSpace ℝ (Fin 3))) = solidTorus R r := by
  ext x
  rw [mem_solidTorus_iff (hr.trans hR).le hr.le]
  constructor
  · rintro ⟨⟨w, u⟩, rfl⟩
    have hw := Knot.circle_re_sq_add_im_sq w
    have hu := Knot.closedBall_re_sq_add_im_sq_le u
    have h0 : 0 ≤ R + r * (u : ℂ).re := by nlinarith [(Knot.closedBall_re_bounds u).1]
    have h1 : √(((R + r * (u : ℂ).re) * (w : ℂ).re) ^ 2 + ((R + r * (u : ℂ).re) * (w : ℂ).im) ^ 2) =
        R + r * (u : ℂ).re := by
      rw [mul_pow, mul_pow, ← mul_add, hw, mul_one, Real.sqrt_sq h0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h1]
    nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg r)]
  · intro h
    have hs : √(x 0 ^ 2 + x 1 ^ 2) ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt (by positivity)
    have hs0 : 0 < √(x 0 ^ 2 + x 1 ^ 2) := by
      refine (Real.sqrt_nonneg _).lt_of_ne fun h0 => ?_
      rw [← h0] at h
      nlinarith [sq_nonneg (x 2)]
    set ρ := √(x 0 ^ 2 + x 1 ^ 2)
    have hw : (⟨x 0 / ρ, x 1 / ρ⟩ : ℂ) ∈ Submonoid.unitSphere ℂ := by
      rw [SetLike.mem_coe.symm, Submonoid.coe_unitSphere, mem_sphere_zero_iff_norm,
        ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
      field_simp
      linarith
    have hu : (⟨(ρ - R) / r, x 2 / r⟩ : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm,
        Complex.normSq_mk]
      field_simp
      linarith
    refine ⟨(⟨_, hw⟩, ⟨_, hu⟩), ?_⟩
    ext i
    fin_cases i <;> simp <;> field_simp <;> ring

/-- Link. The solid torus is the torus of revolution of the same radii together with its inside,
where the defining function of this torus is negative. -/
theorem mem_solidTorus_iff_equation_nonpos {R r : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r)
    (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ solidTorus R r ↔ TorusOfRevolution.equation R r x ≤ 0 :=
  (mem_solidTorus_iff hR hr x).trans sub_nonpos.symm

/-- Property. For `0 < r < R` the solid torus is a solid torus: it is the image of a tube of the
circle of radius `R`, an embedding of `S¹ × D²` whose core is this circle. -/
theorem exists_isTube {R r : ℝ} (hr : 0 < r) (hR : r < R) :
    ∃ ν : Circle × Metric.closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 3),
      Knot.IsTube {x | ‖x‖ = R ∧ x 2 = 0} ν ∧ Set.range ν = solidTorus R r := by
  refine ⟨_, ⟨?_, ?_, ?_⟩, range_tube hr hR⟩
  · refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
    · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i <;> simp <;> fun_prop
    · rintro ⟨w, u⟩ ⟨w', u'⟩ h
      have h0 : (R + r * (u : ℂ).re) * (w : ℂ).re = (R + r * (u' : ℂ).re) * (w' : ℂ).re :=
        congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
      have h1 : (R + r * (u : ℂ).re) * (w : ℂ).im = (R + r * (u' : ℂ).re) * (w' : ℂ).im :=
        congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
      have h2 : r * (u : ℂ).im = r * (u' : ℂ).im :=
        congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
      have hu : 0 < R + r * (u : ℂ).re := by nlinarith [(Knot.closedBall_re_bounds u).1]
      have hu' : 0 < R + r * (u' : ℂ).re := by nlinarith [(Knot.closedBall_re_bounds u').1]
      have h3 : R + r * (u : ℂ).re = R + r * (u' : ℂ).re := by
        rw [← sq_eq_sq₀ hu.le hu'.le]
        linear_combination (R + r * (u' : ℂ).re) ^ 2 * Knot.circle_re_sq_add_im_sq w' -
          (R + r * (u : ℂ).re) ^ 2 * Knot.circle_re_sq_add_im_sq w +
          ((R + r * (u : ℂ).re) * (w : ℂ).re + (R + r * (u' : ℂ).re) * (w' : ℂ).re) * h0 +
          ((R + r * (u : ℂ).re) * (w : ℂ).im + (R + r * (u' : ℂ).re) * (w' : ℂ).im) * h1
      rw [h3] at h0 h1
      exact Prod.ext (Circle.ext (Complex.ext (mul_left_cancel₀ hu'.ne' h0)
        (mul_left_cancel₀ hu'.ne' h1))) (Subtype.ext (Complex.ext
        (mul_left_cancel₀ hr.ne' (add_left_cancel h3)) (mul_left_cancel₀ hr.ne' h2)))
  · ext x
    have hn : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp
    constructor
    · rintro ⟨⟨w, u⟩, hu, rfl⟩
      have hu : (u : ℂ) = 0 := hu
      have hw := Knot.circle_re_sq_add_im_sq w
      refine ⟨?_, by simp [hu]⟩
      rw [← sq_eq_sq₀ (norm_nonneg _) (hr.trans hR).le, hn]
      simp only [hu, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.zero_re,
        Complex.zero_im, mul_zero, add_zero]
      linear_combination R ^ 2 * hw
    · rintro ⟨hx, hx2⟩
      have hR0 : 0 < R := hr.trans hR
      have hw : (⟨x 0 / R, x 1 / R⟩ : ℂ) ∈ Submonoid.unitSphere ℂ := by
        rw [SetLike.mem_coe.symm, Submonoid.coe_unitSphere, mem_sphere_zero_iff_norm,
          ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
        field_simp
        rw [hx, hx2] at hn
        linarith
      refine ⟨(⟨_, hw⟩, ⟨0, by simp⟩), rfl, ?_⟩
      ext i
      fin_cases i <;> simp [hx2] <;> field_simp
  · rw [range_tube hr hR]
    exact Metric.cthickening_mem_nhdsSet _ hr

/-- Example. The standard tube of the unit circle, of radius `1/2`, fills the standard solid torus
of radii `1` and `1/2`. -/
theorem range_standardTube : Set.range Knot.standardTube = solidTorus 1 (1 / 2) := by
  rw [← range_tube (by norm_num) (by norm_num)]
  congr 1
  ext p i
  fin_cases i <;> simp [Knot.standardTube, div_eq_inv_mul]

/-- Example. The trefoil `((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)` lies in the solid
torus of radii `2` and `1`, and none of its points lies in a thinner solid torus around the same
circle: it is a curve on the boundary torus. -/
theorem trefoil_mem_solidTorus_iff {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    !₂[(2 + Real.cos (3 * t)) * Real.cos (2 * t), (2 + Real.cos (3 * t)) * Real.sin (2 * t),
      Real.sin (3 * t)] ∈ solidTorus 2 r ↔ 1 ≤ r := by
  rw [mem_solidTorus_iff zero_le_two hr]
  have h0 : 0 ≤ 2 + Real.cos (3 * t) := by linarith [Real.neg_one_le_cos (3 * t)]
  have h1 : √(((2 + Real.cos (3 * t)) * Real.cos (2 * t)) ^ 2 +
      ((2 + Real.cos (3 * t)) * Real.sin (2 * t)) ^ 2) = 2 + Real.cos (3 * t) := by
    rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq h0]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h1, add_sub_cancel_left,
    Real.cos_sq_add_sin_sq]
  exact one_le_sq_iff₀ hr

/-- Non-example. The origin, the centre of the hole, lies outside the solid torus for `r < R`. -/
theorem zero_notMem_solidTorus {R r : ℝ} (hr : 0 ≤ r) (hR : r < R) : 0 ∉ solidTorus R r := by
  rw [mem_solidTorus_iff (hr.trans hR.le) hr]
  simp only [PiLp.zero_apply]
  norm_num
  nlinarith

end Published2.StandardSolidTorusSanity
