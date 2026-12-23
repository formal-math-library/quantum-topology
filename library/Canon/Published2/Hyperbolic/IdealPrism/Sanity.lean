/-
Tests for `Canon.Published2.Hyperbolic.IdealPrism`: ideal prisms and their sectors.
-/
import Canon.Hyperbolic.ShapeParameter
import Canon.Lemmas.Hyperbolic.PicardVolumeExact
import Canon.Lemmas.Hyperbolic.ShapeParameter
import Canon.Lemmas.Links2.Hyperbolic.Hull
import Canon.Lemmas.Links2.Hyperbolic.RegularPolygon
import Canon.Published2.Hyperbolic.Drum.Sanity
import Canon.Published2.Hyperbolic.IdealCone.Sanity
import Canon.Published2.Hyperbolic.IdealPrism

/-!
# Tests for ideal prisms

In these tests `root n` is the vertex `exp (2πi / n)` of the lower base, next to the vertex `1`.

* The dihedral angle at the edges of the bases is `α` (`arg_shapeParameter_base`), and at the other
  edges it is `π - 2α` (`arg_shapeParameter_side`).
* The prism is the union of the `n` rotated copies of its sector (`mem_idealPrism_iff_exists`).
* The region `Q` is the infinite cone over a side of the prism, without one of its faces
  (`quadrilateralCone_eq`), and it has the volume of the sector (`volume_quadrilateralCone`).
* The regular drum is a prism (`idealPrism_eq_regularDrum`).
-/

namespace Published2.Hyperbolic.IdealPrismSanity

open _root_.Hyperbolic Real MeasureTheory RegularPolygon
open scoped MatrixGroups OnePoint Pointwise

variable {n : ℕ} {α : ℝ}

/-! ### The distance of the bases -/

theorem sin_sub_pos (hn : 3 ≤ n) (h1 : π / n < α) (h2 : α < π / 2) :
    0 < sin (α - π / n) ∧ sin (α - π / n) < sin (α + π / n) := by
  obtain ⟨hs, hc, h0⟩ := sin_pos_of_three_le hn
  refine ⟨sin_pos_of_pos_of_lt_pi (by linarith) (by linarith), ?_⟩
  have : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith, h2⟩
  rw [sin_sub, sin_add]
  nlinarith

/-- The ratio of the radii of the two bases. -/
theorem exp_prismHeight (hn : 3 ≤ n) (h1 : π / n < α) (h2 : α < π / 2) :
    exp (prismHeight n α) = sin (α + π / n) / sin (α - π / n) := by
  obtain ⟨h3, h4⟩ := sin_sub_pos hn h1 h2
  exact exp_log (div_pos (h3.trans h4) h3)

/-- The two bases are at a positive distance. -/
theorem prismHeight_pos (hn : 3 ≤ n) (h1 : π / n < α) (h2 : α < π / 2) : 0 < prismHeight n α := by
  obtain ⟨h3, h4⟩ := sin_sub_pos hn h1 h2
  exact log_pos ((one_lt_div h3).2 h4)

/-- The relation between the angle at the bases and their distance. -/
theorem tanh_prismHeight (hn : 3 ≤ n) (h1 : π / n < α) (h2 : α < π / 2) :
    tanh (prismHeight n α / 2) * tan α = tan (π / n) := by
  obtain ⟨hs, hc, h0⟩ := sin_pos_of_three_le hn
  obtain ⟨h3, h4⟩ := sin_sub_pos hn h1 h2
  have h5 : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith, h2⟩
  have h6 : 0 < sin α := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h7 : exp (prismHeight n α / 2) ^ 2 = sin (α + π / n) / sin (α - π / n) := by
    rw [← exp_prismHeight hn h1 h2, ← exp_nat_mul]
    ring_nf
  have h8 := exp_pos (prismHeight n α / 2)
  rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, exp_neg, tan_eq_sin_div_cos, tan_eq_sin_div_cos]
  generalize exp (prismHeight n α / 2) = E at *
  rw [eq_div_iff h3.ne', sin_add, sin_sub] at h7
  field_simp
  linear_combination h7

/-! ### The dihedral angles -/

/-- The ratio of the radii of the bases in terms of `exp (i π / n)` and `exp (i α)`. -/
theorem exp_prismHeight_mul (hn : 3 ≤ n) (h1 : π / n < α) (h2 : α < π / 2) :
    (exp (prismHeight n α) : ℂ) * (Complex.exp (α * Complex.I) ^ 2 - root n) =
      root n * Complex.exp (α * Complex.I) ^ 2 - 1 := by
  have h3 : (sin (α - π / n) : ℂ) ≠ 0 := by exact_mod_cast (sin_sub_pos hn h1 h2).1.ne'
  have h4 := exp_sq_sub_exp_sq α (π / n)
  have h5 := exp_sq_sub_exp_sq α (-(π / n))
  have h6 : Complex.exp ((-(π / n) : ℝ) * Complex.I) *
      Complex.exp ((π / n : ℝ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    simp
  rw [exp_prismHeight hn h1 h2, root_eq, h4]
  rw [sub_neg_eq_add] at h5
  generalize Complex.exp ((-(π / n) : ℝ) * Complex.I) = x' at *
  generalize Complex.exp ((π / n : ℝ) * Complex.I) = x at *
  generalize Complex.exp (α * Complex.I) = y at *
  rw [Complex.ofReal_div, ← mul_assoc, div_mul_cancel₀ _ h3]
  linear_combination -x ^ 2 * h5 - (sin (α + π / n) * 2 * Complex.I * y * x + x' * x + 1) * h6

/-- The points `exp (2πi / n)`, `1`, `-1` and `exp (2iα)` of the unit circle are distinct. -/
theorem ne_zero_of_lt (hn : 3 ≤ n) (h1 : π / n < α) (h2 : α < π / 2) :
    1 - root n ≠ 0 ∧ 1 + root n ≠ 0 ∧ Complex.exp (α * Complex.I) ^ 2 - root n ≠ 0 := by
  obtain ⟨hs, hc, h0⟩ := sin_pos_of_three_le hn
  have hc' : (cos (π / n) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hs' : (sin (π / n) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hd : (sin (α - π / n) : ℂ) ≠ 0 := by exact_mod_cast (sin_sub_pos hn h1 h2).1.ne'
  have h6 := exp_sq_sub_exp_sq 0 (π / n)
  rw [zero_sub, sin_neg, Complex.ofReal_neg, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    one_pow] at h6
  rw [root_eq, h6, one_add_exp_sq, exp_sq_sub_exp_sq]
  exact ⟨mul_ne_zero (neg_ne_zero.2 hs') (by simp), mul_ne_zero hc' (by simp),
    mul_ne_zero hd (by simp)⟩

/-- **The dihedral angle at the edges of a base is `α`**: at the edge from `1` to `exp (2πi / n)`
this is the angle between the side and the base. -/
theorem arg_shapeParameter_base (hn : 3 ≤ n) (h1 : π / n < α) (h2 : α < π / 2) :
    (shapeParameter ![((1 : ℂ) : OnePoint ℂ), (root n : OnePoint ℂ),
      ((exp (prismHeight n α) : ℂ) : OnePoint ℂ), ((root n ^ 2 : ℂ) : OnePoint ℂ)]).arg = α := by
  obtain ⟨hs, hc, h0⟩ := sin_pos_of_three_le hn
  obtain ⟨k1, k2, k3⟩ := ne_zero_of_lt hn h1 h2
  have hα : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith, h2⟩
  have h3 := exp_prismHeight_mul hn h1 h2
  have h4 := one_add_exp_sq α
  have h5 := one_add_exp_sq (π / n)
  have h6 : root n ≠ 0 := Complex.exp_ne_zero _
  have h8 : shapeParameter ![((1 : ℂ) : OnePoint ℂ), (root n : OnePoint ℂ),
      ((exp (prismHeight n α) : ℂ) : OnePoint ℂ), ((root n ^ 2 : ℂ) : OnePoint ℂ)] =
      (cos α / (2 * cos (π / n) ^ 2) : ℝ) * Complex.exp (α * Complex.I) := by
    simp only [shapeParameter, Matrix.cons_val, idealBracket_coe_coe]
    have h7 := root_eq n
    rw [← h7] at h5
    generalize Complex.exp ((π / n : ℝ) * Complex.I) = x at *
    generalize Complex.exp (α * Complex.I) = y at *
    generalize root n = w at *
    have hc' : (cos (π / n) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    have k4 : (w - (exp (prismHeight n α) : ℂ)) * (y ^ 2 - w) = (1 - w) * (1 + w) := by
      linear_combination -h3
    have k5 : w - (exp (prismHeight n α) : ℂ) ≠ 0 :=
      left_ne_zero_of_mul (k4 ▸ mul_ne_zero k1 k2)
    have k6 : 1 - w ^ 2 = (1 - w) * (1 + w) := by ring
    have k7 : (1 - (exp (prismHeight n α) : ℂ)) * (y ^ 2 - w) = (1 - w) * (1 + y ^ 2) := by
      linear_combination -h3
    rw [k6, div_eq_iff (mul_ne_zero (mul_ne_zero k1 k2) k5)]
    refine mul_right_cancel₀ k3 ?_
    calc _ = (w - w ^ 2) * ((1 - (exp (prismHeight n α) : ℂ)) * (y ^ 2 - w)) := by ring
      _ = (cos α / (2 * cos (π / n) ^ 2) : ℝ) * y * (1 - w) * (1 + w) * ((1 - w) * (1 + w)) := by
        rw [k7, h4, h5, h7]
        push_cast
        push_cast at hc'
        field_simp
      _ = _ := by
        linear_combination -((cos α / (2 * cos (π / n) ^ 2) : ℝ) * y * (1 - w) * (1 + w)) * k4
  rw [h8, Complex.arg_real_mul _ (by positivity), Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I]
  exact ⟨by linarith, by linarith⟩

/-- **The dihedral angle between two neighbouring sides is `β = π - 2α`.** -/
theorem arg_shapeParameter_side (hn : 3 ≤ n) (h1 : π / n < α) (h2 : α < π / 2) :
    (shapeParameter ![((1 : ℂ) : OnePoint ℂ), ((exp (prismHeight n α) : ℂ) : OnePoint ℂ),
      (((root n)⁻¹ : ℂ) : OnePoint ℂ), (root n : OnePoint ℂ)]).arg = π - 2 * α := by
  obtain ⟨-, -, h0⟩ := sin_pos_of_three_le hn
  obtain ⟨k1, k2, k3⟩ := ne_zero_of_lt hn h1 h2
  have h3 := exp_prismHeight_mul hn h1 h2
  have h6 : root n ≠ 0 := Complex.exp_ne_zero _
  have hy := Complex.exp_ne_zero (α * Complex.I)
  have h8 : shapeParameter ![((1 : ℂ) : OnePoint ℂ), ((exp (prismHeight n α) : ℂ) : OnePoint ℂ),
      (((root n)⁻¹ : ℂ) : OnePoint ℂ), (root n : OnePoint ℂ)] =
      -(Complex.exp (α * Complex.I) ^ 2)⁻¹ := by
    simp only [shapeParameter, Matrix.cons_val, idealBracket_coe_coe]
    generalize Complex.exp (α * Complex.I) = y at *
    generalize root n = w at *
    have k4 : ((exp (prismHeight n α) : ℂ) - w⁻¹) * (w * (y ^ 2 - w)) =
        -(y ^ 2 * ((1 - w) * (1 + w))) := by
      field_simp
      linear_combination w * h3
    have k5 : (exp (prismHeight n α) : ℂ) - w⁻¹ ≠ 0 :=
      left_ne_zero_of_mul (k4 ▸ neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 hy) (mul_ne_zero k1 k2)))
    rw [div_eq_iff (mul_ne_zero k1 k5)]
    refine mul_right_cancel₀ (mul_ne_zero h6 k3) ?_
    have k6 : ((exp (prismHeight n α) : ℂ) - w) * (y ^ 2 - w) = w ^ 2 - 1 := by
      linear_combination h3
    calc _ = (w * (1 - w⁻¹)) * (((exp (prismHeight n α) : ℂ) - w) * (y ^ 2 - w)) := by ring
      _ = -(y ^ 2)⁻¹ * (1 - w) * -(y ^ 2 * ((1 - w) * (1 + w))) := by
        rw [k6]
        field_simp
        ring
      _ = _ := by rw [← k4]; ring
  have h9 : -(Complex.exp (α * Complex.I) ^ 2)⁻¹ = Complex.exp ((π - 2 * α : ℝ) * Complex.I) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_neg, neg_eq_neg_one_mul, ← Complex.exp_pi_mul_I,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h8, h9, Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I]
  exact ⟨by linarith, by linarith⟩

/-! ### The regular drum -/

/-- **The regular drum is the prism whose sides are ideal squares.** -/
theorem idealPrism_eq_regularDrum (hn : 3 ≤ n) :
    idealPrism n (arccos (cos (π / n) / √2)) = regularDrum n := by
  obtain ⟨hs, hc, h0⟩ := sin_pos_of_three_le hn
  have hc1 := cos_le_one (π / n)
  have h2 : cos (π / n) / √2 < cos (π / n) := div_lt_self hc one_lt_sqrt_two
  have h3 : cos (arccos (cos (π / n) / √2)) = cos (π / n) / √2 :=
    cos_arccos (by linarith [div_pos hc (sqrt_pos.2 two_pos)]) (by linarith)
  have h4 : π / n < arccos (cos (π / n) / √2) := by
    by_contra h
    have := cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _)
      (by linarith [div_le_self pi_pos.le (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ n)])
      (not_lt.1 h)
    linarith
  have h5 : arccos (cos (π / n) / √2) < π / 2 := arccos_lt_pi_div_two.2 (by positivity)
  have h : prismHeight n (arccos (cos (π / n) / √2)) = regularDrumHeight n := by
    refine (DrumSanity.sq_exp_sub_one_iff (by omega) (prismHeight_pos hn h4 h5)).1 ?_
    have h6 := (sin_sub_pos hn h4 h5).1
    rw [exp_prismHeight hn h4 h5]
    generalize arccos (cos (π / n) / √2) = a at *
    have h7 : 2 * cos a ^ 2 = cos (π / n) ^ 2 := by
      rw [h3, div_pow, sq_sqrt zero_le_two]
      ring
    generalize π / (n : ℝ) = c at *
    have h8 := sin_sq a
    have h9 := sin_sq c
    rw [div_sub_one h6.ne', div_pow, mul_div_assoc', div_eq_div_iff (by positivity) h6.ne',
      sin_add, sin_sub]
    linear_combination (sin a * cos c - cos a * sin c) * (4 * sin c ^ 2 * h7 -
      4 * sin c ^ 2 * cos c ^ 2 * h8 + 4 * sin c ^ 2 * cos a ^ 2 * h9)
  rw [idealPrism, regularDrum, h]
  congr 1
  ext x
  constructor
  · rintro ⟨v, hv, rfl | rfl⟩
    · exact ⟨v, .inl hv, rfl⟩
    · exact ⟨_, .inr ⟨v, hv, rfl⟩, rfl⟩
  · rintro ⟨_, hv | ⟨v, hv, rfl⟩, rfl⟩
    · exact ⟨_, hv, .inl rfl⟩
    · exact ⟨v, hv, .inr rfl⟩

/-! ### The sector and the cones -/

/-- The vertices of the triangle, as points of hyperbolic space and of the plane at infinity. -/
theorem sectorTriangle_eq (n : ℕ) (s : ℝ) : ∃ T : Set (UpperHalfSpace ⊕ ℂ),
    sectorTriangle n s = finitePoint '' T ∧
      lift '' T = (((exp s : ℂ) * ·) '' {0, 1, root n}) ×ˢ {exp s ^ 2} := by
  refine ⟨{Sum.inl (.mk 0 (exp s) (exp_pos s)), Sum.inr (exp s : ℂ), Sum.inr (exp s * root n)},
    ?_, ?_⟩
  · simp [Set.image_insert_eq, finitePoint, sectorTriangle, root]
  · rw [Set.prod_singleton]
    have h' : Complex.normSq (Complex.exp s) = exp s * exp s := by
      rw [← Complex.ofReal_exp, Complex.normSq_ofReal]
    simp [Set.image_insert_eq, lift, normSq_root, h', sq]

/-- The sector as a region of the upper half-space. -/
theorem mem_prismSector_iff (hn : 3 ≤ n) (h1 : π / n < α) (h2 : α < π / 2) (p : UpperHalfSpace) :
    p ∈ prismSector n α ↔
      (1 ≤ Complex.normSq p.z + p.t ^ 2 ∧
        Complex.normSq p.z + p.t ^ 2 ≤ exp (prismHeight n α) ^ 2) ∧
      p.z ∈ wedge n ∧ level n p.z ≤
        (Complex.normSq p.z + p.t ^ 2 + exp (prismHeight n α)) / (1 + exp (prismHeight n α)) := by
  obtain ⟨T₁, hT₁, hl₁⟩ := sectorTriangle_eq n 0
  obtain ⟨T₂, hT₂, hl₂⟩ := sectorTriangle_eq n (prismHeight n α)
  have h3 : 1 < exp (prismHeight n α) := one_lt_exp_iff.2 (prismHeight_pos hn h1 h2)
  rw [prismSector, hT₁, hT₂, ← Set.image_union, mem_hull_iff, Set.image_union, hl₁, hl₂]
  simp only [exp_zero, Complex.ofReal_one, one_mul, Set.image_id', one_pow]
  rw [lift, Sum.elim_inl, mem_convexHull_frustum_iff h3]
  refine and_congr_right fun h => exists_mem_triangle_iff hn (div_pos ?_ ?_)
  · linarith [h.1]
  · linarith

/-- The infinite cones over the triangles that bound the sector. -/
theorem mem_hull_sectorTriangle_iff (hn : 3 ≤ n) (s : ℝ) (p : UpperHalfSpace) :
    p ∈ hull (insert (Sum.inr ∞) (sectorTriangle n s)) ↔
      exp s ^ 2 ≤ Complex.normSq p.z + p.t ^ 2 ∧ p.z ∈ wedge n ∧ level n p.z ≤ exp s := by
  obtain ⟨T, hT, hl⟩ := sectorTriangle_eq n s
  rw [hT, mem_hull_infty_iff, hl, convexHull_prod, convexHull_singleton,
    ← exists_mem_triangle_iff hn (exp_pos s)]
  have h : convexHull ℝ (((exp s : ℂ) * ·) '' {0, 1, root n}) =
      ((exp s : ℂ) * ·) '' convexHull ℝ {0, 1, root n} :=
    ((LinearMap.mulLeft ℝ (exp s : ℂ)).image_convexHull _).symm
  rw [h]
  constructor
  · rintro ⟨A, hA, ⟨w, hw, h⟩, rfl⟩
    exact ⟨hA, w, hw, h.symm⟩
  · rintro ⟨hA, w, hw, h⟩
    exact ⟨_, hA, ⟨w, hw, h.symm⟩, rfl⟩

/-- The cones over the two triangles are isometric: an expansion of the upper half-space carries the
one over the lower triangle to the one over the upper triangle. -/
theorem mem_hull_sectorTriangle_exp_iff (hn : 3 ≤ n) (s : ℝ) (p : UpperHalfSpace) :
    UpperHalfSpace.mk (exp s * p.z) (exp s * p.t) (mul_pos (exp_pos s) p.t_pos) ∈
        hull (insert (Sum.inr ∞) (sectorTriangle n s)) ↔
      p ∈ hull (insert (Sum.inr ∞) (sectorTriangle n 0)) := by
  have hs := exp_pos s
  have h1 : (exp s * p.z : ℂ) ∈ wedge n ↔ p.z ∈ wedge n := by
    constructor
    · rintro ⟨a, b, ha, hb, h⟩
      refine ⟨a / exp s, b / exp s, by positivity, by positivity, ?_⟩
      refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hs.ne') (h.trans ?_)
      push_cast
      field_simp
    · rintro ⟨a, b, ha, hb, h⟩
      refine ⟨exp s * a, exp s * b, by positivity, by positivity, ?_⟩
      rw [h]
      push_cast
      ring
  rw [mem_hull_sectorTriangle_iff hn, mem_hull_sectorTriangle_iff hn, UpperHalfSpace.mk_z,
    UpperHalfSpace.mk_t, h1, level_mul, map_mul, Complex.normSq_ofReal, exp_zero, one_pow,
    mul_le_iff_le_one_right hs]
  refine and_congr_left fun _ => ?_
  constructor <;> intro h <;> nlinarith [mul_pos hs hs]

/-- The infinite cone over a side of the prism. -/
theorem mem_hull_side_iff (hn : 3 ≤ n) {ρ : ℝ} (hρ : 1 < ρ) (p : UpperHalfSpace) :
    p ∈ hull (insert (Sum.inr ∞) ((fun v : ℂ => Sum.inr (v : OnePoint ℂ)) ''
        {1, root n, (ρ : ℂ), ρ * root n})) ↔
      p.z ∈ wedge n ∧ (1 ≤ level n p.z ∧ level n p.z ≤ ρ) ∧
        level n p.z ≤ (Complex.normSq p.z + p.t ^ 2 + ρ) / (1 + ρ) := by
  have h1 : (fun v : ℂ => Sum.inr (v : OnePoint ℂ)) '' {1, root n, (ρ : ℂ), ρ * root n} =
      finitePoint '' (Sum.inr '' {1, root n, (ρ : ℂ), ρ * root n}) := by
    rw [Set.image_image]
    rfl
  have h2 : lift '' (Sum.inr '' {1, root n, (ρ : ℂ), ρ * root n}) =
      {1, root n} ×ˢ {1} ∪ (((ρ : ℂ) * ·) '' {1, root n}) ×ˢ {ρ ^ 2} := by
    rw [Set.union_comm]
    simp [Set.prod_singleton, Set.image_insert_eq, lift, normSq_root, Complex.normSq_ofReal, sq]
  have h0 : 0 < 1 + ρ := by linarith
  rw [h1, mem_hull_infty_iff, h2]
  simp only [mem_convexHull_frustum_iff hρ]
  constructor
  · rintro ⟨A, hA, ⟨h3, h4⟩, h5⟩
    obtain ⟨h6, h7⟩ := (exists_mem_side_iff hn (div_pos (by linarith) h0)).1 h5
    rw [h7, le_div_iff₀ h0, div_le_iff₀ h0, div_le_div_iff_of_pos_right h0]
    exact ⟨h6, ⟨by linarith, by nlinarith⟩, by linarith⟩
  · rintro ⟨h3, ⟨h4, h5⟩, h6⟩
    rw [le_div_iff₀ h0] at h6
    refine ⟨level n p.z * (1 + ρ) - ρ, by linarith, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    rw [sub_add_cancel, mul_div_cancel_right₀ _ h0.ne', exists_mem_side_iff hn (by linarith)]
    exact ⟨h3, rfl⟩

/-- The infinite cone over an edge of the lower base. -/
theorem mem_hull_edge_iff (hn : 3 ≤ n) (p : UpperHalfSpace) :
    p ∈ hull (insert (Sum.inr ∞) ((fun v : ℂ => Sum.inr (v : OnePoint ℂ)) '' {1, root n})) ↔
      1 ≤ Complex.normSq p.z + p.t ^ 2 ∧ p.z ∈ wedge n ∧ level n p.z = 1 := by
  have h1 : (fun v : ℂ => Sum.inr (v : OnePoint ℂ)) '' {1, root n} =
      finitePoint '' (Sum.inr '' {1, root n}) := by
    rw [Set.image_image]
    rfl
  have h2 : lift '' (Sum.inr '' {1, root n}) = {1, root n} ×ˢ {1} := by
    simp [Set.prod_singleton, Set.image_insert_eq, lift, normSq_root]
  rw [h1, mem_hull_infty_iff, h2, convexHull_prod, convexHull_singleton,
    ← exists_mem_side_iff hn one_pos]
  simp only [Complex.ofReal_one, one_mul, exists_eq_right']
  constructor
  · rintro ⟨A, hA, h, rfl⟩
    exact ⟨hA, h⟩
  · exact fun ⟨hA, h⟩ => ⟨1, hA, h, rfl⟩

/-- **The region `Q` is the infinite cone over a side of the prism**, without the face that this
cone shares with the cone over the lower triangle of the sector. -/
theorem quadrilateralCone_eq (hn : 3 ≤ n) (h1 : π / n < α) (h2 : α < π / 2) :
    quadrilateralCone n α =
      hull (insert (Sum.inr ∞) ((fun v : ℂ => Sum.inr (v : OnePoint ℂ)) ''
        {1, root n, (exp (prismHeight n α) : ℂ), exp (prismHeight n α) * root n})) \
      hull (insert (Sum.inr ∞) ((fun v : ℂ => Sum.inr (v : OnePoint ℂ)) '' {1, root n})) := by
  have h3 : 1 < exp (prismHeight n α) := one_lt_exp_iff.2 (prismHeight_pos hn h1 h2)
  ext p
  rw [quadrilateralCone, Set.mem_sdiff, Set.mem_sdiff, Set.mem_union, mem_prismSector_iff hn h1 h2,
    mem_hull_sectorTriangle_iff hn, mem_hull_sectorTriangle_iff hn, mem_hull_side_iff hn h3,
    mem_hull_edge_iff hn, exp_zero, one_pow]
  generalize exp (prismHeight n α) = ρ at *
  generalize level n p.z = l
  generalize Complex.normSq p.z + p.t ^ 2 = N
  have h4 : 0 < 1 + ρ := by linarith
  rw [le_div_iff₀ h4]
  constructor
  · rintro ⟨⟨⟨h5, h6⟩, hW, h7⟩ | ⟨h5, hW, h6⟩, h8⟩
    · have h9 : 1 < l := not_le.1 fun h => h8 ⟨h5, hW, h⟩
      exact ⟨⟨hW, ⟨h9.le, by nlinarith⟩, h7⟩, fun h => h9.ne' h.2.2⟩
    · have h9 : 1 < l := not_le.1 fun h => h8 ⟨by nlinarith, hW, h⟩
      exact ⟨⟨hW, ⟨h9.le, h6⟩, by nlinarith⟩, fun h => h9.ne' h.2.2⟩
  · rintro ⟨⟨hW, ⟨h5, h6⟩, h7⟩, h8⟩
    have h9 : 1 ≤ N := by nlinarith
    refine ⟨?_, fun h => h8 ⟨h9, hW, h.2.2.antisymm h5⟩⟩
    rcases le_total N (ρ ^ 2) with h | h
    · exact .inl ⟨⟨h9, h⟩, hW, h7⟩
    · exact .inr ⟨h, hW, h6⟩

/-! ### The prism is the union of its sectors -/

/-- **The prism is the union of the rotated copies of its sector.** -/
theorem mem_idealPrism_iff_exists (hn : 3 ≤ n) (h1 : π / n < α) (h2 : α < π / 2)
    (p : UpperHalfSpace) : p ∈ idealPrism n α ↔
      ∃ k : ℤ, UpperHalfSpace.mk (root n ^ k * p.z) p.t p.t_pos ∈ prismSector n α := by
  have h3 : 1 < exp (prismHeight n α) := one_lt_exp_iff.2 (prismHeight_pos hn h1 h2)
  simp only [mem_prismSector_iff hn h1 h2, UpperHalfSpace.mk_z, UpperHalfSpace.mk_t, map_mul,
    map_zpow₀, normSq_root, one_zpow, one_mul, exists_and_left]
  have h4 : idealPrism n α = hull (finitePoint '' (Sum.inr ''
      ({v : ℂ | v ^ n = 1} ∪ ((exp (prismHeight n α) : ℂ) * ·) '' {v : ℂ | v ^ n = 1}))) := by
    rw [idealPrism]
    congr 1
    ext x
    constructor
    · rintro ⟨v, hv, rfl | rfl⟩
      · exact ⟨_, ⟨v, .inl hv, rfl⟩, rfl⟩
      · exact ⟨_, ⟨_, .inr ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨_, hv | ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
      · exact ⟨_, hv, .inl rfl⟩
      · exact ⟨v, hv, .inr rfl⟩
  have h5 : lift '' (Sum.inr ''
      ({v : ℂ | v ^ n = 1} ∪ ((exp (prismHeight n α) : ℂ) * ·) '' {v : ℂ | v ^ n = 1})) =
      {v : ℂ | v ^ n = 1} ×ˢ {1} ∪ (((exp (prismHeight n α) : ℂ) * ·) '' {v : ℂ | v ^ n = 1}) ×ˢ
        {exp (prismHeight n α) ^ 2} := by
    have h6 : ∀ v : ℂ, v ^ n = 1 → Complex.normSq v = 1 := fun v hv => by
      rw [Complex.normSq_eq_norm_sq, Complex.norm_eq_one_of_pow_eq_one hv (by omega), one_pow]
    rw [Set.image_image, Set.image_union, Set.prod_singleton, Set.prod_singleton]
    congr 1
    · exact Set.image_congr fun v hv => Prod.ext rfl (h6 v hv)
    · refine Set.image_congr ?_
      rintro _ ⟨v, hv, rfl⟩
      refine Prod.ext rfl ?_
      rw [lift, Sum.elim_inr, map_mul, h6 v hv, Complex.normSq_ofReal, mul_one, sq]
  rw [h4, mem_hull_iff, h5, lift, Sum.elim_inl, mem_convexHull_frustum_iff h3]
  refine and_congr_right fun h => exists_mem_polygon_iff hn (div_pos ?_ ?_)
  · linarith [h.1]
  · linarith

/-- The sector contains the segment of the axis between the centres of the two bases. -/
theorem mem_prismSector_of_z_eq_zero (hn : 3 ≤ n) (h1 : π / n < α) (h2 : α < π / 2)
    {p : UpperHalfSpace} (hp : p.z = 0) (h3 : 1 ≤ p.t) (h4 : p.t ≤ exp (prismHeight n α)) :
    p ∈ prismSector n α := by
  have h5 : level n 0 = 0 := by simp [level]
  rw [mem_prismSector_iff hn h1 h2, hp, h5, map_zero, zero_add]
  exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨0, 0, le_rfl, le_rfl, by simp⟩, by positivity⟩

/-- So does the prism. -/
theorem mem_idealPrism_of_z_eq_zero (hn : 3 ≤ n) (h1 : π / n < α) (h2 : α < π / 2)
    {p : UpperHalfSpace} (hp : p.z = 0) (h3 : 1 ≤ p.t) (h4 : p.t ≤ exp (prismHeight n α)) :
    p ∈ idealPrism n α :=
  (mem_idealPrism_iff_exists hn h1 h2 p).2
    ⟨0, mem_prismSector_of_z_eq_zero hn h1 h2 (by simp [hp]) h3 h4⟩

/-- The region `Q` does not meet the axis. -/
theorem notMem_quadrilateralCone (hn : 3 ≤ n) (h1 : π / n < α) (h2 : α < π / 2)
    {p : UpperHalfSpace} (hp : p.z = 0) : p ∉ quadrilateralCone n α := by
  have h3 : 1 < exp (prismHeight n α) := one_lt_exp_iff.2 (prismHeight_pos hn h1 h2)
  have h5 : level n 0 = 0 := by simp [level]
  rw [quadrilateralCone_eq hn h1 h2, Set.mem_sdiff, mem_hull_side_iff hn h3, hp, h5]
  exact fun h => absurd h.1.2.1.1 (by norm_num)

/-! ### Volumes -/

/-- The cone over the lower triangle is a measurable set. -/
theorem measurableSet_cone (hn : 3 ≤ n) (s : ℝ) :
    MeasurableSet (hull (insert (Sum.inr ∞) (sectorTriangle n s))) := by
  have h : hull (insert (Sum.inr ∞) (sectorTriangle n s)) =
      {p | exp s ^ 2 ≤ Complex.normSq p.z + p.t ^ 2} ∩ ({p | 0 ≤ p.z.im} ∩
        {p | 0 ≤ p.z.re * sin (2 * (π / n)) - p.z.im * cos (2 * (π / n))} ∩
        {p | level n p.z ≤ exp s}) := by
    ext p
    rw [mem_hull_sectorTriangle_iff hn, mem_wedge_iff hn]
    rfl
  have hz : Continuous fun p : UpperHalfSpace => p.z :=
    continuous_fst.comp UpperHalfSpace.isOpenEmbedding_coords.continuous
  have ht : Continuous fun p : UpperHalfSpace => p.t :=
    continuous_snd.comp UpperHalfSpace.isOpenEmbedding_coords.continuous
  have hN : Continuous fun p : UpperHalfSpace => Complex.normSq p.z + p.t ^ 2 :=
    (Complex.continuous_normSq.comp hz).add (ht.pow 2)
  have hre := Complex.continuous_re.comp hz
  have him := Complex.continuous_im.comp hz
  have hl : Continuous fun p : UpperHalfSpace => level n p.z :=
    (Complex.continuous_re.comp (hz.mul continuous_const)).div_const _
  rw [h]
  exact ((isClosed_le continuous_const hN).inter (((isClosed_le continuous_const him).inter
    (isClosed_le continuous_const ((hre.mul continuous_const).sub
      (him.mul continuous_const)))).inter (isClosed_le hl continuous_const))).measurableSet

/-- The cone over the lower triangle has finite volume. -/
theorem volume_cone_ne_top (hn : 3 ≤ n) :
    volume (hull (insert (Sum.inr ∞) (sectorTriangle n 0))) ≠ ⊤ := by
  obtain ⟨hs, hc, h0⟩ := sin_pos_of_three_le hn
  have h3 : π / n ≤ π / 3 :=
    div_le_div_of_nonneg_left pi_pos.le three_pos (by exact_mod_cast hn)
  have h4 : 0 < (π - π / n) / 2 := by linarith [pi_pos]
  have h5 := IdealConeSanity.volume_idealCone h4 h4 h0 (by ring)
  refine ((measure_mono fun p hp => ?_).trans_lt (h5.trans_lt ENNReal.ofReal_lt_top)).ne
  obtain ⟨h6, h7, h8⟩ := (mem_hull_sectorTriangle_iff hn 0 p).1 hp
  rw [exp_zero] at h6 h8
  rw [one_pow] at h6
  refine (IdealConeSanity.mem_idealCone_iff _ p).2 ⟨?_, h6⟩
  obtain ⟨w, hw, h9⟩ := (exists_mem_triangle_iff hn one_pos).2 ⟨h7, h8⟩
  rw [Complex.ofReal_one, one_mul] at h9
  rw [h9]
  refine convexHull_min ?_ (convex_convexHull ℝ _) hw
  set β : Fin 3 → ℝ := ![π / n, (π - π / n) / 2, (π - π / n) / 2] with hβ
  have v0 : IdealConeSanity.vertex β 0 = 1 := by simp [IdealConeSanity.vertex]
  have v1 : IdealConeSanity.vertex β 1 = root n := by
    have h : IdealConeSanity.vertex β 1 = Circle.exp (2 * (π / n)) := by
      simp [IdealConeSanity.vertex, Finset.sum_filter, hβ]
    rw [h, Circle.coe_exp, root]
    congr 1
    push_cast
    ring
  have v2 : IdealConeSanity.vertex β 2 = -Complex.exp ((π / n : ℝ) * Complex.I) := by
    have h : IdealConeSanity.vertex β 2 = Circle.exp (2 * (π / n + (π - π / n) / 2)) := by
      simp [IdealConeSanity.vertex, Finset.sum_filter, Fin.sum_univ_three, hβ]
    rw [h, Circle.coe_exp, neg_eq_neg_one_mul, ← Complex.exp_pi_mul_I, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hv : ∀ k, IdealConeSanity.vertex β k ∈
      convexHull ℝ (Set.range (IdealConeSanity.vertex β)) := fun k => subset_convexHull ℝ _ ⟨k, rfl⟩
  rintro _ (rfl | rfl | rfl)
  · have h10 := (convex_convexHull ℝ (Set.range (IdealConeSanity.vertex β))).sum_mem
      (t := Finset.univ) (w := ![(2 + 2 * cos (π / n))⁻¹, (2 + 2 * cos (π / n))⁻¹,
        2 * cos (π / n) * (2 + 2 * cos (π / n))⁻¹]) (z := IdealConeSanity.vertex β) ?_ ?_
        fun k _ => hv k
    · convert h10
      rw [Fin.sum_univ_three, v0, v1, v2, root_eq]
      have h11 := one_add_exp_sq (π / n)
      simp only [Matrix.cons_val, Complex.real_smul]
      push_cast
      push_cast at h11
      linear_combination -(2 + 2 * Complex.cos (π / n))⁻¹ * h11
    · intro k _
      fin_cases k <;> simp <;> positivity
    · simp [Fin.sum_univ_three]
      field_simp
      ring
  · exact v0 ▸ hv 0
  · exact v1 ▸ hv 1

/-- The cones over the two triangles have the same volume. -/
theorem volume_cone_eq (hn : 3 ≤ n) (s : ℝ) :
    volume (hull (insert (Sum.inr ∞) (sectorTriangle n s))) =
      volume (hull (insert (Sum.inr ∞) (sectorTriangle n 0))) := by
  have : SMulInvariantMeasure SL(2, ℂ) UpperHalfSpace volume := ⟨fun g _ hs =>
    (UpperHalfSpace.measurePreserving_isometryEquiv (.constSMul g)).measure_preimage
      hs.nullMeasurableSet⟩
  have h : hull (insert (Sum.inr ∞) (sectorTriangle n s)) =
      affineMatrix s 0 • hull (insert (Sum.inr ∞) (sectorTriangle n 0)) := by
    ext p
    rw [Set.mem_smul_set_iff_inv_smul_mem, ← mem_hull_sectorTriangle_exp_iff hn s]
    have h1 := affineMatrix_smul_z s 0 ((affineMatrix s 0)⁻¹ • p)
    have h2 := affineMatrix_smul_t s 0 ((affineMatrix s 0)⁻¹ • p)
    rw [smul_inv_smul, add_zero, ← Complex.ofReal_exp] at h1
    rw [smul_inv_smul, Complex.ofReal_re] at h2
    have h3 : p = UpperHalfSpace.mk (exp s * ((affineMatrix s 0)⁻¹ • p).z)
        (exp s * ((affineMatrix s 0)⁻¹ • p).t) (mul_pos (exp_pos s) (UpperHalfSpace.t_pos _)) :=
      UpperHalfSpace.ext h1 h2
    rw [← h3]
  rw [h, measure_smul]

/-- **The region `Q` has the volume of the sector.** -/
theorem volume_quadrilateralCone (hn : 3 ≤ n) (h1 : π / n < α) (h2 : α < π / 2) :
    volume (quadrilateralCone n α) = volume (prismSector n α) := by
  have h3 : 1 < exp (prismHeight n α) := one_lt_exp_iff.2 (prismHeight_pos hn h1 h2)
  set C₁ := hull (insert (Sum.inr ∞) (sectorTriangle n 0)) with hC₁
  set C₂ := hull (insert (Sum.inr ∞) (sectorTriangle n (prismHeight n α))) with hC₂
  have h4 : C₁ ⊆ prismSector n α ∪ C₂ := by
    intro p hp
    obtain ⟨h6, h7, h8⟩ := (mem_hull_sectorTriangle_iff hn 0 p).1 hp
    rw [exp_zero] at h6 h8
    rw [one_pow] at h6
    rcases le_total (Complex.normSq p.z + p.t ^ 2) (exp (prismHeight n α) ^ 2) with h | h
    · refine .inl ((mem_prismSector_iff hn h1 h2 p).2 ⟨⟨h6, h⟩, h7, h8.trans ?_⟩)
      rw [le_div_iff₀ (by linarith)]
      linarith
    · exact .inr ((mem_hull_sectorTriangle_iff hn _ p).2 ⟨h, h7, h8.trans h3.le⟩)
  have h5 : AEDisjoint volume (prismSector n α) C₂ := by
    refine measure_mono_null (fun p hp => ?_) (Picard.volume_setOf_t_eq
      (f := fun z => √(exp (prismHeight n α) ^ 2 - Complex.normSq z)) (by fun_prop))
    have h6 := ((mem_prismSector_iff hn h1 h2 p).1 hp.1).1.2
    have h7 := ((mem_hull_sectorTriangle_iff hn _ p).1 hp.2).1
    rw [Set.mem_ofPred_eq, ← le_antisymm h6 h7, add_sub_cancel_left, sqrt_sq p.t_pos.le]
  rw [quadrilateralCone, ← hC₁, ← hC₂, measure_sdiff h4 (measurableSet_cone hn 0).nullMeasurableSet
    (volume_cone_ne_top hn), measure_union₀ (measurableSet_cone hn _).nullMeasurableSet h5,
    volume_cone_eq hn, ← hC₁, ENNReal.add_sub_cancel_right (volume_cone_ne_top hn)]

end Published2.Hyperbolic.IdealPrismSanity
