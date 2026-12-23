import Canon.Lemmas.Hyperbolic.HalfSpaceModelLow
import Canon.Lemmas.Links.Hyperbolic.IsometryForm
import Canon.Published.Hyperbolic.HalfSpace

/-!
# Tests for points and isometries of the upper half-space model

In dimensions two and three the coordinates are those of the upper half-plane and of the upper
half-space of pairs `(z, t)`. The similarities are exactly the isometries that fix the point at
infinity, and with the inversions they give all isometries.
-/

noncomputable section

open Filter Hyperbolic

namespace Published.Hyperbolic

namespace HalfSpaceSanity

variable {n : ℕ}

/-- Each point of the model is `(a, r)` for one point `a` of the bounding plane and one height. -/
theorem existsUnique_point (x : HalfSpaceModel n) :
    ∃! p : EuclideanSpace ℝ (Fin n) × Set.Ioi (0 : ℝ), point p.1 p.2 p.2.2 = x := by
  refine ⟨(base x, ⟨x.height, x.2⟩), ext_point (base_point _ x.2) (height_point _ x.2), ?_⟩
  rintro ⟨a, r, hr⟩ rfl
  exact Prod.ext (base_point a hr).symm (Subtype.ext (height_point a hr).symm)

/-- In dimension two the point over `x` at the height `y` is the point `x + i y` of the upper
half-plane. -/
theorem upperHalfPlaneIsometryEquiv_eq_point (z : UpperHalfPlane) :
    upperHalfPlaneIsometryEquiv z = point (WithLp.toLp 2 ![z.re]) z.im z.im_pos :=
  Subtype.ext (by ext i; fin_cases i <;> rfl)

/-- In dimension three the point over `(x, y)` at the height `t` is the point `(x + i y, t)`. -/
theorem upperHalfSpaceIsometryEquiv_eq_point (p : UpperHalfSpace) :
    upperHalfSpaceIsometryEquiv p = point !₂[p.z.re, p.z.im] p.t p.t_pos :=
  Subtype.ext (by ext i; fin_cases i <;> rfl)

/-- Points over the same point of the bounding plane are at the distance `|log r - log s|`. -/
theorem dist_point_point (a : EuclideanSpace ℝ (Fin n)) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    dist (point a r hr) (point a s hs) = |Real.log r - Real.log s| := by
  refine Real.cosh_strictMonoOn.injOn (Set.mem_Ici.2 dist_nonneg) (Set.mem_Ici.2 (abs_nonneg _)) ?_
  rw [cosh_dist_point, Real.cosh_abs, Real.cosh_eq, neg_sub, Real.exp_sub, Real.exp_sub,
    Real.exp_log hr, Real.exp_log hs, sub_self, norm_zero]
  field_simp
  ring

/-- A similarity in coordinates. -/
theorem similarity_point {s : ℝ} (hs : 0 < s)
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (a b : EuclideanSpace ℝ (Fin n))
    {r : ℝ} (hr : 0 < r) :
    similarity s hs L b (point a r hr) = point (s • L a + b) (s * r) (mul_pos hs hr) := by
  refine ext_point ?_ ?_
  · rw [base_similarity, base_point, base_point]
  · rw [height_similarity, height_point, height_point]

/-- In the upper half-plane the similarities with `L = 1` are the maps `z ↦ s z + b`. -/
theorem similarity_upperHalfPlane {s : ℝ} (hs : 0 < s) (b : ℝ) (z w : UpperHalfPlane)
    (h : (w : ℂ) = s * z + b) :
    similarity s hs (.refl ℝ _) (WithLp.toLp 2 ![b]) (upperHalfPlaneIsometryEquiv z) =
      upperHalfPlaneIsometryEquiv w := by
  have h1 : w.re = s * z.re + b := by simpa using congrArg Complex.re h
  have h2 : w.im = s * z.im := by simpa using congrArg Complex.im h
  rw [upperHalfPlaneIsometryEquiv_eq_point, upperHalfPlaneIsometryEquiv_eq_point, similarity_point]
  refine ext_point ?_ ?_
  · rw [base_point, base_point]
    ext i
    fin_cases i
    simp [h1]
  · rw [height_point, height_point, h2]

/-- The similarities are the isometries that fix the point `∞`: they send points that tend to `∞`
to such points. -/
theorem exists_eq_similarity_iff (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) :
    (∃ (s : ℝ) (hs : 0 < s) (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
      (b : EuclideanSpace ℝ (Fin n)), g = similarity s hs L b) ↔
      Tendsto (fun x => ‖(g x).1‖) (comap (fun x => ‖x.1‖) atTop) atTop := by
  have h : comap (fun x : HalfSpaceModel n => ‖x.1‖) atTop = nhdsAtInfinity OnePoint.infty :=
    le_antisymm (tendsto_id'.1 (tendsto_nhdsAtInfinity_infty.2 tendsto_comap))
      (tendsto_iff_comap.1 (tendsto_nhdsAtInfinity_infty.1 tendsto_id))
  rw [h, ← tendsto_nhdsAtInfinity_infty]
  refine ⟨?_, exists_eq_similarity g⟩
  rintro ⟨s, hs, L, b, rfl⟩
  exact tendsto_similarity_infty hs L b

/-- The factor, the linear part and the image of the origin are determined by the isometry. -/
theorem similarity_injective {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {L M : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    {b c : EuclideanSpace ℝ (Fin n)} (h : similarity s hs L b = similarity t ht M c) :
    s = t ∧ L = M ∧ b = c := by
  have key : ∀ a : EuclideanSpace ℝ (Fin n), s • L a + b = t • M a + c := fun a => by
    have := congrArg base (DFunLike.congr_fun h (point a 1 one_pos))
    rwa [base_similarity, base_similarity, base_point] at this
  have h1 : s = t := by
    have := congrArg HalfSpaceModel.height (DFunLike.congr_fun h (point 0 1 one_pos))
    rwa [height_similarity, height_similarity, height_point, mul_one, mul_one] at this
  have h2 : b = c := by simpa using key 0
  refine ⟨h1, LinearIsometryEquiv.ext fun a => ?_, h2⟩
  have := key a
  rw [h1, h2, add_left_inj] at this
  exact smul_right_injective _ ht.ne' this

/-- An inversion in coordinates. -/
theorem inversion_point (c a : EuclideanSpace ℝ (Fin n)) {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    inversion c R hR (point a r hr) =
      point (c + (R ^ 2 / (‖a - c‖ ^ 2 + r ^ 2)) • (a - c)) (R ^ 2 / (‖a - c‖ ^ 2 + r ^ 2) * r)
        (by positivity) := by
  have hd : (R / dist (vector a r) (vector c 0)) ^ 2 = R ^ 2 / (‖a - c‖ ^ 2 + r ^ 2) := by
    rw [div_pow, dist_eq_norm, norm_vector_sub_sq, sub_zero]
  refine Subtype.ext ?_
  change EuclideanGeometry.inversion (vector c 0) R (vector a r) = vector _ _
  rw [EuclideanGeometry.inversion, hd]
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [vector_last]
  · simp [vector_castSucc, add_comm]

/-- The inversion leaves the points of its hemisphere fixed and moves all others. -/
theorem inversion_eq_self_iff (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    (x : HalfSpaceModel n) : inversion c R hR x = x ↔ ‖base x - c‖ ^ 2 + x.height ^ 2 = R ^ 2 := by
  have hx : 0 < x.height := x.2
  have hd : dist x.1 (vector c 0) ^ 2 = ‖base x - c‖ ^ 2 + x.height ^ 2 := by
    rw [dist_eq_norm, ← vector_base_height x, norm_vector_sub_sq, sub_zero]
  have hp : 0 < dist x.1 (vector c 0) := dist_pos.2 (ne_vector_zero x c)
  rw [← hd, sq_eq_sq₀ hp.le hR.le]
  refine ⟨fun h => ?_, fun h => Subtype.ext (EuclideanGeometry.inversion_of_mem_sphere h)⟩
  have h1 := inversion_last c R x
  have h2 : (inversion c R hR x).1 (Fin.last n) = x.height := by rw [h]; rfl
  have h3 : (R / dist x.1 (vector c 0)) ^ 2 = 1 :=
    mul_right_cancel₀ hx.ne' ((h1.symm.trans h2).trans (one_mul _).symm)
  rw [div_pow, div_eq_one_iff_eq (pow_pos hp 2).ne', sq_eq_sq₀ hR.le hp.le] at h3
  exact h3.symm

/-- An inversion is its own inverse. -/
theorem inversion_inversion (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    (x : HalfSpaceModel n) : inversion c R hR (inversion c R hR x) = x :=
  (inversion c R hR).symm_apply_apply x

/-- In the upper half-plane the inversion in the semicircle of radius `R` about the real number `c`
is `z ↦ R² / (conj z - c) + c`. -/
theorem inversion_upperHalfPlane (c : ℝ) {R : ℝ} (hR : 0 < R) (z w : UpperHalfPlane)
    (h : (w : ℂ) = R ^ 2 / ((starRingEnd ℂ) z - c) + c) :
    inversion (WithLp.toLp 2 ![c]) R hR (upperHalfPlaneIsometryEquiv z) =
      upperHalfPlaneIsometryEquiv w := by
  have hn : ‖WithLp.toLp 2 ![z.re] - WithLp.toLp 2 ![c]‖ ^ 2 = (z.re - c) ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq]
  have hz : Complex.normSq ((starRingEnd ℂ) z - c) = (z.re - c) ^ 2 + z.im ^ 2 := by
    simp [Complex.normSq_apply, sq]
  have hw : (w : ℂ) = (R ^ 2 / ((z.re - c) ^ 2 + z.im ^ 2) : ℝ) * (z - c) + c := by
    rw [h, div_eq_mul_inv, Complex.inv_def, hz, map_sub, Complex.conj_conj, Complex.conj_ofReal,
      Complex.ofReal_div, Complex.ofReal_inv, Complex.ofReal_pow R]
    ring
  have h1 : w.re = c + R ^ 2 / ((z.re - c) ^ 2 + z.im ^ 2) * (z.re - c) := by
    rw [← UpperHalfPlane.coe_re, hw, Complex.add_re, Complex.re_ofReal_mul, add_comm]
    simp
  have h2 : w.im = R ^ 2 / ((z.re - c) ^ 2 + z.im ^ 2) * z.im := by
    rw [← UpperHalfPlane.coe_im, hw, Complex.add_im, Complex.im_ofReal_mul]
    simp
  rw [upperHalfPlaneIsometryEquiv_eq_point, upperHalfPlaneIsometryEquiv_eq_point, inversion_point]
  refine ext_point ?_ ?_
  · rw [base_point, base_point, hn]
    ext i
    fin_cases i
    simp [h1]
  · rw [height_point, height_point, hn, h2]

/-- Every isometry is a similarity or a similarity followed by an inversion. -/
theorem exists_eq_similarity_or_inversion (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) :
    ∃ (s : ℝ) (hs : 0 < s) (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
      (b : EuclideanSpace ℝ (Fin n)), g = similarity s hs L b ∨
        ∃ c, g = (similarity s hs L b).trans (inversion c 1 one_pos) :=
  exists_eq_similarity_or_trans g

end HalfSpaceSanity

end Published.Hyperbolic

end
