import Canon.Hyperbolic.BorromeanStructure
import Canon.Hyperbolic.CanonicalDecomposition
import Canon.Published2.KleinModel
import Canon.Published2.LorentzModel.Hyperboloid.Sanity
import Mathlib.Analysis.Convex.Segment

/-!
# Tests of the projective model of hyperbolic space
-/

noncomputable section

open Hyperbolic hiding kleinPoint
open Filter Topology UpperHalfSpace
open scoped OnePoint

namespace Published2.KleinModelTests

open KleinModel LorentzModel LorentzModelTests

/-! ### The ball and its boundary -/

/-- The square of a vector with time coordinate one. -/
theorem form_cons_one (n : ℕ) (v : Fin n → ℝ) :
    MinkowskiSpace.form (n + 1) (Fin.cons 1 v) (Fin.cons 1 v) = 1 - ∑ i, v i ^ 2 := by
  simp only [MinkowskiSpace.form, Matrix.toBilin'_apply, Matrix.diagonal_apply, Fin.sum_univ_succ]
  simp [sq, sub_eq_add_neg, (Fin.succ_ne_zero _).symm]

/-- A vector with time coordinate one is given by its other coordinates. -/
theorem eq_cons_one {n : ℕ} {x : Fin (n + 1) → ℝ} (h : x 0 = 1) :
    x = Fin.cons 1 (Fin.tail x) := by
  rw [← h, Fin.cons_self_tail]

/-- The projective model is the open unit ball in the hyperplane `x₀ = 1`. -/
theorem openBall_eq_image (n : ℕ) :
    openBall n = Fin.cons 1 '' {v : Fin n → ℝ | ∑ i, v i ^ 2 < 1} := by
  ext x
  constructor
  · rintro ⟨h, h0⟩
    rw [eq_cons_one h0, form_cons_one] at h
    exact ⟨Fin.tail x, sub_pos.1 h, (eq_cons_one h0).symm⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨by rw [form_cons_one]; exact sub_pos.2 hv, rfl⟩

/-- The sphere at infinity is the unit sphere in the hyperplane `x₀ = 1`. -/
theorem idealSphere_eq_image (n : ℕ) :
    idealSphere n = Fin.cons 1 '' {v : Fin n → ℝ | ∑ i, v i ^ 2 = 1} := by
  ext x
  constructor
  · rintro ⟨h, h0⟩
    rw [eq_cons_one h0, form_cons_one] at h
    exact ⟨Fin.tail x, (sub_eq_zero.1 h).symm, (eq_cons_one h0).symm⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨by rw [form_cons_one]; exact sub_eq_zero.2 hv.symm, rfl⟩

/-- The closed ball consists of the projective model and its sphere at infinity. -/
theorem closedBall_eq_union (n : ℕ) : closedBall n = openBall n ∪ idealSphere n := by
  ext x
  simp only [closedBall, openBall, idealSphere, Set.mem_union, Set.mem_ofPred_eq, ← or_and_right,
    le_iff_lt_or_eq, eq_comm]

/-- No point of the projective model lies on the sphere at infinity. -/
theorem disjoint_openBall_idealSphere (n : ℕ) : Disjoint (openBall n) (idealSphere n) :=
  Set.disjoint_left.2 fun _ h h' => h.1.ne' h'.1

/-- The point `(1/2, 1/2)` lies in the projective model of the hyperbolic plane and `(1, 1)` lies
outside. -/
theorem openBall_value : ![1, 1 / 2, 1 / 2] ∈ openBall 2 ∧ ![1, 1, 1] ∉ openBall 2 := by
  simp [openBall, MinkowskiSpace.form, Matrix.toBilin'_apply, Matrix.diagonal_apply,
    Fin.sum_univ_succ]
  norm_num

/-- The point `(3/5, 4/5)` lies on the circle at infinity of the hyperbolic plane. -/
theorem idealSphere_value : ![1, 3 / 5, 4 / 5] ∈ idealSphere 2 := by
  simp [idealSphere, MinkowskiSpace.form, Matrix.toBilin'_apply, Matrix.diagonal_apply,
    Fin.sum_univ_succ]
  norm_num

/-- The point `(3/5, 4/5)` lies in the closed disk of the hyperbolic plane and `(1, 1)` lies
outside. -/
theorem closedBall_value : ![1, 3 / 5, 4 / 5] ∈ closedBall 2 ∧ ![1, 1, 1] ∉ closedBall 2 := by
  simp [closedBall, MinkowskiSpace.form, Matrix.toBilin'_apply, Matrix.diagonal_apply,
    Fin.sum_univ_succ]
  norm_num

/-- The line of a nonzero null vector meets the sphere at infinity. -/
theorem centralProjection_mem_idealSphere {n : ℕ} {x : Fin (n + 1) → ℝ}
    (h : MinkowskiSpace.form (n + 1) x x = 0) (h0 : x 0 ≠ 0) :
    centralProjection x ∈ idealSphere n :=
  ⟨by simp [centralProjection, h], by simp [centralProjection, h0]⟩

/-! ### Hyperbolic 3-space in the projective model -/

/-- The projective model of the point `(1 + 2i, 2)`. -/
theorem kleinPoint_value :
    kleinPoint (mk ⟨1, 2⟩ 2 two_pos) = ![1, 1 / 5, 2 / 5, 4 / 5] := by
  rw [kleinPoint, hyperboloidPoint_value]
  norm_num [centralProjection]

/-- The other three coordinates are those by which the ideal octahedra of the complement of the
Borromean rings are described. -/
theorem kleinPoint_eq_kleinCoord (p : Hyperbolic.UpperHalfSpace) :
    kleinPoint p = Fin.cons 1 (IsBorromeanStructure.kleinCoord p) := by
  have ht := p.t_pos
  have hN : 0 < Complex.normSq p.z + p.t ^ 2 + 1 :=
    add_pos_of_nonneg_of_pos (add_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)) one_pos
  ext i
  fin_cases i <;>
    simp [kleinPoint, centralProjection, hyperboloidPoint, IsBorromeanStructure.kleinCoord] <;>
    field_simp

/-- The time coordinate of a point of the hyperboloid is positive. -/
theorem hyperboloidPoint_zero_pos (p : Hyperbolic.UpperHalfSpace) : 0 < hyperboloidPoint p 0 :=
  ((exists_hyperboloidPoint_eq_iff _).1 ⟨p, rfl⟩).2

/-- The square of a point of the hyperboloid is one. -/
theorem form_hyperboloidPoint_self (p : Hyperbolic.UpperHalfSpace) :
    MinkowskiSpace.form 4 (hyperboloidPoint p) (hyperboloidPoint p) = 1 :=
  ((exists_hyperboloidPoint_eq_iff _).1 ⟨p, rfl⟩).1

/-- The product of the points of the projective model is that of the points of the hyperboloid,
divided by their time coordinates. -/
theorem form_kleinPoint (p q : Hyperbolic.UpperHalfSpace) :
    MinkowskiSpace.form 4 (kleinPoint p) (kleinPoint q) =
      Real.cosh (dist p q) / (hyperboloidPoint p 0 * hyperboloidPoint q 0) := by
  rw [← form_hyperboloidPoint]
  simp only [kleinPoint, centralProjection, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [div_eq_inv_mul, mul_inv, mul_assoc, mul_left_comm]

/-- Hyperbolic 3-space fills the projective model. -/
theorem range_kleinPoint : Set.range kleinPoint = openBall 3 := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    have h := hyperboloidPoint_zero_pos p
    refine ⟨?_, by simp [kleinPoint, centralProjection, h.ne']⟩
    rw [form_kleinPoint]
    positivity
  · rintro ⟨h, h0⟩
    have hs := Real.sqrt_pos.2 h
    obtain ⟨p, hp⟩ := (exists_hyperboloidPoint_eq_iff
      ((Real.sqrt (MinkowskiSpace.form 4 x x))⁻¹ • x)).2 ⟨by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        field_simp
        exact (Real.sq_sqrt h.le).symm, by
        simp [h0, hs]⟩
    refine ⟨p, ?_⟩
    rw [kleinPoint, hp, centralProjection, smul_smul]
    simp [h0, hs.ne']

/-- The distance of two points of hyperbolic space in terms of their projective models. -/
theorem cosh_dist_eq (p q : Hyperbolic.UpperHalfSpace) :
    Real.cosh (dist p q) = MinkowskiSpace.form 4 (kleinPoint p) (kleinPoint q) /
      Real.sqrt (MinkowskiSpace.form 4 (kleinPoint p) (kleinPoint p) *
        MinkowskiSpace.form 4 (kleinPoint q) (kleinPoint q)) := by
  have hp := hyperboloidPoint_zero_pos p
  have hq := hyperboloidPoint_zero_pos q
  have e : Real.cosh (dist p p) / (hyperboloidPoint p 0 * hyperboloidPoint p 0) *
      (Real.cosh (dist q q) / (hyperboloidPoint q 0 * hyperboloidPoint q 0)) =
      ((hyperboloidPoint p 0 * hyperboloidPoint q 0)⁻¹) ^ 2 := by
    rw [dist_self, dist_self, Real.cosh_zero]
    field_simp
  rw [form_kleinPoint, form_kleinPoint, form_kleinPoint, e, Real.sqrt_sq (by positivity)]
  field_simp

/-- A null vector orthogonal to a point of the hyperboloid is zero. -/
theorem eq_zero_of_form_eq_zero {p : Hyperbolic.UpperHalfSpace} {y : Fin 4 → ℝ}
    (h : MinkowskiSpace.form 4 y y = 0) (h' : MinkowskiSpace.form 4 (hyperboloidPoint p) y = 0) :
    y = 0 := by
  have hp := form_hyperboloidPoint_self p
  generalize hyperboloidPoint p = x at h' hp
  rw [form_eq, lorentz_apply] at h h' hp
  have h0 : y 0 = 0 := by
    have h1 : (x 0 * y 0) ^ 2 ≤ (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) := by
      have : x 0 * y 0 = x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by linarith
      rw [this]
      nlinarith [sq_nonneg (x 1 * y 2 - x 2 * y 1), sq_nonneg (x 1 * y 3 - x 3 * y 1),
        sq_nonneg (x 2 * y 3 - x 3 * y 2)]
    have h2 : y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 = y 0 ^ 2 := by linarith
    have h3 : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = x 0 ^ 2 - 1 := by linarith
    rw [h2, h3] at h1
    nlinarith [sq_nonneg (y 0)]
  rw [h0] at h
  have h1 : y 1 = 0 := by nlinarith [sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
  have h2 : y 2 = 0 := by nlinarith [sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
  have h3 : y 3 = 0 := by nlinarith [sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
  ext i
  fin_cases i <;> assumption

/-- The vector of the hyperboloid of a point of the projective model. -/
theorem smul_kleinPoint (p : Hyperbolic.UpperHalfSpace) :
    hyperboloidPoint p 0 • kleinPoint p = hyperboloidPoint p := by
  rw [kleinPoint, centralProjection, smul_inv_smul₀ (hyperboloidPoint_zero_pos p).ne']

/-- The points between `p` and `r` on the hyperboloid. -/
theorem sinh_smul_hyperboloidPoint {p q r : Hyperbolic.UpperHalfSpace}
    (h : dist p q + dist q r = dist p r) :
    Real.sinh (dist p r) • hyperboloidPoint q =
      Real.sinh (dist q r) • hyperboloidPoint p + Real.sinh (dist p q) • hyperboloidPoint r := by
  rw [← sub_eq_zero]
  have ha := Real.cosh_sq' (dist p q)
  have hb := Real.cosh_sq' (dist q r)
  refine eq_zero_of_form_eq_zero (p := q) ?_ ?_
  · simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, form_hyperboloidPoint, dist_self, Real.cosh_zero,
      dist_comm q p, dist_comm r p, dist_comm r q]
    rw [← h, Real.sinh_add, Real.cosh_add]
    linear_combination
      -Real.sinh (dist q r) ^ 2 * ha - Real.sinh (dist p q) ^ 2 * hb
  · simp only [map_sub, map_add, map_smul, smul_eq_mul, form_hyperboloidPoint, dist_self,
      Real.cosh_zero, dist_comm q p]
    rw [← h, Real.sinh_add]
    ring

/-- A hyperbolic line becomes a chord of the ball: a point lies between two others exactly if it
lies on their segment in the projective model. -/
theorem kleinPoint_mem_segment_iff (p q r : Hyperbolic.UpperHalfSpace) :
    kleinPoint q ∈ segment ℝ (kleinPoint p) (kleinPoint r) ↔
      dist p q + dist q r = dist p r := by
  have hp := hyperboloidPoint_zero_pos p
  have hq := hyperboloidPoint_zero_pos q
  have hr := hyperboloidPoint_zero_pos r
  constructor
  · rintro ⟨s, t, hs, ht, -, e⟩
    obtain ⟨a, b, ha, hb, e'⟩ : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
        hyperboloidPoint q = a • hyperboloidPoint p + b • hyperboloidPoint r := by
      refine ⟨hyperboloidPoint q 0 * (s * (hyperboloidPoint p 0)⁻¹),
        hyperboloidPoint q 0 * (t * (hyperboloidPoint r 0)⁻¹), by positivity, by positivity, ?_⟩
      rw [mul_smul, mul_smul, mul_smul, mul_smul, ← smul_add]
      exact (smul_kleinPoint q).symm.trans (congrArg _ e.symm)
    have h1 : Real.cosh (dist p q) = a + b * Real.cosh (dist p r) := by
      rw [← form_hyperboloidPoint, e']
      simp [form_hyperboloidPoint]
    have h2 : Real.cosh (dist q r) = a * Real.cosh (dist p r) + b := by
      rw [← form_hyperboloidPoint, e']
      simp [form_hyperboloidPoint]
    have h3 : 1 = a * Real.cosh (dist p q) + b * Real.cosh (dist q r) := by
      rw [← form_hyperboloidPoint_self q]
      nth_rw 1 [e']
      simp [form_hyperboloidPoint, dist_comm r q]
    have hD := Real.cosh_sq' (dist p r)
    have h4 : Real.sinh (dist p q) = b * Real.sinh (dist p r) := by
      refine (sq_eq_sq₀ (Real.sinh_nonneg_iff.2 dist_nonneg)
        (mul_nonneg hb (Real.sinh_nonneg_iff.2 dist_nonneg))).1 ?_
      rw [Real.sinh_sq, h1]
      rw [h1, h2] at h3
      linear_combination b ^ 2 * hD - h3
    have h5 : Real.sinh (dist q r) = a * Real.sinh (dist p r) := by
      refine (sq_eq_sq₀ (Real.sinh_nonneg_iff.2 dist_nonneg)
        (mul_nonneg ha (Real.sinh_nonneg_iff.2 dist_nonneg))).1 ?_
      rw [Real.sinh_sq, h2]
      rw [h1, h2] at h3
      linear_combination a ^ 2 * hD - h3
    refine Real.sinh_injective ?_
    rw [Real.sinh_add, h4, h5]
    linear_combination -Real.sinh (dist p r) * h3
  · intro h
    rcases (dist_nonneg (x := p) (y := r)).eq_or_lt with h0 | h0
    · have : p = q := dist_eq_zero.1 (le_antisymm (by linarith [dist_nonneg (x := q) (y := r)])
        dist_nonneg)
      rw [this]
      exact left_mem_segment ℝ _ _
    · have hD := Real.sinh_pos_iff.2 h0
      have e := sinh_smul_hyperboloidPoint h
      have e0 : Real.sinh (dist p r) * hyperboloidPoint q 0 =
          Real.sinh (dist q r) * hyperboloidPoint p 0 +
            Real.sinh (dist p q) * hyperboloidPoint r 0 := congrFun e 0
      have ha := Real.sinh_nonneg_iff.2 (dist_nonneg (x := p) (y := q))
      have hb := Real.sinh_nonneg_iff.2 (dist_nonneg (x := q) (y := r))
      refine ⟨Real.sinh (dist q r) * hyperboloidPoint p 0 /
          (Real.sinh (dist p r) * hyperboloidPoint q 0),
        Real.sinh (dist p q) * hyperboloidPoint r 0 /
          (Real.sinh (dist p r) * hyperboloidPoint q 0), by positivity, by positivity, ?_, ?_⟩
      · rw [← add_div, ← e0, div_self (by positivity)]
      · rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, mul_smul, mul_smul,
          smul_kleinPoint, smul_kleinPoint, ← smul_add, ← e, inv_smul_eq_iff₀ (by positivity),
          mul_smul, smul_kleinPoint]

/-! ### The points at infinity -/

/-- The points `2 + i` and `∞` at infinity in the projective model. -/
theorem idealPoint_value :
    idealPoint (⟨2, 1⟩ : ℂ) = ![1, 2 / 3, 1 / 3, 2 / 3] ∧ idealPoint ∞ = ![1, 0, 0, 1] := by
  refine ⟨?_, rfl⟩
  norm_num [idealPoint, centralProjection, Complex.normSq_apply]

/-- The other three coordinates are those by which the canonical decomposition of a cusped manifold
is described. -/
theorem idealPoint_eq_kleinPoint (x : OnePoint ℂ) :
    idealPoint x = Fin.cons 1 (Hyperbolic.kleinPoint x) := by
  induction x using OnePoint.rec with
  | infty =>
    ext i
    fin_cases i <;> simp [idealPoint, Hyperbolic.kleinPoint, idealPointMatrix]
  | coe z =>
    have hN : Complex.normSq z + 1 ≠ 0 := (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _)
      one_pos).ne'
    ext i
    fin_cases i <;>
      simp [idealPoint, centralProjection, Hyperbolic.kleinPoint, idealPointMatrix, hN]

/-- The boundary of the upper half-space fills the sphere at infinity. -/
theorem range_idealPoint : Set.range idealPoint = idealSphere 3 := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    induction y using OnePoint.rec with
    | infty =>
      refine ⟨(form_eq _ _).trans ?_, rfl⟩
      simp [lorentz_apply, idealPoint]
    | coe z =>
      refine centralProjection_mem_idealSphere ((form_eq _ _).trans ?_) ?_
      · simp [lorentz_apply, Complex.normSq_apply]
        ring
      · exact (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) one_pos).ne'
  · rintro ⟨h, h0⟩
    have h := (form_eq _ _).symm.trans h
    rw [lorentz_apply, h0] at h
    rcases eq_or_ne (x 3) 1 with h3 | h3
    · have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
      have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
      refine ⟨∞, ?_⟩
      ext i
      fin_cases i <;> simp [idealPoint, h0, h1, h2, h3]
    · have h4 : 1 - x 3 ≠ 0 := sub_ne_zero.2 h3.symm
      have hN : x 1 / (1 - x 3) * (x 1 / (1 - x 3)) + x 2 / (1 - x 3) * (x 2 / (1 - x 3)) =
          2 / (1 - x 3) - 1 := by
        field_simp
        linarith
      refine ⟨(⟨x 1 / (1 - x 3), x 2 / (1 - x 3)⟩ : ℂ), ?_⟩
      ext i
      fin_cases i <;> simp [idealPoint, centralProjection, hN, h0, h4]
      · field_simp
      · field_simp
      · field_simp
        ring

/-- A point of the boundary plane is a limit of the points over it. -/
theorem tendsto_kleinPoint (z : ℂ) :
    Tendsto (fun n : ℕ => kleinPoint (mk z (1 / (n + 1)) (by positivity))) atTop
      (𝓝 (idealPoint z)) := by
  have hN : ∀ t : ℝ, Complex.normSq z + t ^ 2 + 1 ≠ 0 := fun t =>
    (add_pos_of_nonneg_of_pos (add_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)) one_pos).ne'
  have hc : Continuous fun t : ℝ => (Fin.cons 1 ![2 * z.re / (Complex.normSq z + t ^ 2 + 1),
      2 * z.im / (Complex.normSq z + t ^ 2 + 1),
      (Complex.normSq z + t ^ 2 - 1) / (Complex.normSq z + t ^ 2 + 1)] : Fin 4 → ℝ) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const
    · exact continuous_const.div (by fun_prop) hN
    · exact continuous_const.div (by fun_prop) hN
    · exact Continuous.div (by fun_prop) (by fun_prop) hN
  have h := (hc.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have e : idealPoint z = Fin.cons 1 ![2 * z.re / (Complex.normSq z + 0 ^ 2 + 1),
      2 * z.im / (Complex.normSq z + 0 ^ 2 + 1),
      (Complex.normSq z + 0 ^ 2 - 1) / (Complex.normSq z + 0 ^ 2 + 1)] := by
    rw [idealPoint_eq_kleinPoint]
    ext i
    fin_cases i <;> simp [Hyperbolic.kleinPoint, idealPointMatrix, div_eq_inv_mul]
  rw [e]
  simp only [kleinPoint_eq_kleinCoord]
  exact h

end Published2.KleinModelTests

end
