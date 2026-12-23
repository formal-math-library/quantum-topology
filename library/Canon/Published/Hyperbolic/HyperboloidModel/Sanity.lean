import Canon.Published.Hyperbolic.HyperboloidModel
import Canon.Lemmas.Links.Hyperbolic.Hyperboloid
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

/-!
# Tests for the hyperboloid model as a metric space

The distance of the hyperboloid model satisfies `cosh d(x, y) = x₀ y₀ - x₁ y₁ - ⋯ - xₙ yₙ` and
generates the topology of a subset of `ℝⁿ⁺¹`. In dimension `0` the model is a point and in
dimension `1` it is the line, with the coordinates `(cosh t, sinh t)`. The upper half-space
`Uⁿ⁺¹` and the upper half-plane have hyperboloid coordinates, and the Euclidean plane has none.
The curves `cosh t • x + sinh t • v` are geodesics, and the matrices of the Lorentz group act by
isometries.
-/

namespace Published.Hyperbolic

namespace HyperboloidModelSanity

open Hyperboloid HyperboloidModel

variable {n : ℕ}

/-- The hyperbolic cosine of the distance in coordinates. -/
theorem cosh_dist_eq (x y : HyperboloidModel n) :
    Real.cosh (dist x y) =
      x.coord 0 * y.coord 0 - ∑ i : Fin n, x.coord i.succ * y.coord i.succ := by
  rw [cosh_dist, minkowskiForm]
  ring

/-- Coordinates of a metric space are hyperboloid coordinates exactly when they fill the upper
sheet of the hyperboloid and give the distance by `cosh d(p, q) = -⟨x(p), x(q)⟩`. -/
theorem isHyperboloidCoordinates_iff {X : Type*} [MetricSpace X] {x : X → Fin (n + 1) → ℝ} :
    IsHyperboloidCoordinates x ↔ Set.range x = upperSheet n ∧
      ∀ p q, Real.cosh (dist p q) = -minkowskiForm (x p) (x q) := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨Set.Subset.antisymm ?_ fun v hv => ?_, fun p q => ?_⟩
    · rintro _ ⟨p, rfl⟩
      rw [he]
      exact (e p).coord_mem
    · exact ⟨e.symm (.mk v hv), by rw [he, e.apply_symm_apply, coord_mk]⟩
    · rw [he, he, ← cosh_dist, e.dist_eq]
  · rintro ⟨hr, hd⟩
    have hx (p : X) : x p ∈ upperSheet n := hr ▸ Set.mem_range_self p
    have hi : Isometry fun p => HyperboloidModel.mk (x p) (hx p) :=
      Isometry.of_dist_eq fun p q => by
        refine Real.cosh_injOn dist_nonneg dist_nonneg ?_
        rw [cosh_dist, hd, coord_mk, coord_mk]
    refine ⟨⟨Equiv.ofBijective _ ⟨hi.injective, fun v => ?_⟩, hi⟩, fun p => rfl⟩
    obtain ⟨p, hp⟩ : v.coord ∈ Set.range x := by
      rw [hr]
      exact v.coord_mem
    exact ⟨p, HyperboloidModel.ext hp⟩

/-- The points of the hyperboloid model have themselves as hyperboloid coordinates. -/
theorem isHyperboloidCoordinates_coord :
    IsHyperboloidCoordinates (HyperboloidModel.coord : HyperboloidModel n → Fin (n + 1) → ℝ) :=
  ⟨IsometryEquiv.refl _, fun _ => rfl⟩

/-- Hyperbolic space of dimension `0` is a point. -/
theorem subsingleton_zero : Subsingleton (HyperboloidModel 0) :=
  ⟨fun x y => eq_of_neg_minkowskiForm_eq_one <| by
    have hx := x.coord_mem.1
    have hy := y.coord_mem.1
    have hx0 := x.coord_mem.2
    have hy0 := y.coord_mem.2
    simp only [minkowskiForm, Finset.univ_eq_empty, Finset.sum_empty, add_zero, neg_inj,
      neg_neg] at hx hy ⊢
    nlinarith⟩

/-- The hyperbolic line is the real line: `t ↦ (cosh t, sinh t)` are hyperboloid coordinates. -/
theorem isHyperboloidCoordinates_real :
    IsHyperboloidCoordinates fun t : ℝ => ![Real.cosh t, Real.sinh t] := by
  refine isHyperboloidCoordinates_iff.2 ⟨Set.Subset.antisymm ?_ fun v hv => ?_, fun s t => ?_⟩
  · rintro _ ⟨t, rfl⟩
    refine ⟨?_, Real.cosh_pos t⟩
    have := Real.cosh_sq_sub_sinh_sq t
    simp [minkowskiForm]
    nlinarith
  · refine ⟨Real.arsinh (v 1), ?_⟩
    have h1 := hv.1
    simp [minkowskiForm] at h1
    have h2 : √(1 + v 1 ^ 2) = v 0 := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) hv.2.le]
      linarith
    funext i
    fin_cases i
    · simp [Real.cosh_arsinh, h2]
    · simp
  · rw [Real.dist_eq, Real.cosh_abs, Real.cosh_sub]
    simp [minkowskiForm]
    ring

/-- A geodesic line is not the hyperbolic plane: the coordinates `(cosh t, sinh t, 0)` of the points
of the real line give the right distances and do not fill the upper sheet. -/
theorem not_isHyperboloidCoordinates_line :
    ¬ IsHyperboloidCoordinates fun t : ℝ => ![Real.cosh t, Real.sinh t, 0] := by
  intro h
  have hv : ![√2, 0, 1] ∈ upperSheet 2 :=
    ⟨by simp [minkowskiForm, Fin.sum_univ_two]; norm_num, by simp⟩
  rw [← (isHyperboloidCoordinates_iff.1 h).1] at hv
  obtain ⟨t, ht⟩ := hv
  have h2 := congrFun ht 2
  simp at h2

/-- The standard map from the upper half-space `Uⁿ⁺¹` to the hyperboloid gives the half-space
hyperboloid coordinates. -/
theorem isHyperboloidCoordinates_hyperboloidPoint :
    IsHyperboloidCoordinates (hyperboloidPoint (n := n)) := by
  refine isHyperboloidCoordinates_iff.2 ⟨Set.Subset.antisymm ?_ fun v hv => ?_, fun x y => ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact hyperboloidPoint_mem_upperSheet x
  · exact exists_hyperboloidPoint_eq hv
  · rw [minkowskiForm_hyperboloidPoint, neg_neg]

/-- The upper half-plane has the hyperboloid coordinates
`((|z|² + 1) / 2y, x / y, (|z|² - 1) / 2y)` of a point `z = x + iy`. -/
theorem isHyperboloidCoordinates_upperHalfPlane :
    IsHyperboloidCoordinates fun z : UpperHalfPlane =>
      ![(Complex.normSq z + 1) / (2 * z.im), z.re / z.im, (Complex.normSq z - 1) / (2 * z.im)] := by
  have form (z w : UpperHalfPlane) : Real.cosh (dist z w) = -minkowskiForm
      ![(Complex.normSq z + 1) / (2 * z.im), z.re / z.im, (Complex.normSq z - 1) / (2 * z.im)]
      ![(Complex.normSq w + 1) / (2 * w.im), w.re / w.im,
        (Complex.normSq w - 1) / (2 * w.im)] := by
    have hz := z.im_pos
    have hw := w.im_pos
    rw [UpperHalfPlane.cosh_dist, Complex.dist_eq, ← Complex.normSq_eq_norm_sq]
    simp [minkowskiForm, Fin.sum_univ_two, Complex.normSq_apply]
    field_simp
    ring
  refine isHyperboloidCoordinates_iff.2 ⟨Set.Subset.antisymm ?_ fun v hv => ?_, form⟩
  · rintro _ ⟨z, rfl⟩
    have hz := z.im_pos
    refine ⟨?_, ?_⟩
    · have := form z z
      rw [dist_self, Real.cosh_zero] at this
      linarith
    · have := Complex.normSq_nonneg z
      change 0 < (Complex.normSq z + 1) / (2 * z.im)
      positivity
  · obtain ⟨hv1, hv0⟩ := hv
    simp only [minkowskiForm, Fin.sum_univ_two] at hv1
    change -(v 0 * v 0) + (v 1 * v 1 + v 2 * v 2) = -1 at hv1
    have hd : 0 < v 0 - v 2 := by
      by_contra hneg
      nlinarith [mul_self_nonneg (v 1)]
    refine ⟨⟨⟨v 1 / (v 0 - v 2), 1 / (v 0 - v 2)⟩, by simpa using hd⟩, funext fun i => ?_⟩
    have hn : (v 1 / (v 0 - v 2)) * (v 1 / (v 0 - v 2)) + 1 / (v 0 - v 2) * (1 / (v 0 - v 2)) =
        (v 0 + v 2) / (v 0 - v 2) := by
      field_simp
      linarith
    fin_cases i
    · change (Complex.normSq _ + 1) / (2 * (1 / (v 0 - v 2))) = v 0
      rw [Complex.normSq_apply]
      change ((v 1 / (v 0 - v 2)) * (v 1 / (v 0 - v 2)) + 1 / (v 0 - v 2) * (1 / (v 0 - v 2)) + 1) /
        (2 * (1 / (v 0 - v 2))) = v 0
      rw [hn]
      field_simp
      ring
    · change v 1 / (v 0 - v 2) / (1 / (v 0 - v 2)) = v 1
      field_simp
    · change (Complex.normSq _ - 1) / (2 * (1 / (v 0 - v 2))) = v 2
      rw [Complex.normSq_apply]
      change ((v 1 / (v 0 - v 2)) * (v 1 / (v 0 - v 2)) + 1 / (v 0 - v 2) * (1 / (v 0 - v 2)) - 1) /
        (2 * (1 / (v 0 - v 2))) = v 2
      rw [hn]
      field_simp
      ring

/-- The point `m` half way between `q` and `r` satisfies
`cosh d(p, q) + cosh d(p, r) = 2 cosh (d(q, r) / 2) cosh d(p, m)` for every point `p`. -/
theorem cosh_dist_add_cosh_dist (p q r m : HyperboloidModel n) {t : ℝ} (hq : dist q m = t)
    (hr : dist r m = t) (hqr : dist q r = 2 * t) :
    Real.cosh (dist p q) + Real.cosh (dist p r) = 2 * Real.cosh t * Real.cosh (dist p m) := by
  have h1 := cosh_dist q m
  have h2 := cosh_dist r m
  have h3 := cosh_dist q r
  rw [hq] at h1
  rw [hr] at h2
  rw [hqr, Real.cosh_two_mul, Real.sinh_sq] at h3
  set c := Real.cosh t
  set v := q.coord + (1 : ℝ) • r.coord + (-(2 * c)) • m.coord with hv
  have hvw (w : Fin (n + 1) → ℝ) : minkowskiForm v w =
      minkowskiForm q.coord w + minkowskiForm r.coord w - 2 * c * minkowskiForm m.coord w := by
    have e1 := minkowskiForm_add_smul (-(2 * c)) 0 (q.coord + (1 : ℝ) • r.coord) m.coord w 0
    have e2 := minkowskiForm_add_smul 1 0 q.coord r.coord w 0
    simp only [zero_smul, add_zero, zero_mul, mul_zero] at e1 e2
    rw [hv, e1, e2]
    ring
  have hm : minkowskiForm m.coord v = 0 := by
    rw [minkowskiForm_comm, hvw, m.coord_mem.1]
    linarith
  have hvv : minkowskiForm v v = 0 := by
    rw [hvw, hm, minkowskiForm_comm q.coord, minkowskiForm_comm r.coord, hvw, hvw,
      q.coord_mem.1, r.coord_mem.1, minkowskiForm_comm r.coord q.coord,
      minkowskiForm_comm m.coord q.coord, minkowskiForm_comm m.coord r.coord,
      show minkowskiForm q.coord m.coord = -c by linarith,
      show minkowskiForm r.coord m.coord = -c by linarith]
    linarith
  have hw : minkowskiForm m.coord (p.coord + minkowskiForm p.coord m.coord • m.coord) = 0 := by
    have e := minkowskiForm_add_smul 0 (minkowskiForm p.coord m.coord) m.coord 0 p.coord m.coord
    simp only [zero_smul, add_zero, zero_mul] at e
    rw [e, m.coord_mem.1, minkowskiForm_comm m.coord]
    ring
  have h := minkowskiForm_sq_le m hm hw
  have e := minkowskiForm_add_smul 0 (minkowskiForm p.coord m.coord) v 0 p.coord m.coord
  simp only [zero_smul, add_zero, zero_mul] at e
  rw [hvv, zero_mul, e, minkowskiForm_comm v m.coord, hm, mul_zero, add_zero] at h
  have h4 : minkowskiForm v p.coord = 0 := pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm h (sq_nonneg _))
  rw [hvw] at h4
  rw [cosh_dist, cosh_dist, cosh_dist, minkowskiForm_comm p.coord, minkowskiForm_comm p.coord,
    minkowskiForm_comm p.coord]
  linarith

/-- The Euclidean plane has no hyperboloid coordinates. -/
theorem not_isHyperboloidCoordinates_plane (x : EuclideanSpace ℝ (Fin 2) → Fin (n + 1) → ℝ) :
    ¬ IsHyperboloidCoordinates x := by
  rintro ⟨e, -⟩
  have d (a b c d : ℝ) : dist (e !₂[a, b]) (e !₂[c, d]) = √((a - c) ^ 2 + (b - d) ^ 2) := by
    rw [e.dist_eq, EuclideanSpace.dist_eq]
    simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  have h := cosh_dist_add_cosh_dist (e !₂[0, 3]) (e !₂[4, 0]) (e !₂[-4, 0]) (e !₂[0, 0]) (t := 4)
    (by rw [d, Real.sqrt_eq_iff_mul_self_eq] <;> norm_num)
    (by rw [d, Real.sqrt_eq_iff_mul_self_eq] <;> norm_num)
    (by rw [d, Real.sqrt_eq_iff_mul_self_eq] <;> norm_num)
  rw [d, d, d, show √(((0 : ℝ) - 4) ^ 2 + (3 - 0) ^ 2) = 5 by
      rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num,
    show √(((0 : ℝ) - -4) ^ 2 + (3 - 0) ^ 2) = 5 by
      rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num,
    show √(((0 : ℝ) - 0) ^ 2 + (3 - 0) ^ 2) = 3 by
      rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num] at h
  have h1 : Real.cosh (5 + 2) + Real.cosh 1 = 2 * Real.cosh 4 * Real.cosh 3 := by
    rw [show (5 + 2 : ℝ) = 4 + 3 by norm_num, show (1 : ℝ) = 4 - 3 by norm_num, Real.cosh_add,
      Real.cosh_sub]
    ring
  have h2 : 3 ≤ Real.cosh (2 * 1) := by
    have := Real.self_le_sinh_iff.2 (zero_le_one' ℝ)
    rw [Real.cosh_two_mul, Real.cosh_sq]
    nlinarith
  rw [← h1, Real.cosh_add] at h
  have h3 := Real.cosh_pos 5
  have h4 := Real.cosh_pos 1
  have h5 := mul_pos (Real.sinh_pos_iff.2 (show (0 : ℝ) < 5 by norm_num))
    (Real.sinh_pos_iff.2 (show (0 : ℝ) < 2 by norm_num))
  rw [mul_one] at h2
  nlinarith

/-- The matrices of the Lorentz group act on the upper sheet by isometries: with `p ↦ x(p)`, also
`p ↦ A x(p)` are hyperboloid coordinates. -/
theorem isHyperboloidCoordinates_mulVec {X : Type*} [MetricSpace X] {x : X → Fin (n + 1) → ℝ}
    (hx : IsHyperboloidCoordinates x) {A : GL (Fin (n + 1)) ℝ} (hA : A ∈ lorentzGroup n) :
    IsHyperboloidCoordinates fun p => (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).mulVec (x p) := by
  obtain ⟨hr, hd⟩ := isHyperboloidCoordinates_iff.1 hx
  refine isHyperboloidCoordinates_iff.2 ⟨Set.Subset.antisymm ?_ fun v hv => ?_, fun p q => ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact (hA.2 _).2 (hr ▸ Set.mem_range_self p)
  · have hw : ((A⁻¹ : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).mulVec v ∈
        Set.range x := by
      rw [hr]
      exact (((lorentzGroup n).inv_mem hA).2 v).2 hv
    obtain ⟨p, hp⟩ := hw
    refine ⟨p, ?_⟩
    change (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).mulVec (x p) = v
    rw [hp, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mulVec]
  · rw [hA.1, hd]

/-- The curve `t ↦ cosh t • x + sinh t • v`, for a tangent vector `v` of length `1` at `x`, is a
geodesic line with unit speed. -/
theorem dist_geodesic (x : HyperboloidModel n) {v : Fin (n + 1) → ℝ}
    (hv : minkowskiForm x.coord v = 0) (hv1 : minkowskiForm v v = 1) :
    ∃ γ : ℝ → HyperboloidModel n, (∀ t, (γ t).coord = Real.cosh t • x.coord + Real.sinh t • v) ∧
      ∀ s t, dist (γ s) (γ t) = |s - t| := by
  have h (s t : ℝ) : minkowskiForm (Real.cosh s • x.coord + Real.sinh s • v)
      (Real.cosh t • x.coord + Real.sinh t • v) = -Real.cosh (s - t) := by
    have e1 := minkowskiForm_add_smul (Real.sinh s) (Real.sinh t) (Real.cosh s • x.coord) v
      (Real.cosh t • x.coord) v
    have e2 (a b : ℝ) (u w : Fin (n + 1) → ℝ) :
        minkowskiForm (a • u) (b • w) = a * b * minkowskiForm u w := by
      simpa [minkowskiForm] using minkowskiForm_add_smul a b 0 u 0 w
    have e3 := e2 (Real.cosh s) 1 x.coord v
    have e4 := e2 1 (Real.cosh t) v x.coord
    rw [one_smul] at e3 e4
    rw [e1, e2, e3, e4, minkowskiForm_comm v, hv, hv1, x.coord_mem.1, Real.cosh_sub]
    ring
  have h0 (t : ℝ) : 0 < Real.cosh t * x.coord 0 + Real.sinh t * v 0 := by
    have hx1 := x.coord_mem.1
    have hx0 := x.coord_mem.2
    simp only [minkowskiForm] at hx1 hv hv1
    have h1 := Finset.sum_mul_mul_self_le Finset.univ (fun i : Fin n => x.coord i.succ)
      fun i => v i.succ
    rw [show ∑ i : Fin n, x.coord i.succ * v i.succ = x.coord 0 * v 0 by linarith,
      show ∑ i : Fin n, x.coord i.succ * x.coord i.succ = x.coord 0 * x.coord 0 - 1 by linarith,
      show ∑ i : Fin n, v i.succ * v i.succ = v 0 * v 0 + 1 by linarith] at h1
    have h2 : (Real.sinh t * v 0) ^ 2 < (Real.cosh t * x.coord 0) ^ 2 := by
      rw [mul_pow, mul_pow, Real.cosh_sq]
      nlinarith [sq_nonneg (Real.sinh t), mul_pos hx0 hx0]
    have h3 := abs_lt_of_sq_lt_sq h2 (mul_pos (Real.cosh_pos t) hx0).le
    linarith [neg_abs_le (Real.sinh t * v 0)]
  have hm (t : ℝ) : Real.cosh t • x.coord + Real.sinh t • v ∈ upperSheet n :=
    ⟨by rw [h, sub_self, Real.cosh_zero], h0 t⟩
  refine ⟨fun t => .mk _ (hm t), fun t => rfl,
    fun s t => Real.cosh_injOn dist_nonneg (Set.mem_Ici.2 (abs_nonneg _)) ?_⟩
  rw [cosh_dist, coord_mk, coord_mk, h, neg_neg, Real.cosh_abs]

/-- The topology of the hyperbolic distance is the topology of the sheet as a subset of `ℝⁿ⁺¹`. -/
theorem isEmbedding_coord :
    Topology.IsEmbedding (HyperboloidModel.coord : HyperboloidModel n → Fin (n + 1) → ℝ) := by
  have hc (w : HyperboloidModel n) :
      Continuous fun x : HyperboloidModel n => minkowskiForm x.coord w.coord := by
    have : (fun x : HyperboloidModel n => minkowskiForm x.coord w.coord) =
        fun x => -Real.cosh (dist x w) := funext fun x => by rw [cosh_dist, neg_neg]
    rw [this]
    fun_prop
  have h0 : Continuous fun x : HyperboloidModel n => x.coord 0 := by
    have hw : Pi.single 0 1 ∈ upperSheet n := ⟨by simp [minkowskiForm], by simp⟩
    refine (hc (.mk _ hw)).neg.congr fun x => ?_
    simp [minkowskiForm]
  have hcoord : Continuous (HyperboloidModel.coord : HyperboloidModel n → Fin (n + 1) → ℝ) := by
    refine continuous_pi fun i => Fin.cases h0 (fun i => ?_) i
    have hw : Pi.single 0 √2 + Pi.single i.succ 1 ∈ upperSheet n :=
      ⟨by simp [minkowskiForm, Pi.single_apply]; norm_num, by simp⟩
    refine ((hc (.mk _ hw)).add (h0.mul_const √2)).congr fun x => ?_
    simp [minkowskiForm, Pi.single_apply]
  refine ⟨Topology.isInducing_iff_nhds.2 fun x => le_antisymm
    (Filter.map_le_iff_le_comap.1 hcoord.continuousAt) ?_, fun x y h => HyperboloidModel.ext h⟩
  refine Metric.nhds_basis_ball.ge_iff.2 fun ε hε => ?_
  refine Filter.mem_comap.2 ⟨{v | -minkowskiForm v x.coord < Real.cosh ε}, ?_, fun y hy => ?_⟩
  · refine IsOpen.mem_nhds (isOpen_lt ?_ continuous_const) ?_
    · simp only [minkowskiForm]
      fun_prop
    · rw [Set.mem_ofPred_eq, x.coord_mem.1, neg_neg, Real.one_lt_cosh]
      exact hε.ne'
  · rw [Metric.mem_ball, ← abs_of_nonneg (dist_nonneg (x := y) (y := x)), ← abs_of_pos hε,
      ← Real.cosh_lt_cosh, cosh_dist]
    exact hy

end HyperboloidModelSanity

end Published.Hyperbolic
