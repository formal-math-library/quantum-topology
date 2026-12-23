/-
Tests for `Canon.Published2.Hyperbolic.Hull`: convex hulls in hyperbolic 3-space.
-/
import Canon.Hyperbolic.CuspCompactification
import Canon.Lemmas.Hyperbolic.CuspidalHalfSpace
import Canon.Lemmas.Hyperbolic.IdealSimplex
import Canon.Published2.HermitianModel.Sanity
import Canon.Published2.Hyperbolic.Hull

/-!
# Tests for hyperbolic convex hulls

* The hull of two points is the geodesic segment between them (`mem_hull_pair_iff`), the hull of one
  point is the point, and the hull of one point at infinity is empty.
* The hull of `0` and `∞` is the geodesic line with these end points, and the hull of four points at
  infinity is the ideal simplex of the library (`hull_range_ideal`).
* The hull is convex (`hull_union_hull`), lies in every half-space that contains the given points
  (`dist_le_dist_of_mem_hull`) and is carried along by isometries (`smul_mem_hull_iff`).
-/

namespace Published2.Hyperbolic.HullSanity

open _root_.Hyperbolic HermitianModel HermitianModel.Sanity
open scoped ComplexOrder MatrixGroups OnePoint

/-- The matrix of a point of hyperbolic space or of the sphere at infinity. -/
noncomputable def vec : UpperHalfSpace ⊕ OnePoint ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
  Sum.elim toHermitian idealPointMatrix

/-- Membership in a hull, in terms of the cone. -/
theorem mem_hull {S : Set (UpperHalfSpace ⊕ OnePoint ℂ)} {p : UpperHalfSpace} :
    p ∈ hull S ↔ toHermitian p ∈ PointedCone.hull ℝ (vec '' S) :=
  Iff.rfl

/-- A larger set has a larger hull. -/
theorem hull_mono {S T : Set (UpperHalfSpace ⊕ OnePoint ℂ)} (h : S ⊆ T) : hull S ⊆ hull T :=
  fun _ hp => Submodule.span_mono (Set.image_mono h) hp

/-- The points of `S` in hyperbolic space belong to its hull. -/
theorem subset_hull {S : Set (UpperHalfSpace ⊕ OnePoint ℂ)} {p : UpperHalfSpace}
    (h : Sum.inl p ∈ S) : p ∈ hull S :=
  Submodule.subset_span ⟨Sum.inl p, h, rfl⟩

/-- The hull is convex: adding points of the hull does not change it. -/
theorem hull_union_hull (S : Set (UpperHalfSpace ⊕ OnePoint ℂ)) :
    hull (S ∪ Sum.inl '' hull S) = hull S := by
  have h : PointedCone.hull ℝ (vec '' (S ∪ Sum.inl '' hull S)) ≤ PointedCone.hull ℝ (vec '' S) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx | ⟨q, hq, rfl⟩, rfl⟩
    · exact Submodule.subset_span ⟨x, hx, rfl⟩
    · exact hq
  exact Set.Subset.antisymm (fun p hp => h hp) (hull_mono Set.subset_union_left)

/-- The matrices of two points determine their distance. -/
theorem trace_adjugate_mul (p q : UpperHalfSpace) :
    ((toHermitian p).adjugate * toHermitian q).trace = ((2 * Real.cosh (dist p q) : ℝ) : ℂ) := by
  rw [← trace_inv_mul, Matrix.inv_def, det_toHermitian, Ring.inverse_one, one_smul]

/-- The hyperbolic cosines of the distances from a combination of two points. -/
theorem cosh_of_eq_add {p q r : UpperHalfSpace} {a b : ℝ}
    (h : toHermitian r = a • toHermitian p + b • toHermitian q) (s : UpperHalfSpace) :
    Real.cosh (dist s r) = a * Real.cosh (dist s p) + b * Real.cosh (dist s q) := by
  have h1 := trace_adjugate_mul s r
  rw [h, mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_smul, trace_adjugate_mul, trace_adjugate_mul] at h1
  have h2 := congrArg Complex.re h1
  simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul, Complex.ofReal_re] at h2
  linarith

/-- The determinant of a combination of two points. -/
theorem det_combination (p q : UpperHalfSpace) (a b : ℝ) :
    (a • toHermitian p + b • toHermitian q).det =
      ((a ^ 2 + b ^ 2 + 2 * a * b * Real.cosh (dist p q) : ℝ) : ℂ) := by
  have h := trace_adjugate_mul p q
  have hp := det_toHermitian p
  have hq := det_toHermitian q
  rw [Matrix.adjugate_fin_two, Matrix.trace_fin_two] at h
  rw [Matrix.det_fin_two] at hp hq ⊢
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h ⊢
  linear_combination a ^ 2 * hp + b ^ 2 * hq + a * b * h

/-- **The hull of two points is the geodesic segment between them**: it consists of the points `r`
with `d(p, r) + d(r, q) = d(p, q)`. -/
theorem mem_hull_pair_iff (p q r : UpperHalfSpace) :
    r ∈ hull {Sum.inl p, Sum.inl q} ↔ dist p r + dist r q = dist p q := by
  rw [mem_hull, Set.image_pair, PointedCone.hull, Submodule.mem_span_pair]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, h⟩
    replace h : toHermitian r = a • toHermitian p + b • toHermitian q := h.symm
    have hp := cosh_of_eq_add h p
    have hq := cosh_of_eq_add h q
    have hr := cosh_of_eq_add h r
    simp only [dist_self, Real.cosh_zero, mul_one] at hp hq hr
    rw [dist_comm q r, dist_comm q p] at hq
    rw [dist_comm r p] at hr
    have hD := Real.cosh_sq (dist p q)
    have hx := Real.cosh_sq (dist p r)
    have hy := Real.cosh_sq (dist r q)
    have sx : Real.sinh (dist p r) = b * Real.sinh (dist p q) := by
      refine (pow_left_inj₀ (Real.sinh_nonneg_iff.2 dist_nonneg)
        (mul_nonneg hb (Real.sinh_nonneg_iff.2 dist_nonneg)) two_ne_zero).1 ?_
      rw [mul_pow, ← sub_eq_iff_eq_add.2 hx, ← sub_eq_iff_eq_add.2 hD]
      rw [hp, hq] at hr
      rw [hp]
      linear_combination -hr
    have sy : Real.sinh (dist r q) = a * Real.sinh (dist p q) := by
      refine (pow_left_inj₀ (Real.sinh_nonneg_iff.2 dist_nonneg)
        (mul_nonneg ha (Real.sinh_nonneg_iff.2 dist_nonneg)) two_ne_zero).1 ?_
      rw [mul_pow, ← sub_eq_iff_eq_add.2 hy, ← sub_eq_iff_eq_add.2 hD]
      rw [hp, hq] at hr
      rw [hq]
      linear_combination -hr
    have key : Real.cosh (dist p r + dist r q) = Real.cosh (dist p q) := by
      rw [Real.cosh_add, sx, sy, hp, hq]
      rw [hp, hq] at hr
      have e : b * Real.sinh (dist p q) * (a * Real.sinh (dist p q)) =
        a * b * (Real.cosh (dist p q) ^ 2 - 1) := by rw [hD]; ring
      rw [e]
      linear_combination -Real.cosh (dist p q) * hr
    exact Real.cosh_strictMonoOn.injOn (add_nonneg dist_nonneg dist_nonneg) dist_nonneg key
  · intro h
    rcases eq_or_ne p q with rfl | hpq
    · refine ⟨1, 0, ?_⟩
      rw [dist_comm r, dist_self, ← two_mul, mul_eq_zero, dist_eq_zero] at h
      simp [h.resolve_left two_ne_zero, vec]
    have hD : 0 < Real.sinh (dist p q) := Real.sinh_pos_iff.2 (dist_pos.2 hpq)
    have hx : 0 ≤ Real.sinh (dist p r) := Real.sinh_nonneg_iff.2 dist_nonneg
    have hy : 0 ≤ Real.sinh (dist r q) := Real.sinh_nonneg_iff.2 dist_nonneg
    set a := Real.sinh (dist r q) / Real.sinh (dist p q) with ha
    set b := Real.sinh (dist p r) / Real.sinh (dist p q) with hb
    have hsum : Real.sinh (dist p q) =
        Real.sinh (dist p r) * Real.cosh (dist r q) +
          Real.cosh (dist p r) * Real.sinh (dist r q) := by rw [← h, Real.sinh_add]
    have hcosh : Real.cosh (dist p q) =
        Real.cosh (dist p r) * Real.cosh (dist r q) +
          Real.sinh (dist p r) * Real.sinh (dist r q) := by rw [← h, Real.cosh_add]
    -- the combination is the matrix of a point
    have hdet : (a • toHermitian p + b • toHermitian q).det = 1 := by
      rw [det_combination, Complex.ofReal_eq_one, ha, hb]
      have e1 := Real.cosh_sq (dist p r)
      have e2 := Real.cosh_sq (dist r q)
      field_simp
      rw [hcosh, hsum]
      linear_combination -Real.sinh (dist r q) ^ 2 * e1 - Real.sinh (dist p r) ^ 2 * e2
    have hpos : (a • toHermitian p + b • toHermitian q).PosDef := by
      have ha0 : 0 ≤ a := by positivity
      have hb0 : 0 ≤ b := by positivity
      rcases ha0.eq_or_lt with h0 | h0
      · have hb1 : 0 < b := hb0.lt_of_ne fun h => by simp [← h0, ← h] at hdet
        rw [← h0, zero_smul, zero_add]
        exact (posDef_toHermitian q).smul hb1
      · exact ((posDef_toHermitian p).smul h0).add_posSemidef
          ((posDef_toHermitian q).posSemidef.smul hb0)
    have hs := toHermitian_ofHermitian hpos hdet
    have h1 := cosh_of_eq_add hs r
    have h2 : dist r (ofHermitian _ hpos) = 0 := by
      by_contra hne
      refine (Real.one_lt_cosh.2 hne).ne' ?_
      rw [h1, dist_comm r p, ha, hb]
      field_simp
      rw [hsum]
      ring
    exact ⟨⟨a, by positivity⟩, ⟨b, by positivity⟩,
      (hs.symm.trans (congrArg toHermitian (dist_eq_zero.1 h2).symm) :)⟩

/-- The hull of a single point is this point. -/
theorem hull_singleton (p : UpperHalfSpace) : hull {Sum.inl p} = {p} := by
  ext r
  have h := mem_hull_pair_iff p p r
  rw [Set.pair_eq_singleton] at h
  rw [h, dist_comm p r, dist_self, ← two_mul, mul_eq_zero, dist_eq_zero]
  simp

/-- The hull of a single point at infinity is empty. -/
theorem hull_singleton_ideal (x : OnePoint ℂ) : hull {Sum.inr x} = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun p hp => ?_
  rw [mem_hull, Set.image_singleton, PointedCone.hull, Submodule.mem_span_singleton] at hp
  obtain ⟨c, hc⟩ := hp
  have h : (vec (Sum.inr x)).det = 0 := by
    induction x using OnePoint.rec <;>
      simp [vec, idealPointMatrix, Matrix.det_fin_two, Complex.normSq_eq_conj_mul_self, mul_comm]
  have h1 : ((c : ℝ) • vec (Sum.inr x)).det = 1 := hc ▸ det_toHermitian p
  rw [Matrix.det_smul_of_tower, h, smul_zero] at h1
  exact zero_ne_one h1

/-- The hull of `0` and `∞` is the vertical geodesic line between them. -/
theorem hull_zero_infty :
    hull {Sum.inr ((0 : ℂ) : OnePoint ℂ), Sum.inr ∞} = {p | p.z = 0} := by
  ext p
  have ht : (p.t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p.t_pos.ne'
  rw [mem_hull, Set.image_pair, PointedCone.hull, Submodule.mem_span_pair, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, b, h⟩
    have := congrFun (congrFun h 0) 1
    simpa [vec, idealPointMatrix, toHermitian, p.t_pos.ne'] using this.symm
  · intro h
    refine ⟨⟨p.t⁻¹, inv_nonneg.2 p.t_pos.le⟩, ⟨p.t, p.t_pos.le⟩, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [vec, idealPointMatrix, toHermitian, h, sq, ht]

/-- The hull of four points at infinity is the ideal simplex that they span. -/
theorem hull_range_ideal (v : Fin 4 → OnePoint ℂ) :
    hull (Set.range fun i => Sum.inr (v i)) = idealSimplex v := by
  ext p
  rw [mem_hull, ← Set.range_comp, PointedCone.hull, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun i => c i, fun i => (c i).2, by rw [← toHermitian_eq_herm, ← hc]; rfl⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨fun i => ⟨c i, hc i⟩, by rw [toHermitian_eq_herm, h]; rfl⟩

/-- A matrix of `SL(2, ℂ)` acts on the matrices of points up to positive multiples. -/
theorem exists_smul_vec (g : SL(2, ℂ)) (x : UpperHalfSpace ⊕ OnePoint ℂ) :
    ∃ κ : ℝ, 0 < κ ∧ g.1 * vec x * g.1.conjTranspose =
      κ • vec (Sum.map (g • ·) (moebiusAtInfinity g) x) := by
  rcases x with p | x
  · exact ⟨1, one_pos, by rw [one_smul]; exact (toHermitian_smul g p).symm⟩
  · exact exists_smul_idealPointMatrix g x

/-- An isometry of hyperbolic space, given by a Möbius transformation, carries the hull of a set
into the hull of its image. -/
theorem smul_mem_hull (g : SL(2, ℂ)) {S : Set (UpperHalfSpace ⊕ OnePoint ℂ)} {p : UpperHalfSpace}
    (hp : p ∈ hull S) : g • p ∈ hull (Sum.map (g • ·) (moebiusAtInfinity g) '' S) := by
  have key : ∀ M ∈ PointedCone.hull ℝ (vec '' S), g.1 * M * g.1.conjTranspose ∈
      PointedCone.hull ℝ (vec '' (Sum.map (g • ·) (moebiusAtInfinity g) '' S)) := by
    intro M hM
    induction hM using Submodule.span_induction with
    | mem M hM =>
      obtain ⟨x, hx, rfl⟩ := hM
      obtain ⟨κ, hκ, h⟩ := exists_smul_vec g x
      rw [h]
      exact Submodule.smul_mem _ (⟨κ, hκ.le⟩ : NNReal)
        (Submodule.subset_span ⟨_, ⟨x, hx, rfl⟩, rfl⟩)
    | zero => simp
    | add M N _ _ hM hN => rw [mul_add, add_mul]; exact add_mem hM hN
    | smul c M _ hM => rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ c hM
  rw [mem_hull, toHermitian_smul]
  exact key _ hp

/-- An isometry of hyperbolic space carries the hull of a set onto the hull of its image. -/
theorem smul_mem_hull_iff (g : SL(2, ℂ)) (S : Set (UpperHalfSpace ⊕ OnePoint ℂ))
    (p : UpperHalfSpace) :
    g • p ∈ hull (Sum.map (g • ·) (moebiusAtInfinity g) '' S) ↔ p ∈ hull S := by
  refine ⟨fun h => ?_, smul_mem_hull g⟩
  have h1 := smul_mem_hull g⁻¹ h
  have h2 : ∀ x : UpperHalfSpace ⊕ OnePoint ℂ, Sum.map (g⁻¹ • ·) (moebiusAtInfinity g⁻¹)
      (Sum.map (g • ·) (moebiusAtInfinity g) x) = x := by
    rintro (x | x) <;> simp [moebiusAtInfinity_inv_apply]
  rwa [inv_smul_smul, Set.image_image, Set.image_congr' h2, Set.image_id'] at h1

/-- Half-spaces are convex: if all points of `S` are at least as near to `a` as to `b`, then so are
the points of the hull of `S`. -/
theorem dist_le_dist_of_mem_hull {S : Set UpperHalfSpace} {a b : UpperHalfSpace}
    (h : ∀ p ∈ S, dist a p ≤ dist b p) {r : UpperHalfSpace} (hr : r ∈ hull (Sum.inl '' S)) :
    dist a r ≤ dist b r := by
  have key : ∀ M ∈ PointedCone.hull ℝ (vec '' (Sum.inl '' S)),
      (((toHermitian a).adjugate * M).trace).re ≤ (((toHermitian b).adjugate * M).trace).re := by
    intro M hM
    induction hM using Submodule.span_induction with
    | mem M hM =>
      obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hM
      have : Real.cosh (dist a p) ≤ Real.cosh (dist b p) := Real.cosh_le_cosh.2
        (by rw [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg]; exact h p hp)
      simpa [vec, trace_adjugate_mul] using this
    | zero => simp
    | add M N _ _ hM hN => simpa [mul_add] using add_le_add hM hN
    | smul c M _ hM =>
      have e : ∀ z : ℂ, (c • z).re = (c : ℝ) * z.re := fun z => Complex.smul_re (c : ℝ) z
      rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, e, e]
      exact mul_le_mul_of_nonneg_left hM c.2
  have := key _ hr
  simpa [trace_adjugate_mul, Real.cosh_le_cosh, abs_of_nonneg dist_nonneg] using this

end Published2.Hyperbolic.HullSanity
