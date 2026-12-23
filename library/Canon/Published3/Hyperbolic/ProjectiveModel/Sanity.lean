import Canon.Geometry.Hyperbolic.Mostow
import Canon.Geometry.SpaceForm.Basic
import Canon.Hyperbolic.BorromeanStructure
import Canon.Published3.Hyperbolic.HyperboloidModel
import Canon.Published3.Hyperbolic.ProjectiveModel
import Canon.Published3.Hyperbolic.StraightSimplex.Sanity

/-!
# Tests for the projective model of hyperbolic space

* Values: the coordinates of a point and of its inverse image; the map in terms of Mathlib's
  homeomorphism from a Euclidean space to its unit ball; on the hyperbolic line the point with the
  parameter `s` goes to `tanh s`.
* Geodesic segments become Euclidean segments, and convex sets become convex sets.
* The hyperbolic distance in the coordinates of the model, in the plane `UpperHalfSpace.kleinDist`.
* `SpaceForm.centralProj` is the same projection, with the time coordinate in the last place.
* The coordinates of the model in dimension three are those of
  `Hyperbolic.IsBorromeanStructure.kleinCoord`.
-/

noncomputable section

namespace Published3.Hyperbolic.ProjectiveModelSanity

open Hyperboloid FurtherNotions.WeightFiltration Hyperboloid.ThickThinSanity

variable {n : ℕ}

/-- The coordinates of a point in the projective model. -/
theorem projectiveModel_apply (X : sheet n) (i : Fin n) :
    (projectiveModel n X : EuclideanSpace ℝ (Fin n)) i =
      (X : Fin (n + 1) → ℝ) i.succ / (X : Fin (n + 1) → ℝ) 0 :=
  inv_mul_eq_div _ _

/-- The point of the hyperboloid that belongs to a point `y` of the ball is `(1, y) / √(1 - ‖y‖²)`.
-/
theorem projectiveModel_symm_apply (y : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ((projectiveModel n).symm y : Fin (n + 1) → ℝ) =
      (√(1 - ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2))⁻¹ •
        Fin.cons 1 (y : EuclideanSpace ℝ (Fin n)) := by
  have h : -lorentzForm n (Fin.cons 1 (y : EuclideanSpace ℝ (Fin n))) =
      1 - ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
    rw [lorentzForm_eq, EuclideanSpace.real_norm_sq_eq]
    simp
  rw [← h]
  rfl

/-- The vertical projection of the hyperboloid to `ℝⁿ`, followed by Mathlib's homeomorphism from
`ℝⁿ` to its unit ball, is the projective model. -/
theorem projectiveModel_eq_unitBall (X : sheet n) :
    projectiveModel n X = Homeomorph.unitBall
      (WithLp.toLp 2 fun i => (X : Fin (n + 1) → ℝ) i.succ : EuclideanSpace ℝ (Fin n)) := by
  have h1 := X.2.1
  rw [lorentzForm_eq] at h1
  have h2 : (X : Fin (n + 1) → ℝ) 0 = √(1 +
      ‖(WithLp.toLp 2 fun i => (X : Fin (n + 1) → ℝ) i.succ : EuclideanSpace ℝ (Fin n))‖ ^ 2) := by
    rw [EuclideanSpace.real_norm_sq_eq, ← Real.sqrt_sq X.2.2.le]
    congr 1
    linarith
  refine Subtype.ext ?_
  rw [Homeomorph.unitBall_apply_coe, OpenPartialHomeomorph.univUnitBall_apply, ← h2]
  rfl

/-- On the hyperbolic line the point `(cosh s, sinh s)` goes to `tanh s`. -/
theorem projectiveModel_one (s : ℝ) (X : sheet 1)
    (hX : (X : Fin 2 → ℝ) = ![Real.cosh s, Real.sinh s]) :
    (projectiveModel 1 X : EuclideanSpace ℝ (Fin 1)) 0 = Real.tanh s := by
  rw [projectiveModel_apply, hX, Real.tanh_eq_sinh_div_cosh]
  rfl

/-- A point of the hyperboloid is on the ray of its image in the hyperplane `X₀ = 1`. -/
theorem smul_cons_projectiveModel (X : sheet n) :
    (X : Fin (n + 1) → ℝ) 0 • (Fin.cons 1 (projectiveModel n X : EuclideanSpace ℝ (Fin n)) :
      Fin (n + 1) → ℝ) = X := by
  exact funext (Fin.cases (mul_one _) fun i => mul_inv_cancel_left₀ X.2.2.ne' _)

/-- The projective model carries geodesic segments to Euclidean segments. -/
theorem image_straightSimplex_pair (x y : sheet n) :
    (fun z => (projectiveModel n z : EuclideanSpace ℝ (Fin n))) ''
        Set.range (straightSimplex ![x, y]) =
      segment ℝ (projectiveModel n x : EuclideanSpace ℝ (Fin n)) (projectiveModel n y) := by
  have hx := x.2.2
  have hy := y.2.2
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    obtain ⟨c, hc, h⟩ := exists_smul_straightSimplex_pair x y t
    generalize straightSimplex ![x, y] t = z at *
    have hz := z.2.2
    have h0 := congrFun h 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
    refine ⟨t 0 * (x : Fin (n + 1) → ℝ) 0 / (c * (z : Fin (n + 1) → ℝ) 0),
      t 1 * (y : Fin (n + 1) → ℝ) 0 / (c * (z : Fin (n + 1) → ℝ) 0),
      div_nonneg (mul_nonneg (stdSimplex.zero_le t 0) hx.le) (by positivity),
      div_nonneg (mul_nonneg (stdSimplex.zero_le t 1) hy.le) (by positivity),
      by rw [← add_div, h0, div_self (by positivity)], PiLp.ext fun i => ?_⟩
    have hi := congrFun h i.succ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    simp only [PiLp.add_apply, PiLp.smul_apply, projectiveModel_apply, smul_eq_mul]
    field_simp
    linarith
  · rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    obtain ⟨z, hz⟩ := (projectiveModel n).surjective ⟨_, (convex_ball _ _)
      (projectiveModel n x).2 (projectiveModel n y).2 ha hb hab⟩
    refine ⟨z, mem_range_straightSimplex_of_smul
      (a := (z : Fin (n + 1) → ℝ) 0 * (a / (x : Fin (n + 1) → ℝ) 0))
      (b := (z : Fin (n + 1) → ℝ) 0 * (b / (y : Fin (n + 1) → ℝ) 0))
      (mul_nonneg z.2.2.le (div_nonneg ha hx.le)) (mul_nonneg z.2.2.le (div_nonneg hb hy.le)) ?_,
      congrArg Subtype.val hz⟩
    refine funext (Fin.cases ?_ fun i => ?_)
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      rw [hab, mul_one]
    · have h : (projectiveModel n z : EuclideanSpace ℝ (Fin n)) i =
          a * (projectiveModel n x : EuclideanSpace ℝ (Fin n)) i +
            b * (projectiveModel n y : EuclideanSpace ℝ (Fin n)) i := by rw [hz]; rfl
      rw [projectiveModel_apply, projectiveModel_apply, projectiveModel_apply,
        div_eq_iff z.2.2.ne'] at h
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h]
      ring

/-- The convex subsets of hyperbolic space are those that are convex in the projective model. -/
theorem isConvex_iff (C : Set (sheet n)) : IsConvex C ↔
    Convex ℝ ((fun z => (projectiveModel n z : EuclideanSpace ℝ (Fin n))) '' C) := by
  have h : Function.Injective fun z => (projectiveModel n z : EuclideanSpace ℝ (Fin n)) :=
    Subtype.val_injective.comp (projectiveModel n).injective
  rw [convex_iff_segment_subset, Set.forall_mem_image]
  simp only [Set.forall_mem_image, ← image_straightSimplex_pair, Set.image_subset_image_iff h]
  rfl

/-- The hyperbolic distance in the projective model. -/
theorem cosh_hyperbolicDist (X Y : sheet n) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x = projectiveModel n X) (hy : y = projectiveModel n Y) :
    Real.cosh (Hyperboloid.hyperbolicDist (X : Fin (n + 1) → ℝ) Y) =
      (1 - inner ℝ x y) / (√(1 - ‖x‖ ^ 2) * √(1 - ‖y‖ ^ 2)) := by
  have h (X : sheet n) (x : EuclideanSpace ℝ (Fin n)) (hx : x = projectiveModel n X) :
      √(1 - ‖x‖ ^ 2) = ((X : Fin (n + 1) → ℝ) 0)⁻¹ := by
    have h0 := X.2.2
    have h1 := X.2.1
    rw [lorentzForm_eq] at h1
    rw [← Real.sqrt_sq (inv_pos.2 h0).le, EuclideanSpace.real_norm_sq_eq, hx]
    simp only [projectiveModel_apply, div_pow, ← Finset.sum_div]
    congr 1
    field_simp
    linarith
  rw [h X x hx, h Y y hy, Hyperboloid.hyperbolicDist, Real.cosh_arcosh
    (by linarith [minkowskiForm_le_neg_one (mem_upperSheet X) (mem_upperSheet Y)]), minkowskiForm,
    PiLp.inner_apply, hx, hy]
  have h0 := X.2.2
  have h1 := Y.2.2
  have h2 (i : Fin n) : inner ℝ ((projectiveModel n X : EuclideanSpace ℝ (Fin n)) i)
      ((projectiveModel n Y : EuclideanSpace ℝ (Fin n)) i) =
        (X : Fin (n + 1) → ℝ) i.succ * (Y : Fin (n + 1) → ℝ) i.succ /
          ((X : Fin (n + 1) → ℝ) 0 * (Y : Fin (n + 1) → ℝ) 0) := by
    rw [projectiveModel_apply, projectiveModel_apply, Real.inner_apply, div_mul_div_comm]
  simp only [h2, ← Finset.sum_div]
  field_simp
  ring

/-- In the hyperbolic plane the distance is `UpperHalfSpace.kleinDist` of the images. -/
theorem hyperbolicDist_eq_kleinDist (X Y : sheet 2) :
    Hyperboloid.hyperbolicDist (X : Fin 3 → ℝ) Y =
      UpperHalfSpace.kleinDist (projectiveModel 2 X) (projectiveModel 2 Y) := by
  have h0 : 0 ≤ 1 - ‖(projectiveModel 2 X : EuclideanSpace ℝ (Fin 2))‖ ^ 2 := by
    have := mem_ball_zero_iff.1 (projectiveModel 2 X).2
    nlinarith [norm_nonneg (projectiveModel 2 X : EuclideanSpace ℝ (Fin 2))]
  rw [UpperHalfSpace.kleinDist, Real.sqrt_mul h0, ← cosh_hyperbolicDist X Y rfl rfl]
  refine (Real.arcosh_cosh (Real.arcosh_nonneg ?_)).symm
  linarith [minkowskiForm_le_neg_one (mem_upperSheet X) (mem_upperSheet Y)]

/-- With the time coordinate in the last place the model is `SpaceForm.centralProj`. -/
theorem centralProj_eq_projectiveModel (X : sheet n) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (h : ∀ i : Fin n, x i.castSucc = (X : Fin (n + 1) → ℝ) i.succ)
    (h0 : x (Fin.last n) = (X : Fin (n + 1) → ℝ) 0) :
    SpaceForm.centralProj x = (projectiveModel n X : EuclideanSpace ℝ (Fin n)) :=
  PiLp.ext fun i => by
    rw [projectiveModel_apply, ← h, ← h0]
    rfl

/-- The coordinates of a point of the upper half-space in the projective model. -/
theorem projectiveModel_ofHalfSpace (p : _root_.Hyperbolic.UpperHalfSpace) (X : sheet 3)
    (hX : (X : Fin 4 → ℝ) = HyperboloidModel.ofHalfSpace p) (i : Fin 3) :
    (projectiveModel 3 X : EuclideanSpace ℝ (Fin 3)) i =
      _root_.Hyperbolic.IsBorromeanStructure.kleinCoord p i := by
  have ht := p.t_pos
  have hN : 0 < Complex.normSq p.z + p.t ^ 2 + 1 := by
    have := Complex.normSq_nonneg p.z
    positivity
  rw [projectiveModel_apply, hX]
  fin_cases i <;>
    simp [HyperboloidModel.ofHalfSpace, _root_.Hyperbolic.IsBorromeanStructure.kleinCoord] <;>
      field_simp

end Published3.Hyperbolic.ProjectiveModelSanity

end
