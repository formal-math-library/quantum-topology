import Canon.Geometry.Hyperbolic.ThickThin.Sanity
import Canon.Lemmas.Links2.StraightSimplex
import Canon.Lemmas.Links3.Hyperbolic.StraightSimplex
import Canon.Published2.GeodesicCone.Basic.Sanity
import Canon.Published2.StraightSimplex
import Canon.Published3.Hyperbolic.RayPoint.Sanity
import Canon.Published3.Hyperbolic.StraightSimplex

/-!
# Tests for straight simplices of hyperbolic space

* Straight simplices: the vertices; the faces; naturality for the isometries; the barycentre of a
  segment of the hyperbolic line goes to its midpoint; the image of a straight segment is the set of
  the points at which the triangle inequality for its ends is an equality. The image of a straight
  simplex is the convex hull of its vertices, in hyperbolic 3-space the set
  `StraightSimplex.simplex`, and the image of the iterated geodesic cone
  `GeodesicCone.straightSimplex` on the same vertices.
* The straightening: it keeps the vertices and the straight simplices and commutes with taking
  faces; the straightening of a path that is not constant and runs back to its start is constant.
* The geodesic cone: its vertex, the opposite face and the other faces; the segments from the vertex
  go to straight segments.
* Convex sets: the description by the hyperbolic distance and by the cone in `ℝⁿ⁺¹`; a convex set
  contains the straight simplices with vertices in it; half-spaces are convex, and a set of two
  points is not.
-/

noncomputable section

open Hyperboloid FurtherNotions.WeightFiltration Hyperboloid.ThickThinSanity

namespace Published3.Hyperbolic

variable {n k : ℕ}

/-- A vector on the ray of a point of the hyperboloid is projected to this point. -/
theorem centralProjection_eq_of_eq_smul {X : futureCone n} {x : sheet n} {c : ℝ} (hc : 0 < c)
    (h : (X : Fin (n + 1) → ℝ) = c • (x : Fin (n + 1) → ℝ)) : centralProjection X = x := by
  have h1 : c⁻¹ • (X : Fin (n + 1) → ℝ) = x := by
    rw [h, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  exact Subtype.ext ((centralProjection_unique X (inv_pos.2 hc) (h1 ▸ x.2)).trans h1)

/-- A future vector is a positive multiple of its central projection. -/
theorem exists_eq_smul_centralProjection (X : futureCone n) : ∃ c : ℝ, 0 < c ∧
    (X : Fin (n + 1) → ℝ) = c • (centralProjection X : Fin (n + 1) → ℝ) := by
  obtain ⟨c, hc, h⟩ := exists_centralProjection_eq_smul X
  exact ⟨c⁻¹, inv_pos.2 hc, by rw [h, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]⟩

/-- The central projection fixes the points of the hyperboloid. -/
theorem centralProjection_coe (x : sheet n) :
    centralProjection ⟨x, sheet_subset_futureCone x.2⟩ = x :=
  centralProjection_eq_of_eq_smul one_pos (one_smul _ _).symm

/-! ### Straight simplices -/

/-- The value of a straight simplex is the central projection of the point with the same barycentric
coordinates of the affine simplex. -/
theorem straightSimplex_apply (v : Fin (k + 1) → sheet n) (t : stdSimplex ℝ (Fin (k + 1))) :
    straightSimplex v t =
      centralProjection ⟨∑ i, t i • (v i : Fin (n + 1) → ℝ), sum_smul_mem_futureCone v t⟩ :=
  rfl

/-- A point of hyperbolic space on the ray of an affine combination of the vertices is the value of
the straight simplex. -/
theorem straightSimplex_eq {v : Fin (k + 1) → sheet n} {t : stdSimplex ℝ (Fin (k + 1))} {x : sheet n}
    {c : ℝ} (hc : 0 < c) (h : ∑ i, t i • (v i : Fin (n + 1) → ℝ) = c • (x : Fin (n + 1) → ℝ)) :
    straightSimplex v t = x :=
  straightSimplex_eq_of_sum_eq_smul hc h

/-- The value of a straight simplex is a positive multiple of an affine combination of the
vertices. -/
theorem exists_sum_eq_smul_straightSimplex (v : Fin (k + 1) → sheet n)
    (t : stdSimplex ℝ (Fin (k + 1))) : ∃ c : ℝ, 0 < c ∧
      ∑ i, t i • (v i : Fin (n + 1) → ℝ) = c • (straightSimplex v t : Fin (n + 1) → ℝ) :=
  exists_sum_eq_smul v t

/-- The vertices of a straight simplex. -/
theorem straightSimplex_vertex (v : Fin (k + 1) → sheet n) (i : Fin (k + 1)) :
    straightSimplex v (stdSimplex.vertex i) = v i :=
  straightSimplex_vertex_eq v i

/-- A map of the indices of the vertices: in particular the faces of a straight simplex are the
straight simplices on the remaining vertices. -/
theorem straightSimplex_map {m : ℕ} (f : Fin (m + 1) → Fin (k + 1)) (v : Fin (k + 1) → sheet n)
    (t : stdSimplex ℝ (Fin (m + 1))) :
    straightSimplex v (stdSimplex.map f t) = straightSimplex (v ∘ f) t :=
  straightSimplex_map_eq f v t

/-- Straight simplices are natural for the isometries of hyperbolic space, the linear maps that
preserve the hyperboloid. -/
theorem map_straightSimplex (g : (Fin (n + 1) → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ) (φ : sheet n → sheet n)
    (hφ : ∀ x, (φ x : Fin (n + 1) → ℝ) = g x) (v : Fin (k + 1) → sheet n)
    (t : stdSimplex ℝ (Fin (k + 1))) : φ (straightSimplex v t) = straightSimplex (φ ∘ v) t :=
  map_straightSimplex_eq g φ hφ v t

/-- The barycentre of the segment between two points `(cosh a, sinh a)` and `(cosh b, sinh b)` of
the hyperbolic line goes to their midpoint. -/
theorem straightSimplex_barycenter (a b : ℝ) (x y : sheet 1)
    (hx : (x : Fin 2 → ℝ) = ![Real.cosh a, Real.sinh a])
    (hy : (y : Fin 2 → ℝ) = ![Real.cosh b, Real.sinh b]) :
    (straightSimplex ![x, y] stdSimplex.barycenter : Fin 2 → ℝ) =
      ![Real.cosh ((a + b) / 2), Real.sinh ((a + b) / 2)] := by
  have hz : ![Real.cosh ((a + b) / 2), Real.sinh ((a + b) / 2)] ∈ sheet 1 :=
    ⟨by rw [lorentzForm_eq]; simp [Real.cosh_sq], Real.cosh_pos _⟩
  refine congrArg Subtype.val (straightSimplex_eq (x := ⟨_, hz⟩) (Real.cosh_pos ((a - b) / 2))
    (funext fun i => ?_))
  obtain ⟨c, d, rfl, rfl⟩ : ∃ c d, a = c + d ∧ b = c - d :=
    ⟨(a + b) / 2, (a - b) / 2, by ring, by ring⟩
  have h1 : (c + d + (c - d)) / 2 = c := by ring
  have h2 : (c + d - (c - d)) / 2 = d := by ring
  have h3 : ∀ j, (stdSimplex.barycenter : stdSimplex ℝ (Fin 2)) j = 1 / 2 := fun j =>
    (stdSimplex.barycenter_apply j).trans (by simp)
  change _ = (Real.cosh ((c + d - (c - d)) / 2) •
    ![Real.cosh ((c + d + (c - d)) / 2), Real.sinh ((c + d + (c - d)) / 2)]) i
  rw [h1, h2]
  fin_cases i <;>
    simp [Fin.sum_univ_succ, hx, hy, h3, Real.cosh_add, Real.cosh_sub, Real.sinh_add,
      Real.sinh_sub] <;> ring

/-- The value of a straight segment: with the barycentric coordinates `a` and `b`, it is on the ray
of `a x + b y`. -/
theorem exists_smul_straightSimplex_pair (x y : sheet n) (t : stdSimplex ℝ (Fin 2)) :
    ∃ c : ℝ, 0 < c ∧ t 0 • (x : Fin (n + 1) → ℝ) + t 1 • (y : Fin (n + 1) → ℝ) =
      c • (straightSimplex ![x, y] t : Fin (n + 1) → ℝ) := by
  obtain ⟨c, hc, h⟩ := exists_sum_eq_smul_straightSimplex ![x, y] t
  rw [Fin.sum_univ_two] at h
  exact ⟨c, hc, h⟩

/-- A point of hyperbolic space that is a combination of `x` and `y` with nonnegative coefficients
lies on the straight segment between them. -/
theorem mem_range_straightSimplex_of_smul {x y z : sheet n} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : (z : Fin (n + 1) → ℝ) = a • (x : Fin (n + 1) → ℝ) + b • (y : Fin (n + 1) → ℝ)) :
    z ∈ Set.range (straightSimplex ![x, y]) := by
  have hab : 0 < a + b := by
    rcases ha.eq_or_lt with rfl | ha'
    · rcases hb.eq_or_lt with rfl | hb'
      · have := z.2.2
        rw [h] at this
        simp at this
      · simpa using hb'
    · linarith
  refine ⟨⟨![a / (a + b), b / (a + b)], fun i => ?_, ?_⟩, straightSimplex_eq (inv_pos.2 hab) ?_⟩
  · fin_cases i <;> simp <;> positivity
  · rw [Fin.sum_univ_two]
    simp
    field_simp
  · rw [Fin.sum_univ_two, h, smul_add, smul_smul, smul_smul, inv_mul_eq_div, inv_mul_eq_div]
    rfl

/-- The points of hyperbolic space are the points of `Hyperboloid.upperSheet`. -/
theorem mem_upperSheet (x : sheet n) : (x : Fin (n + 1) → ℝ) ∈ upperSheet n := by
  rw [upperSheet_eq_sheet]
  exact x.2

/-- The image of a straight simplex with two vertices is the geodesic segment between them: the set
of the points at which the triangle inequality for the hyperbolic distance is an equality. -/
theorem mem_range_straightSimplex_pair (x y z : sheet n) :
    z ∈ Set.range (straightSimplex ![x, y]) ↔
      Hyperboloid.hyperbolicDist (x : Fin (n + 1) → ℝ) z +
        Hyperboloid.hyperbolicDist (z : Fin (n + 1) → ℝ) y =
          Hyperboloid.hyperbolicDist (x : Fin (n + 1) → ℝ) y := by
  have hxx : minkowskiForm (x : Fin (n + 1) → ℝ) x = -1 := (mem_upperSheet x).1
  have hyy : minkowskiForm (y : Fin (n + 1) → ℝ) y = -1 := (mem_upperSheet y).1
  have hzz : minkowskiForm (z : Fin (n + 1) → ℝ) z = -1 := (mem_upperSheet z).1
  have hyx := minkowskiForm_comm (y : Fin (n + 1) → ℝ) x
  have hzx := minkowskiForm_comm (z : Fin (n + 1) → ℝ) x
  have hyz := minkowskiForm_comm (y : Fin (n + 1) → ℝ) z
  obtain ⟨p, hp⟩ : ∃ p, minkowskiForm (x : Fin (n + 1) → ℝ) z = -p := ⟨_, (neg_neg _).symm⟩
  obtain ⟨q, hq⟩ : ∃ q, minkowskiForm (z : Fin (n + 1) → ℝ) y = -q := ⟨_, (neg_neg _).symm⟩
  obtain ⟨r, hr⟩ : ∃ r, minkowskiForm (x : Fin (n + 1) → ℝ) y = -r := ⟨_, (neg_neg _).symm⟩
  have hp1 : 1 ≤ p := by linarith [minkowskiForm_le_neg_one (mem_upperSheet x) (mem_upperSheet z)]
  have hq1 : 1 ≤ q := by linarith [minkowskiForm_le_neg_one (mem_upperSheet z) (mem_upperSheet y)]
  have hr1 : 1 ≤ r := by linarith [minkowskiForm_le_neg_one (mem_upperSheet x) (mem_upperSheet y)]
  rw [Hyperboloid.hyperbolicDist, Hyperboloid.hyperbolicDist, Hyperboloid.hyperbolicDist, hp, hq, hr,
    neg_neg, neg_neg, neg_neg, ← Real.cosh_injOn.eq_iff
      (add_nonneg (Real.arcosh_nonneg hp1) (Real.arcosh_nonneg hq1)) (Real.arcosh_nonneg hr1),
    Real.cosh_add, Real.cosh_arcosh hp1, Real.cosh_arcosh hq1, Real.cosh_arcosh hr1,
    Real.sinh_arcosh hp1, Real.sinh_arcosh hq1]
  have hs := Real.sq_sqrt (by nlinarith : 0 ≤ p ^ 2 - 1)
  have hu := Real.sq_sqrt (by nlinarith : 0 ≤ q ^ 2 - 1)
  have hs0 := Real.sqrt_nonneg (p ^ 2 - 1)
  have hu0 := Real.sqrt_nonneg (q ^ 2 - 1)
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨c, hc, h⟩ := exists_smul_straightSimplex_pair x y t
    have h1 := congrArg (minkowskiForm (x : Fin (n + 1) → ℝ)) h
    have h2 := congrArg (minkowskiForm (y : Fin (n + 1) → ℝ)) h
    simp only [minkowskiForm_add_right, minkowskiForm_smul_right, hxx, hyy, hyx, hyz, hp, hq, hr]
      at h1 h2
    replace h1 : c * p = t 0 + t 1 * r := by linarith
    replace h2 : c * q = t 0 * r + t 1 := by linarith
    have ht0 := stdSimplex.zero_le t 0
    have ht1 := stdSimplex.zero_le t 1
    have h3 : c ^ 2 = t 0 ^ 2 + 2 * t 0 * t 1 * r + t 1 ^ 2 := by
      have := congrArg (fun v => minkowskiForm v v) h
      simp only [minkowskiForm_add_right, minkowskiForm_smul_right, minkowskiForm_add_left,
        minkowskiForm_smul_left, hxx, hyy, hzz, hyx, hr] at this
      linear_combination this
    have hr0 : 0 ≤ r ^ 2 - 1 := by nlinarith
    have h4 : √(p ^ 2 - 1) = t 1 / c * √(r ^ 2 - 1) := by
      rw [← Real.sqrt_sq (div_nonneg ht1 hc.le), ← Real.sqrt_mul (sq_nonneg _)]
      congr 1
      field_simp
      linear_combination (c * p + t 0 + t 1 * r) * h1 - h3
    have h5 : √(q ^ 2 - 1) = t 0 / c * √(r ^ 2 - 1) := by
      rw [← Real.sqrt_sq (div_nonneg ht0 hc.le), ← Real.sqrt_mul (sq_nonneg _)]
      congr 1
      field_simp
      linear_combination (c * q + t 0 * r + t 1) * h2 - h3
    rw [h4, h5]
    have h6 := Real.mul_self_sqrt hr0
    generalize √(r ^ 2 - 1) = w at *
    field_simp
    linear_combination c * q * h1 + (t 0 + t 1 * r) * h2 + t 0 * t 1 * h6 - r * h3
  · intro h
    generalize √(p ^ 2 - 1) = s at *
    generalize √(q ^ 2 - 1) = u at *
    have hW : u • (x : Fin (n + 1) → ℝ) + s • (y : Fin (n + 1) → ℝ) +
        (-(s * q + u * p)) • (z : Fin (n + 1) → ℝ) = 0 := by
      by_contra hne
      refine (minkowskiForm_pos_of_orthogonal (mem_upperSheet z) ?_ hne).ne' ?_
      · simp only [minkowskiForm_add_right, minkowskiForm_smul_right, hzx, hzz, hp, hq]
        ring
      · simp only [minkowskiForm_add_right, minkowskiForm_smul_right, minkowskiForm_add_left,
          minkowskiForm_smul_left, hxx, hyy, hzz, hyx, hzx, hyz, hp, hq, hr]
        rw [← h]
        linear_combination -(u ^ 2) * hs - s ^ 2 * hu
    have hz : (s * q + u * p) • (z : Fin (n + 1) → ℝ) =
        u • (x : Fin (n + 1) → ℝ) + s • (y : Fin (n + 1) → ℝ) := by
      rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero] at hW
      exact hW.symm
    rcases (add_nonneg (mul_nonneg hs0 (by linarith)) (mul_nonneg hu0 (by linarith)) :
      0 ≤ s * q + u * p).eq_or_lt with h0 | h0
    · have hs1 : s = 0 := by nlinarith
      have hp2 : p = 1 := by nlinarith
      rw [hp2, minkowskiForm_eq_neg_one_iff (mem_upperSheet x) (mem_upperSheet z)] at hp
      exact mem_range_straightSimplex_of_smul zero_le_one le_rfl (by simp [hp])
    · refine mem_range_straightSimplex_of_smul (div_nonneg hu0 h0.le) (div_nonneg hs0 h0.le) ?_
      rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, ← hz, smul_smul,
        inv_mul_cancel₀ h0.ne', one_smul]

/-- The image of a straight simplex is the hyperbolic convex hull of its vertices: the points of the
hyperboloid that are combinations of them with nonnegative coefficients. -/
theorem mem_range_straightSimplex (v : Fin (k + 1) → sheet n) (x : sheet n) :
    x ∈ Set.range (straightSimplex v) ↔ ∃ c : Fin (k + 1) → ℝ, (∀ i, 0 ≤ c i) ∧
      (x : Fin (n + 1) → ℝ) = ∑ i, c i • (v i : Fin (n + 1) → ℝ) :=
  mem_range_straightSimplex_iff v x

/-- In hyperbolic 3-space the image of a straight simplex is the set `StraightSimplex.simplex` of
its vertices. -/
theorem mem_simplex_iff (v : Fin (k + 1) → sheet 3) (p : _root_.Hyperbolic.UpperHalfSpace) :
    p ∈ Published2.StraightSimplex.simplex (fun i => (v i : Fin 4 → ℝ)) ↔
      ∃ t, (straightSimplex v t : Fin 4 → ℝ) = Published2.LorentzModel.hyperboloidPoint p := by
  have hp : Published2.LorentzModel.hyperboloidPoint p ∈ sheet 3 := by
    have ht := p.t_pos
    have hz := Complex.normSq_nonneg p.z
    rw [← upperSheet_eq_sheet]
    constructor
    · simp [minkowskiForm, Published2.LorentzModel.hyperboloidPoint, Fin.sum_univ_three,
        Complex.normSq_apply]
      field_simp
      ring
    · simp [Published2.LorentzModel.hyperboloidPoint]
      positivity
  exact (mem_range_straightSimplex v ⟨_, hp⟩).symm.trans (exists_congr fun t => Subtype.ext_iff)

open Published2 in
/-- The iterated geodesic cones of `GeodesicCone.straightSimplex` have the same images as the
straight simplices. Here `γ` is a choice of paths along the straight segments from every point to
all points. -/
theorem range_geodesicCone (γ : ∀ p : sheet n, (ContinuousMap.const _ p).Homotopy (.id _))
    (hγ : ∀ p q, Set.range (fun s => γ p (s, q)) = Set.range (straightSimplex ![p, q]))
    (v : Fin (k + 1) → sheet n) :
    Set.range (GeodesicCone.straightSimplex γ v) = Set.range (straightSimplex v) := by
  have edge : ∀ p q x : sheet n, x ∈ Set.range (fun s => γ p (s, q)) ↔
      ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ x.1 = a • p.1 + b • q.1 := fun p q x => by
    rw [hγ, mem_range_straightSimplex]
    constructor
    · rintro ⟨c, hc, e⟩
      exact ⟨c 0, c 1, hc 0, hc 1, e.trans (Fin.sum_univ_two _)⟩
    · rintro ⟨a, b, ha, hb, e⟩
      exact ⟨![a, b], Fin.forall_fin_two.2 ⟨ha, hb⟩, by rw [Fin.sum_univ_two]; exact e⟩
  induction k with
  | zero =>
    have h : ∀ t, GeodesicCone.straightSimplex γ v t = straightSimplex v t := fun t => by
      rw [(inferInstance : Subsingleton (stdSimplex ℝ (Fin 1))).elim t (stdSimplex.vertex 0),
        straightSimplex_vertex]
      exact GeodesicCone.straightSimplex_vertex γ v 0
    exact congrArg Set.range (funext h)
  | succ k ih =>
    have hx : ∀ x, x ∈ Set.range (GeodesicCone.straightSimplex γ v) ↔
        ∃ y ∈ Set.range (straightSimplex (Fin.tail v)),
          ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ x.1 = a • (v 0).1 + b • y.1 := fun x => by
      constructor
      · rintro ⟨t, rfl⟩
        obtain ⟨⟨s, z⟩, rfl⟩ := GeodesicCone.isQuotientMap_join.surjective t
        rw [GeodesicCone.straightSimplex_join]
        exact ⟨_, ih (Fin.tail v) ▸ ⟨z, rfl⟩, (edge _ _ _).1 ⟨s, rfl⟩⟩
      · rintro ⟨y, hy, h⟩
        rw [← ih] at hy
        obtain ⟨z, rfl⟩ := hy
        obtain ⟨s, rfl⟩ := (edge _ _ _).2 h
        exact ⟨GeodesicCone.join (s, z), GeodesicCone.straightSimplex_join γ v s z⟩
    ext x
    rw [hx, mem_range_straightSimplex]
    constructor
    · rintro ⟨y, hy, a, b, ha, hb, e⟩
      obtain ⟨d, hd, e'⟩ := (mem_range_straightSimplex _ _).1 hy
      refine ⟨Fin.cons a (b • d), Fin.cases ha fun i => mul_nonneg hb (hd i), ?_⟩
      rw [e, e', Finset.smul_sum, Fin.sum_univ_succ fun i =>
        (Fin.cons a (b • d) : Fin (k + 2) → ℝ) i • (v i).1]
      simp only [smul_smul]
      rfl
    · rintro ⟨c, hc, e⟩
      rw [Fin.sum_univ_succ] at e
      rcases (Finset.sum_nonneg fun i _ => hc (Fin.succ i)).eq_or_lt with h | h
      · have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hc (Fin.succ i)).1 h.symm
        refine ⟨_, ⟨stdSimplex.vertex 0, rfl⟩, c 0, 0, hc 0, le_rfl, ?_⟩
        rw [e, Finset.sum_eq_zero fun i hi => by rw [h0 i hi, zero_smul], zero_smul]
      · obtain ⟨t, b, hb, e'⟩ := Hyperboloid.exists_sum_eq_smul (Fin.tail v) (fun i => hc i.succ) h
        exact ⟨_, ⟨t, rfl⟩, c 0, b, hc 0, hb.le, e.trans (congrArg (c 0 • (v 0).1 + ·) e')⟩

/-! ### The straightening -/

/-- A simplex and its straightening have the same vertices. -/
theorem straighten_vertex (σ : C(stdSimplex ℝ (Fin (k + 1)), sheet n)) (i : Fin (k + 1)) :
    straighten σ (stdSimplex.vertex i) = σ (stdSimplex.vertex i) :=
  straightSimplex_vertex _ i

/-- Straight simplices are their own straightenings. -/
theorem straighten_straightSimplex (v : Fin (k + 1) → sheet n) :
    straighten (straightSimplex v) = straightSimplex v := by
  rw [straighten]
  congr 1
  exact funext fun i => straightSimplex_vertex v i

/-- The straightening commutes with the maps of the standard simplices: in particular with taking
faces, so that it gives a chain map. -/
theorem straighten_comp_map {m : ℕ} (f : Fin (m + 1) → Fin (k + 1))
    (σ : C(stdSimplex ℝ (Fin (k + 1)), sheet n)) :
    (straighten σ).comp ⟨stdSimplex.map f, stdSimplex.continuous_map f⟩ =
      straighten (σ.comp ⟨stdSimplex.map f, stdSimplex.continuous_map f⟩) := by
  ext1 t
  refine (straightSimplex_map f _ t).trans ?_
  rw [straighten]
  congr 2
  exact funext fun i => congrArg σ (stdSimplex.map_vertex f i).symm

/-- The straightening of a loop is constant, and on the hyperbolic line there is a loop that is not
constant: the path with the value `(cosh (s t), sinh (s t))` at the point with the barycentric
coordinates `s` and `t = 1 - s`. -/
theorem straighten_loop : (∀ σ : C(stdSimplex ℝ (Fin 2), sheet n),
    σ (stdSimplex.vertex 0) = σ (stdSimplex.vertex 1) →
      ∀ t, straighten σ t = σ (stdSimplex.vertex 0)) ∧
    ∃ σ : C(stdSimplex ℝ (Fin 2), sheet 1), σ (stdSimplex.vertex 0) = σ (stdSimplex.vertex 1) ∧
      σ stdSimplex.barycenter ≠ σ (stdSimplex.vertex 0) := by
  refine ⟨fun σ hσ t => straightSimplex_eq one_pos ?_, ⟨fun t =>
    ⟨![Real.cosh (t 0 * t 1), Real.sinh (t 0 * t 1)], by rw [lorentzForm_eq]; simp [Real.cosh_sq],
      Real.cosh_pos _⟩, ?_⟩, ?_, fun h => ?_⟩
  · have h0 : ∀ i, σ (stdSimplex.vertex i) = σ (stdSimplex.vertex 0) := fun i => by
      fin_cases i
      · rfl
      · exact hσ.symm
    simp only [h0]
    rw [← Finset.sum_smul, stdSimplex.sum_eq_one]
  · have h : ∀ i, Continuous fun t : stdSimplex ℝ (Fin 2) => t i := fun i =>
      (continuous_apply i).comp continuous_subtype_val
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · exact Real.continuous_cosh.comp ((h 0).mul (h 1))
    · exact Real.continuous_sinh.comp ((h 0).mul (h 1))
  · exact Subtype.ext (by simp)
  · have h1 : Real.sinh _ = Real.sinh _ := congrArg (fun x : sheet 1 => (x : Fin 2 → ℝ) 1) h
    have h2 : ∀ i, (stdSimplex.barycenter : stdSimplex ℝ (Fin 2)) i ≠ 0 := fun i h =>
      absurd ((stdSimplex.barycenter_apply i).symm.trans h) (by simp)
    rw [Real.sinh_inj] at h1
    simp [h2] at h1

/-! ### The geodesic cone -/

/-- The value of the geodesic cone is on the ray of the value of the affine cone. -/
theorem exists_smul_geodesicCone (b : sheet n) (σ : C(stdSimplex ℝ (Fin (k + 1)), sheet n))
    (t : stdSimplex ℝ (Fin (k + 2))) : ∃ c : ℝ, 0 < c ∧
      t 0 • (b : Fin (n + 1) → ℝ) + (1 - t 0) • (σ (opposite t) : Fin (n + 1) → ℝ) =
        c • (geodesicCone b σ t : Fin (n + 1) → ℝ) :=
  exists_eq_smul_centralProjection
    ⟨coneMap (b : Fin (n + 1) → ℝ) (ContinuousMap.comp ⟨(↑), continuous_subtype_val⟩ σ) t,
      coneMap_mem convex_futureCone (sheet_subset_futureCone b.2)
        (fun s => sheet_subset_futureCone (σ s).2) t⟩

/-- A point of hyperbolic space on the ray of the value of the affine cone is the value of the
geodesic cone. -/
theorem geodesicCone_eq {b : sheet n} {σ : C(stdSimplex ℝ (Fin (k + 1)), sheet n)}
    {t : stdSimplex ℝ (Fin (k + 2))} {x : sheet n} {c : ℝ} (hc : 0 < c)
    (h : t 0 • (b : Fin (n + 1) → ℝ) + (1 - t 0) • (σ (opposite t) : Fin (n + 1) → ℝ) =
      c • (x : Fin (n + 1) → ℝ)) : geodesicCone b σ t = x :=
  centralProjection_eq_of_eq_smul hc h

/-- The vertex of the geodesic cone. -/
theorem geodesicCone_vertex (b : sheet n) (σ : C(stdSimplex ℝ (Fin (k + 1)), sheet n)) :
    geodesicCone b σ (stdSimplex.vertex 0) = b :=
  geodesicCone_eq one_pos (by simp)

/-- The face of the geodesic cone opposite to its vertex is the given simplex. -/
theorem geodesicCone_map_succ (b : sheet n) (σ : C(stdSimplex ℝ (Fin (k + 1)), sheet n))
    (t : stdSimplex ℝ (Fin (k + 1))) : geodesicCone b σ (stdSimplex.map Fin.succ t) = σ t := by
  refine geodesicCone_eq one_pos (Eq.trans ?_ (one_smul _ _).symm)
  have h := coneMap_map_succAbove_zero (b : Fin (n + 1) → ℝ)
    (ContinuousMap.comp ⟨(↑), continuous_subtype_val⟩ σ) t
  rwa [Fin.succAbove_zero] at h

/-- The other faces of a geodesic cone are the geodesic cones on the faces of the simplex. -/
theorem geodesicCone_map_succAbove (b : sheet n) (σ : C(stdSimplex ℝ (Fin (k + 2)), sheet n))
    (j : Fin (k + 2)) (t : stdSimplex ℝ (Fin (k + 2))) :
    geodesicCone b σ (stdSimplex.map j.succ.succAbove t) =
      geodesicCone b (σ.comp ⟨stdSimplex.map j.succAbove, stdSimplex.continuous_map _⟩) t := by
  refine congrArg centralProjection (Subtype.ext ?_)
  exact coneMap_map_succAbove_succ (b : Fin (n + 1) → ℝ)
    (ContinuousMap.comp ⟨(↑), continuous_subtype_val⟩ σ) j t

/-- The geodesic cone carries the segment from the vertex to a point of the opposite face to the
geodesic segment from `b` to the value of the simplex: its value at `t` is the value, at the point
with the barycentric coordinates `t₀` and `1 - t₀`, of the straight segment from `b` to the value of
`σ` at the projection of `t` to the face. -/
theorem geodesicCone_eq_straightSimplex (b : sheet n) (σ : C(stdSimplex ℝ (Fin (k + 1)), sheet n))
    (t : stdSimplex ℝ (Fin (k + 2))) (s : stdSimplex ℝ (Fin 2)) (hs : s 0 = t 0) :
    geodesicCone b σ t = straightSimplex ![b, σ (opposite t)] s := by
  obtain ⟨c, hc, h⟩ := exists_smul_geodesicCone b σ t
  refine (straightSimplex_eq hc (Eq.trans ?_ h)).symm
  rw [Fin.sum_univ_two, hs, ← hs, eq_sub_of_add_eq' (stdSimplex.add_eq_one s)]
  rfl

/-! ### Convex sets -/

/-- A subset is convex if and only if it contains the points at which the triangle inequality for
two of its points is an equality. -/
theorem isConvex_iff_hyperbolicDist (C : Set (sheet n)) : IsConvex C ↔
    ∀ x ∈ C, ∀ y ∈ C, ∀ z : sheet n, Hyperboloid.hyperbolicDist (x : Fin (n + 1) → ℝ) z +
      Hyperboloid.hyperbolicDist (z : Fin (n + 1) → ℝ) y =
        Hyperboloid.hyperbolicDist (x : Fin (n + 1) → ℝ) y → z ∈ C := by
  simp only [← mem_range_straightSimplex_pair]
  rfl

/-- A subset of hyperbolic space is convex if and only if the cone on it in `ℝⁿ⁺¹` is convex. -/
theorem isConvex_iff_convex (C : Set (sheet n)) :
    IsConvex C ↔ Convex ℝ {X | ∃ h : X ∈ futureCone n, centralProjection ⟨X, h⟩ ∈ C} := by
  constructor
  · rintro hC X ⟨hX, hXC⟩ Y ⟨hY, hYC⟩ a b ha hb hab
    obtain ⟨c, hc, hcX⟩ := exists_eq_smul_centralProjection ⟨X, hX⟩
    obtain ⟨d, hd, hdY⟩ := exists_eq_smul_centralProjection ⟨Y, hY⟩
    obtain ⟨e, he, heZ⟩ := exists_centralProjection_eq_smul
      ⟨a • X + b • Y, convex_futureCone hX hY ha hb hab⟩
    refine ⟨convex_futureCone hX hY ha hb hab, hC _ hXC _ hYC
      (mem_range_straightSimplex_of_smul (a := e * (a * c)) (b := e * (b * d)) (by positivity)
        (by positivity) (heZ.trans ?_))⟩
    rw [mul_smul, mul_smul, mul_smul, mul_smul, ← hcX, ← hdY, ← smul_add]
  · rintro hC x hx y hy _ ⟨t, rfl⟩
    obtain ⟨h, h'⟩ := hC ⟨sheet_subset_futureCone x.2, (centralProjection_coe x).symm ▸ hx⟩
      ⟨sheet_subset_futureCone y.2, (centralProjection_coe y).symm ▸ hy⟩ (stdSimplex.zero_le t 0)
      (stdSimplex.zero_le t 1) (stdSimplex.add_eq_one t)
    obtain ⟨c, hc, hX⟩ := exists_eq_smul_centralProjection ⟨_, h⟩
    rwa [straightSimplex_eq hc ((Fin.sum_univ_two _).trans hX)]

/-- A convex set contains every straight simplex with its vertices in the set. -/
theorem IsConvex.range_straightSimplex_subset {C : Set (sheet n)} (hC : IsConvex C)
    {v : Fin (k + 1) → sheet n} (hv : ∀ i, v i ∈ C) : Set.range (straightSimplex v) ⊆ C := by
  rintro _ ⟨t, rfl⟩
  obtain ⟨h, h'⟩ := ((isConvex_iff_convex C).1 hC).sum_mem (fun i _ => stdSimplex.zero_le t i)
    (stdSimplex.sum_eq_one t) fun i _ =>
      ⟨sheet_subset_futureCone (v i).2, (centralProjection_coe (v i)).symm ▸ hv i⟩
  exact h'

/-- A half-space of hyperbolic space, bounded by the hyperplane orthogonal to a vector, is convex.
-/
theorem isConvex_halfSpace (Y : Fin (n + 1) → ℝ) :
    IsConvex {x : sheet n | 0 ≤ minkowskiForm Y x} := by
  rintro x hx y hy _ ⟨t, rfl⟩
  obtain ⟨c, hc, h⟩ := exists_smul_straightSimplex_pair x y t
  have h1 := congrArg (minkowskiForm Y) h
  rw [minkowskiForm_add_right, minkowskiForm_smul_right, minkowskiForm_smul_right,
    minkowskiForm_smul_right] at h1
  exact nonneg_of_mul_nonneg_right (h1 ▸ add_nonneg (mul_nonneg (stdSimplex.zero_le t 0) hx)
    (mul_nonneg (stdSimplex.zero_le t 1) hy)) hc

/-- Two different points do not form a convex set. -/
theorem not_isConvex_pair {x y : sheet n} (hxy : x ≠ y) : ¬IsConvex {x, y} := by
  intro hC
  have hz := hC x (by simp) y (by simp) ⟨stdSimplex.barycenter, rfl⟩
  obtain ⟨c, hc, h⟩ := exists_smul_straightSimplex_pair x y stdSimplex.barycenter
  have hb : ∀ i, (stdSimplex.barycenter : stdSimplex ℝ (Fin 2)) i = 1 / 2 := fun i =>
    (stdSimplex.barycenter_apply i).trans (by simp)
  rw [hb, hb] at h
  generalize straightSimplex ![x, y] stdSimplex.barycenter = z at hz h
  have hxx : minkowskiForm (x : Fin (n + 1) → ℝ) x = -1 := (mem_upperSheet x).1
  have hyy : minkowskiForm (y : Fin (n + 1) → ℝ) y = -1 := (mem_upperSheet y).1
  have hyx := minkowskiForm_comm (y : Fin (n + 1) → ℝ) x
  have h1 := congrArg (minkowskiForm (x : Fin (n + 1) → ℝ)) h
  have h2 := congrArg (minkowskiForm (y : Fin (n + 1) → ℝ)) h
  simp only [minkowskiForm_add_right, minkowskiForm_smul_right, hxx, hyy, hyx] at h1 h2
  have h3 : minkowskiForm (x : Fin (n + 1) → ℝ) y ≠ -1 := fun h3 =>
    hxy (Subtype.ext ((minkowskiForm_eq_neg_one_iff (mem_upperSheet x) (mem_upperSheet y)).1 h3))
  have h4 := congrArg (fun v => minkowskiForm v v) h
  simp only [minkowskiForm_add_right, minkowskiForm_smul_right, minkowskiForm_add_left,
    minkowskiForm_smul_left, hxx, hyy, hyx, (mem_upperSheet z).1] at h4
  have h5 : c = 1 := by
    refine mul_left_cancel₀ hc.ne' ?_
    rcases hz with rfl | rfl
    · rw [hxx] at h1
      linarith
    · rw [hyy] at h2
      linarith
  rw [h5] at h4
  exact h3 (by linarith)

end Published3.Hyperbolic

end
