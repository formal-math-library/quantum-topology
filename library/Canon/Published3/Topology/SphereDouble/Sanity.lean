/-
Tests for doubles in the sphere.
-/
import Canon.Published3.Topology.SphereDouble

/-!
# Tests for `Published3.sphereDouble` and `Published3.sphereDoubleMap`

* The double of `D` is two copies of `D` glued along the part of `D` in the boundary sphere.
* Examples: the double of a diameter of the disc is a great circle, that of the centre is the pair
  of poles, and that of the boundary sphere is the equator.
* The double of a map is the only map that is over it and preserves both closed hemispheres.  It is
  continuous with the map, respects identities and composites, and its range is the double of the
  range.
* Example: the double of the antipodal map of the interval is the reflection of the circle in an
  axis.
-/

namespace Published3
namespace SphereDoubleSanity

open Metric Topology

variable {l m n : ℕ}

theorem continuous_sphereFold :
    Continuous (sphereFold : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → _) := by
  unfold sphereFold
  fun_prop

/-- A point of the sphere is determined by the point of the ball below it and its last
coordinate. -/
theorem ext_fold {x y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (h : sphereFold x = sphereFold y) (h' : x.1 (Fin.last n) = y.1 (Fin.last n)) : x = y := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  induction i using Fin.lastCases with
  | last => exact h'
  | cast i => exact congr($(h).1 i)

/-- The point of the upper (`true`) or lower (`false`) closed hemisphere over a point of the
ball. -/
noncomputable def lift (p : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 × Bool) :
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  ⟨WithLp.toLp 2 <| Fin.snoc (α := fun _ => ℝ) p.1.1
      ((if p.2 then 1 else -1) * √(1 - ‖p.1.1‖ ^ 2)), by
    have hy := mem_closedBall_zero_iff.1 p.1.2
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Real.norm_eq_abs, sq_abs, mul_pow, one_pow]
    rw [Real.sq_sqrt (by nlinarith [norm_nonneg p.1.1]), EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    split_ifs <;> ring⟩

theorem lift_last (p : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 × Bool) :
    (lift p).1 (Fin.last n) = (if p.2 then 1 else -1) * √(1 - ‖p.1.1‖ ^ 2) := by
  simp [lift]

theorem sphereFold_lift (p : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 × Bool) :
    sphereFold (lift p) = p.1 :=
  Subtype.ext (PiLp.ext fun i => by simp [sphereFold, lift])

theorem lift_fold (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (b : Bool)
    (h : 0 ≤ (if b then 1 else -1) * x.1 (Fin.last n)) : lift (sphereFold x, b) = x := by
  refine ext_fold (sphereFold_lift _) ?_
  rw [lift_last, show 1 - ‖(sphereFold x).1‖ ^ 2 = x.1 (Fin.last n) ^ 2 by
    linarith [norm_sphereFold_sq x], Real.sqrt_sq_eq_abs]
  cases b <;> simp_all [abs_of_nonneg, abs_of_nonpos]

theorem continuous_lift : Continuous (lift (n := n)) := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (Continuous.finSnoc ?_ ?_)) _
  · exact (PiLp.continuous_ofLp 2 _).comp (continuous_subtype_val.comp continuous_fst)
  · have : Continuous fun b : Bool => if b then (1 : ℝ) else -1 := continuous_of_discreteTopology
    exact (this.comp continuous_snd).mul (by fun_prop)

theorem lift_eq_lift_iff (p p' : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 × Bool) :
    lift p = lift p' ↔ p = p' ∨ p.1 = p'.1 ∧ ‖p.1.1‖ = 1 := by
  constructor
  · intro h
    have h1 : p.1 = p'.1 := by rw [← sphereFold_lift p, h, sphereFold_lift]
    by_cases h2 : p.2 = p'.2
    · exact .inl (Prod.ext h1 h2)
    refine .inr ⟨h1, ?_⟩
    have h3 := congr($(h).1 (Fin.last n))
    have h4 := mem_closedBall_zero_iff.1 p.1.2
    rw [lift_last, lift_last, ← h1] at h3
    have h5 : √(1 - ‖p.1.1‖ ^ 2) = 0 := by
      generalize √(1 - ‖p.1.1‖ ^ 2) = r at h3
      cases hb : p.2 <;> cases hb' : p'.2 <;> simp [hb, hb'] at h2 h3 <;> linarith
    rw [Real.sqrt_eq_zero (by nlinarith [norm_nonneg p.1.1])] at h5
    nlinarith [norm_nonneg p.1.1]
  · rintro (rfl | ⟨h1, h2⟩)
    · rfl
    · refine ext_fold (by rw [sphereFold_lift, sphereFold_lift, h1]) ?_
      rw [lift_last, lift_last, ← h1, h2]
      simp

/-- Property: the double of `D` is made of two copies of `D`, glued along the part of `D` in the
boundary of the ball. -/
theorem exists_isQuotientMap (D : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) :
    ∃ q : D × Bool → sphereDouble D, IsQuotientMap q ∧
      (∀ p (i : Fin n), (q p).1.1 i.castSucc = p.1.1.1 i) ∧
      ∀ p p', q p = q p' ↔ p = p' ∨ p.1 = p'.1 ∧ ‖p.1.1.1‖ = 1 := by
  let q : D × Bool → sphereDouble D := fun p =>
    ⟨lift (p.1.1, p.2), by
      change sphereFold (lift (p.1.1, p.2)) ∈ D
      rw [sphereFold_lift]
      exact p.1.2⟩
  have hq : Continuous q := by
    refine Continuous.subtype_mk (continuous_lift.comp ?_) _
    fun_prop
  refine ⟨q, isQuotientMap_iff_isClosed.2 ⟨?_, fun s => ⟨fun hs => hs.preimage hq, fun hs => ?_⟩⟩,
    fun p i => congr($(sphereFold_lift (p.1.1, p.2)).1 i), fun p p' => ?_⟩
  · rintro ⟨x, hx⟩
    rcases le_total 0 (x.1 (Fin.last n)) with h | h
    · exact ⟨(⟨_, hx⟩, true), Subtype.ext (lift_fold x true (by simpa using h))⟩
    · exact ⟨(⟨_, hx⟩, false), Subtype.ext (lift_fold x false (by simpa using h))⟩
  · have hA (b : Bool) : IsClosed {x : sphereDouble D |
        0 ≤ (if b then 1 else -1) * x.1.1 (Fin.last n)} :=
      isClosed_le continuous_const (by fun_prop)
    have hs' (b : Bool) : IsClosed (s ∩ {x : sphereDouble D |
        0 ≤ (if b then 1 else -1) * x.1.1 (Fin.last n)}) := by
      have : s ∩ {x : sphereDouble D | 0 ≤ (if b then 1 else -1) * x.1.1 (Fin.last n)} =
          (fun x : sphereDouble D => ((⟨sphereFold x.1, x.2⟩ : D), b)) ⁻¹' (q ⁻¹' s) ∩
            {x : sphereDouble D | 0 ≤ (if b then 1 else -1) * x.1.1 (Fin.last n)} := by
        ext x
        refine and_congr_left fun hx => ?_
        rw [Set.mem_preimage, Set.mem_preimage,
          show q (⟨sphereFold x.1, x.2⟩, b) = x from Subtype.ext (lift_fold x.1 b hx)]
      rw [this]
      refine (hs.preimage ?_).inter (hA b)
      exact ((continuous_sphereFold.comp continuous_subtype_val).subtype_mk _).prodMk
        continuous_const
    convert (hs' true).union (hs' false) using 1
    ext x
    have := le_total 0 (x.1.1 (Fin.last n))
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, if_true, one_mul,
      Bool.false_eq_true, if_false, neg_mul, Left.nonneg_neg_iff]
    tauto
  · rw [Subtype.ext_iff]
    refine (lift_eq_lift_iff _ _).trans (or_congr ?_ (and_congr_left' Subtype.ext_iff.symm))
    rw [Prod.ext_iff, Prod.ext_iff]
    exact and_congr_left' Subtype.ext_iff.symm

/-- Example: the double of a diameter of the disc is a great circle. -/
theorem sphereDouble_diameter :
    sphereDouble {y : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 | y.1 1 = 0} =
      {x | x.1 1 = 0} := rfl

/-- Example: the double of the boundary sphere is the equator. -/
theorem sphereDouble_boundary :
    sphereDouble {y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 | ‖y.1‖ = 1} =
      {x | x.1 (Fin.last n) = 0} := by
  ext x
  change ‖(sphereFold x).1‖ = 1 ↔ x.1 (Fin.last n) = 0
  have h := norm_sphereFold_sq x
  constructor <;> intro h'
  · rw [h'] at h
    nlinarith
  · rw [h'] at h
    nlinarith [norm_nonneg (sphereFold x).1]

/-- Example: the double of the centre of the ball consists of the two poles. -/
theorem sphereDouble_centre (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    x ∈ sphereDouble {y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 | y.1 = 0} ↔
      x.1 = EuclideanSpace.single (Fin.last n) 1 ∨
        x.1 = EuclideanSpace.single (Fin.last n) (-1) := by
  change (sphereFold x).1 = 0 ↔ _
  constructor
  · intro h'
    have h := norm_sphereFold_sq x
    have h0 (i : Fin n) : x.1 i.castSucc = 0 := congr($h' i)
    rw [h', norm_zero] at h
    refine (eq_or_eq_neg_of_sq_eq_sq (x.1 (Fin.last n)) 1 (by linarith)).imp ?_ ?_ <;>
    · intro h1
      ext i
      induction i using Fin.lastCases <;> simp [h0, h1]
  · rintro (h | h) <;>
    · ext i
      change x.1 i.castSucc = 0
      simp [h]

/-! ### The double of a map -/

variable {f : closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 → closedBall (0 : EuclideanSpace ℝ (Fin n)) 1}
  {hf : ∀ y, ‖y.1‖ = 1 → ‖(f y).1‖ = 1}

/-- Property: the double of a map lies over the map. -/
theorem sphereFold_sphereDoubleMap (x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    sphereFold (sphereDoubleMap f hf x) = f (sphereFold x) :=
  Subtype.ext (PiLp.ext fun i => by simp [sphereFold, sphereDoubleMap])

theorem sphereDoubleMap_last (x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    (sphereDoubleMap f hf x).1 (Fin.last n) =
      Real.sign (x.1 (Fin.last m)) * √(1 - ‖(f (sphereFold x)).1‖ ^ 2) := by
  simp [sphereDoubleMap]

/-- Property: the double of a map sends each closed hemisphere to the closed hemisphere on the same
side, and it is the only map over `f` with this property. -/
theorem eq_sphereDoubleMap_iff
    (F : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    F = sphereDoubleMap f hf ↔ (∀ x, sphereFold (F x) = f (sphereFold x)) ∧
      (∀ x, 0 ≤ x.1 (Fin.last m) → 0 ≤ (F x).1 (Fin.last n)) ∧
      ∀ x, x.1 (Fin.last m) ≤ 0 → (F x).1 (Fin.last n) ≤ 0 := by
  constructor
  · rintro rfl
    refine ⟨sphereFold_sphereDoubleMap, fun x hx => ?_, fun x hx => ?_⟩ <;> rw [sphereDoubleMap_last]
    · refine mul_nonneg ?_ (Real.sqrt_nonneg _)
      rcases hx.lt_or_eq with h | h
      · simp [Real.sign_of_pos h]
      · simp [← h]
    · refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.sqrt_nonneg _)
      rcases hx.lt_or_eq with h | h
      · simp [Real.sign_of_neg h]
      · simp [h]
  · rintro ⟨h, h1, h2⟩
    funext x
    refine ext_fold (by rw [h, sphereFold_sphereDoubleMap]) ?_
    have h3 := norm_sphereFold_sq (F x)
    rw [h] at h3
    rw [sphereDoubleMap_last,
      show 1 - ‖(f (sphereFold x)).1‖ ^ 2 = (F x).1 (Fin.last n) ^ 2 by linarith,
      Real.sqrt_sq_eq_abs]
    rcases lt_trichotomy (x.1 (Fin.last m)) 0 with hx | hx | hx
    · rw [Real.sign_of_neg hx, abs_of_nonpos (h2 x hx.le)]
      ring
    · rw [hx, Real.sign_zero, zero_mul]
      exact le_antisymm (h2 x hx.le) (h1 x hx.ge)
    · rw [Real.sign_of_pos hx, abs_of_nonneg (h1 x hx.le)]
      ring

/-- Property: the double of the identity is the identity. -/
theorem sphereDoubleMap_id :
    sphereDoubleMap (id : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → _) (fun _ h => h) = id :=
  ((eq_sphereDoubleMap_iff _).2 ⟨fun _ => rfl, fun _ h => h, fun _ h => h⟩).symm

/-- Property: the double of a composite is the composite of the doubles. -/
theorem sphereDoubleMap_comp
    {g : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → closedBall (0 : EuclideanSpace ℝ (Fin l)) 1}
    {hg : ∀ y, ‖y.1‖ = 1 → ‖(g y).1‖ = 1} :
    sphereDoubleMap g hg ∘ sphereDoubleMap f hf =
      sphereDoubleMap (g ∘ f) fun y h => hg _ (hf y h) := by
  have h1 := (eq_sphereDoubleMap_iff (f := f) (hf := hf) _).1 rfl
  have h2 := (eq_sphereDoubleMap_iff (f := g) (hf := hg) _).1 rfl
  refine (eq_sphereDoubleMap_iff _).2 ⟨fun x => ?_, fun x hx => h2.2.1 _ (h1.2.1 x hx),
    fun x hx => h2.2.2 _ (h1.2.2 x hx)⟩
  rw [Function.comp_apply, h2.1, h1.1, Function.comp_apply]

/-- Property: the range of the double of `f` is the double of the range of `f`. -/
theorem range_sphereDoubleMap : Set.range (sphereDoubleMap f hf) = sphereDouble (Set.range f) := by
  have h1 := (eq_sphereDoubleMap_iff (f := f) (hf := hf) _).1 rfl
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨sphereFold y, (h1.1 y).symm⟩
  · rintro ⟨y, hy⟩
    rcases le_total 0 (x.1 (Fin.last n)) with hx | hx
    · refine ⟨lift (y, true), ?_⟩
      rw [← lift_fold x true (by simpa using hx), ← hy, ← lift_fold (sphereDoubleMap f hf _) true,
        h1.1, sphereFold_lift]
      simpa using h1.2.1 _ (by rw [lift_last]; simp)
    · refine ⟨lift (y, false), ?_⟩
      rw [← lift_fold x false (by simpa using hx), ← hy, ← lift_fold (sphereDoubleMap f hf _) false,
        h1.1, sphereFold_lift]
      simpa using h1.2.2 _ (by rw [lift_last]; simp)

/-- Property: the double of a continuous map is continuous. -/
theorem continuous_sphereDoubleMap (h : Continuous f) : Continuous (sphereDoubleMap f hf) := by
  have h1 := (eq_sphereDoubleMap_iff (f := f) (hf := hf) _).1 rfl
  have h2 : sphereDoubleMap f hf = fun x => if 0 ≤ x.1 (Fin.last m) then
      lift (f (sphereFold x), true) else lift (f (sphereFold x), false) := by
    funext x
    rw [← h1.1]
    split_ifs with hx
    · exact (lift_fold _ true (by simpa using h1.2.1 x hx)).symm
    · exact (lift_fold _ false (by simpa using h1.2.2 x (not_le.1 hx).le)).symm
  have h3 (b : Bool) : Continuous fun x => lift (f (sphereFold (n := m) x), b) :=
    continuous_lift.comp ((h.comp continuous_sphereFold).prodMk continuous_const)
  rw [h2]
  refine Continuous.if_le (h3 true) (h3 false) continuous_const (by fun_prop) fun x hx => ?_
  refine (lift_eq_lift_iff _ _).2 (.inr ⟨rfl, hf _ ?_⟩)
  have := norm_sphereFold_sq x
  rw [← hx] at this
  nlinarith [norm_nonneg (sphereFold x).1]

/-- Example: the antipodal map of the interval `[-1, 1]` has as its double the reflection of the
circle which preserves the upper half, not the antipodal map of the circle. -/
theorem sphereDoubleMap_neg (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (sphereDoubleMap (m := 1) (n := 1) (fun y => ⟨-y.1, by simp [mem_closedBall_zero_iff.1 y.2]⟩)
      (by simp) x).1 = !₂[-x.1 0, x.1 1] := by
  let F (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨!₂[-x.1 0, x.1 1], by
      have := EuclideanSpace.norm_sq_eq x.1
      rw [norm_eq_of_mem_sphere] at this
      simpa [EuclideanSpace.norm_eq] using this.symm⟩
  rw [← (eq_sphereDoubleMap_iff F).2 ⟨fun x => ?_, fun x h => h, fun x h => h⟩]
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  rfl

end SphereDoubleSanity
end Published3
