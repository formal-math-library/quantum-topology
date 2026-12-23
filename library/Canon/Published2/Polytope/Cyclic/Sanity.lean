import Canon.Published2.Polytope.Cyclic
import Mathlib.Analysis.Convex.Exposed
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Tactic

/-!
# Tests for cyclic polytopes
-/

namespace Published2.Polytope.CyclicSanity

open Set Polynomial

variable {d : ℕ}

/-! ### The moment curve -/

/-- In the plane the moment curve is the standard parabola. -/
theorem momentCurve_two (t : ℝ) : momentCurve 2 t = !₂[t, t ^ 2] := by
  ext i
  fin_cases i <;> simp [momentCurve]

/-- In space it is the twisted cubic. -/
theorem momentCurve_three (t : ℝ) : momentCurve 3 t = !₂[t, t ^ 2, t ^ 3] := by
  ext i
  fin_cases i <;> simp [momentCurve]

/-- Every polynomial of degree at most `d` is an affine function of the point of the moment
curve. -/
theorem exists_forall_eval_eq (p : ℝ[X]) (hp : p.natDegree ≤ d) :
    ∃ l : StrongDual ℝ (EuclideanSpace ℝ (Fin d)),
      ∀ t, p.eval t = p.coeff 0 + l (momentCurve d t) := by
  refine ⟨∑ i : Fin d, p.coeff (i.val + 1) • EuclideanSpace.proj i, fun t => ?_⟩
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.sum_range_succ', add_comm]
  simp [momentCurve, Fin.sum_univ_eq_sum_range (fun i => p.coeff (i + 1) * t ^ (i + 1)) d]

/-- Points of the moment curve are in general position: any `d + 1` of them, with different
parameters, are affinely independent. -/
theorem affineIndependent_momentCurve {t : Fin (d + 1) → ℝ} (ht : t.Injective) :
    AffineIndependent ℝ fun i => momentCurve d (t i) := by
  rw [affineIndependent_iff]
  intro s w h0 h1 i hi
  obtain ⟨l, hl⟩ := exists_forall_eval_eq (d := d) (∏ j ∈ Finset.univ.erase i, (X - C (t j)))
    (by rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _]; simp)
  have h2 : ∑ j ∈ s, w j * (∏ j ∈ Finset.univ.erase i, (X - C (t j))).eval (t j) = 0 := by
    simp only [hl, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h0, zero_mul, zero_add]
    simpa using congrArg l h1
  rw [Finset.sum_eq_single_of_mem i hi fun j _ hj => by
    rw [eval_prod, Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩) (by simp),
      mul_zero]] at h2
  refine (mul_eq_zero.1 h2).resolve_right ?_
  rw [eval_prod]
  refine Finset.prod_ne_zero_iff.2 fun j hj => ?_
  simpa [sub_eq_zero] using ht.ne (Finset.ne_of_mem_erase hj).symm

/-! ### Cyclic polytopes -/

/-- Gale's theorem that cyclic polytopes are neighbourly: if `S` has at most `d / 2` elements, the
vertices with parameters in `S` span a face.  In dimension four and more, any two vertices are thus
joined by an edge. -/
theorem isExposed_cyclicPolytope {S T : Finset ℝ} (hST : S ⊆ T) (hS : 2 * S.card ≤ d) :
    IsExposed ℝ (cyclicPolytope d T) (cyclicPolytope d S) := by
  rintro ⟨y, hy⟩
  obtain ⟨l, hl⟩ := exists_forall_eval_eq (d := d) (∏ s ∈ S, (X - C s) ^ 2)
    (by rw [natDegree_prod_of_monic _ _ fun j _ => (monic_X_sub_C _).pow 2]; simpa [mul_comm] using hS)
  set c := (∏ s ∈ S, (X - C s) ^ 2).coeff 0
  have h0 : ∀ x ∈ cyclicPolytope d S, c + l x = 0 := by
    refine fun x hx => convexHull_min (t := {x | c + l x = 0}) ?_ ?_ hx
    · rintro _ ⟨t, ht, rfl⟩
      rw [mem_ofPred_eq, ← hl, eval_prod, Finset.prod_eq_zero ht (by simp)]
    · intro x hx y hy a b _ _ h
      simp only [mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at *
      linear_combination a * hx + b * hy - c * h
  have h1 : ∀ x ∈ cyclicPolytope d T, 0 < c + l x ∨ x ∈ cyclicPolytope d S := by
    refine fun x hx => convexHull_min (t := {x | 0 < c + l x ∨ x ∈ cyclicPolytope d S}) ?_ ?_ hx
    · rintro _ ⟨t, ht, rfl⟩
      by_cases h : t ∈ S
      · exact Or.inr (subset_convexHull _ _ ⟨t, h, rfl⟩)
      · refine Or.inl ?_
        rw [← hl, eval_prod]
        exact Finset.prod_pos fun s hs => by
          have : t - s ≠ 0 := sub_ne_zero.2 fun h' => h (h' ▸ hs)
          simp only [eval_pow, eval_sub, eval_X, eval_C]
          positivity
    · have h2 : ∀ x, (0 < c + l x ∨ x ∈ cyclicPolytope d S) → 0 ≤ c + l x := fun x hx =>
        hx.elim le_of_lt fun h => (h0 x h).ge
      intro x hx y hy a b ha hb h
      have h3 : c + l (a • x + b • y) = a * (c + l x) + b * (c + l y) := by
        simp only [map_add, map_smul, smul_eq_mul]
        linear_combination - c * h
      rcases ha.eq_or_lt with rfl | ha'
      · rw [zero_add] at h
        simpa [h] using hy
      rcases hb.eq_or_lt with rfl | hb'
      · rw [add_zero] at h
        simpa [h] using hx
      have hx' := h2 x hx
      have hy' := h2 y hy
      rw [mem_ofPred_eq, h3]
      rcases hx with hx | hx
      · exact Or.inl (by positivity)
      rcases hy with hy | hy
      · exact Or.inl (by positivity)
      · exact Or.inr (convex_convexHull ℝ _ hx hy ha hb h)
  have h4 : cyclicPolytope d S ⊆ cyclicPolytope d T :=
    convexHull_mono (image_mono (by exact_mod_cast hST))
  refine ⟨-l, Subset.antisymm (fun x hx => ⟨h4 hx, fun z hz => ?_⟩) fun x hx => ?_⟩
  · have := (h1 z hz).elim le_of_lt fun h => (h0 z h).ge
    have := h0 x hx
    simp only [neg_apply]
    linarith
  · refine (h1 x hx.1).resolve_left fun h => ?_
    have h5 := hx.2 y (h4 hy)
    have := h0 y hy
    simp only [neg_apply] at h5
    linarith

/-- From dimension two on, the vertices of a cyclic polytope are exactly the given points of the
moment curve: these points are in convex position. -/
theorem extremePoints_cyclicPolytope (hd : 2 ≤ d) (T : Finset ℝ) :
    (cyclicPolytope d T).extremePoints ℝ = momentCurve d '' T := by
  refine Subset.antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨t, ht, rfl⟩
  have h := isExposed_cyclicPolytope (Finset.singleton_subset_iff.2 ht) (by simpa using hd)
  rw [cyclicPolytope, cyclicPolytope, Finset.coe_singleton, image_singleton, convexHull_singleton,
    ← mem_exposedPoints_iff_exposed_singleton] at h
  exact exposedPoints_subset_extremePoints h

/-- On the line the moment curve is the whole line and a cyclic polytope is an interval, so that the
middle one of three points is no vertex. -/
theorem cyclicPolytope_one : cyclicPolytope 1 {0, 1, 2} = {x | 0 ≤ x 0 ∧ x 0 ≤ 2} := by
  refine Subset.antisymm (convexHull_min ?_ ?_) fun x hx => ?_
  · rintro _ ⟨t, ht, rfl⟩
    rcases (by simpa using ht : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl <;>
      norm_num [momentCurve]
  · rintro x ⟨h1, h2⟩ y ⟨h3, h4⟩ a b ha hb h
    constructor
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      positivity
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith
  · refine segment_subset_convexHull (mem_image_of_mem _ (x := 0) (by simp))
      (mem_image_of_mem _ (x := 2) (by simp))
      ⟨1 - x 0 / 2, x 0 / 2, by linarith [hx.2], by linarith [hx.1], by ring, ?_⟩
    ext i
    fin_cases i
    simp [momentCurve]

/-- The triangle with the parameters `-1, 0, 1`. -/
theorem cyclicPolytope_triangle :
    cyclicPolytope 2 {-1, 0, 1} = {x | |x 0| ≤ x 1 ∧ x 1 ≤ 1} := by
  refine Subset.antisymm (convexHull_min ?_ ?_) fun x hx => ?_
  · rintro _ ⟨t, ht, rfl⟩
    rcases (by simpa using ht : t = -1 ∨ t = 0 ∨ t = 1) with rfl | rfl | rfl <;>
      simp [momentCurve]
  · rintro x ⟨h1, h2⟩ y ⟨h3, h4⟩ a b ha hb h
    rw [abs_le] at h1 h3
    simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, abs_le]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> nlinarith
  · have h1 := abs_le.1 hx.1
    have h2 := (convex_convexHull ℝ (momentCurve 2 '' ({-1, 0, 1} : Finset ℝ))).sum_mem
      (t := Finset.univ) (w := ![(x 1 - x 0) / 2, 1 - x 1, (x 1 + x 0) / 2])
      (z := ![momentCurve 2 (-1), momentCurve 2 0, momentCurve 2 1])
      (fun j _ => by fin_cases j <;> simp <;> linarith [hx.2])
      (by simp [Fin.sum_univ_three]; ring)
      (fun j _ => subset_convexHull _ _ (by fin_cases j <;> simp))
    rw [cyclicPolytope]
    convert h2 using 1
    ext i
    fin_cases i <;> simp [Fin.sum_univ_three, momentCurve] <;> ring

end Published2.Polytope.CyclicSanity
