import Canon.Published2.GeometricComplex.Barycentric.Sanity
import Canon.Published2.PLLevelSet
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic

/-!
# Tests for level sets of piecewise-linear functions

A regular level set cuts every simplex in the convex hull of the points in which it cuts the edges.
So it cuts a tetrahedron in a triangle or a quadrilateral, or does not meet it.
-/

namespace Published2.PLLevelSetTests

open Geometry PLLevelSet GeometricComplex

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {K : SimplicialComplex ℝ E} {s : Finset E}
  {w : E → ℝ} {c : ℝ}

/-- The extended function at a convex combination of the vertices of a simplex is the combination of
the values at the vertices. -/
theorem combination_mem_levelSet_iff (f : E → ℝ) (hs : s ∈ K.faces) (hw : ∀ v ∈ s, 0 ≤ w v)
    (hw1 : ∑ v ∈ s, w v = 1) :
    ∑ v ∈ s, w v • v ∈ levelSet K (fun v => f v) c ↔ ∑ v ∈ s, w v * f v = c := by
  have h := BarycentricSanity.linearExtension_combination f hs hw hw1
  constructor
  · rintro ⟨x, hx, hxs⟩
    rw [← hx, show x = ⟨_, BarycentricSanity.combination_mem hs hw hw1⟩ from Subtype.ext hxs, h]
    rfl
  · exact fun hc => ⟨⟨_, BarycentricSanity.combination_mem hs hw hw1⟩, h.trans hc, rfl⟩

/-- A vertex lies on the level set exactly when `c` is the value at this vertex. -/
theorem vertex_mem_levelSet_iff (f : K.vertices → ℝ) (v : K.vertices) :
    (v : E) ∈ levelSet K f c ↔ f v = c := by
  have h := BarycentricSanity.linearExtension_vertex f v
  refine ⟨?_, fun hc => ⟨_, h.trans hc, rfl⟩⟩
  rintro ⟨x, hx, hxv⟩
  rw [← h, ← hx]
  exact congrArg _ (Subtype.ext hxv.symm)

/-- A convex combination of points with values on both sides of `c` is one of the pairs. -/
theorem sum_pairs {ι M : Type*} [AddCommGroup M] [Module ℝ M] {s : Finset ι} {w : ι → ℝ} {c : ℝ}
    (f : ι → ℝ) (g : ι → M) {S : ℝ}
    (h0 : S ≠ 0) (hP : ∑ v ∈ s with c < f v, w v * (f v - c) = S)
    (hN : ∑ u ∈ s with ¬ c < f u, w u * (c - f u) = S) :
    ∑ p ∈ (s.filter fun v => c < f v) ×ˢ (s.filter fun u => ¬ c < f u),
      ((w p.1 * (w p.2 * (c - f p.2)) / S) • g p.1 + (w p.2 * (w p.1 * (f p.1 - c)) / S) • g p.2) =
      ∑ v ∈ s, w v • g v := by
  rw [Finset.sum_add_distrib, Finset.sum_product, Finset.sum_product_right,
    ← Finset.sum_filter_add_sum_filter_not s fun v => c < f v]
  congr 1 <;> refine Finset.sum_congr rfl fun v _ => ?_ <;> dsimp only
  · rw [← Finset.sum_smul, ← Finset.sum_div, ← Finset.mul_sum, hN, mul_div_cancel_right₀ _ h0]
  · rw [← Finset.sum_smul, ← Finset.sum_div, ← Finset.mul_sum, hP, mul_div_cancel_right₀ _ h0]

/-- **Regular level sets.**  If `c` is not the value at a vertex of the simplex, then the level set
cuts the simplex in the convex hull of the points in which it cuts the edges. -/
theorem levelSet_inter_convexHull (f : E → ℝ) (hs : s ∈ K.faces) (hc : ∀ v ∈ s, f v ≠ c) :
    levelSet K (fun v => f v) c ∩ convexHull ℝ (s : Set E) =
      convexHull ℝ {x | ∃ u ∈ s, ∃ v ∈ s, f u < c ∧ c < f v ∧
        x = AffineMap.lineMap u v ((c - f u) / (f v - f u))} := by
  classical
  apply subset_antisymm
  · rintro x ⟨hx, hxs⟩
    obtain ⟨w, hw, hw1, rfl⟩ := Finset.mem_convexHull'.1 hxs
    rw [combination_mem_levelSet_iff f hs hw hw1] at hx
    have hN : ∀ u ∈ s.filter fun u => ¬ c < f u, u ∈ s ∧ f u < c := fun u hu =>
      let h := Finset.mem_filter.1 hu
      ⟨h.1, (not_lt.1 h.2).lt_of_ne (hc u h.1)⟩
    have hP : ∀ v ∈ s.filter fun v => c < f v, v ∈ s ∧ c < f v := fun v hv => Finset.mem_filter.1 hv
    set S := ∑ v ∈ s with c < f v, w v * (f v - c) with hS
    have hS' : ∑ u ∈ s with ¬ c < f u, w u * (c - f u) = S := by
      have h : ∑ v ∈ s, w v * (f v - c) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, hx, one_mul, sub_self]
      rw [← Finset.sum_filter_add_sum_filter_not s fun v => c < f v, ← hS, add_eq_zero_iff_eq_neg,
        ← Finset.sum_neg_distrib] at h
      rw [h]
      exact Finset.sum_congr rfl fun u _ => by ring
    have hP0 : ∀ v ∈ s.filter fun v => c < f v, 0 ≤ w v * (f v - c) := fun v hv =>
      mul_nonneg (hw v (hP v hv).1) (sub_nonneg.2 (hP v hv).2.le)
    have hN0 : ∀ u ∈ s.filter fun u => ¬ c < f u, 0 ≤ w u * (c - f u) := fun u hu =>
      mul_nonneg (hw u (hN u hu).1) (sub_nonneg.2 (hN u hu).2.le)
    have hS0 : S ≠ 0 := fun h => by
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg hP0).1 h
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg hN0).1 (hS'.trans h)
      refine zero_ne_one ((Finset.sum_eq_zero fun v hv => ?_).symm.trans hw1)
      by_cases hv' : c < f v
      · exact (mul_eq_zero.1 (h1 v (Finset.mem_filter.2 ⟨hv, hv'⟩))).resolve_right
          (sub_ne_zero.2 (hc v hv))
      · exact (mul_eq_zero.1 (h2 v (Finset.mem_filter.2 ⟨hv, hv'⟩))).resolve_right
          (sub_ne_zero.2 (hc v hv).symm)
    have hS1 : 0 < S := (Finset.sum_nonneg hP0).lt_of_ne' hS0
    have h1 := sum_pairs f (fun _ => (1 : ℝ)) hS0 rfl hS'
    have hterm : ∀ p ∈ (s.filter fun v => c < f v) ×ˢ (s.filter fun u => ¬ c < f u),
        (w p.1 * (w p.2 * (c - f p.2)) / S) • id p.1 +
          (w p.2 * (w p.1 * (f p.1 - c)) / S) • id p.2 = (w p.1 * w p.2 * (f p.1 - f p.2) / S) •
          AffineMap.lineMap p.2 p.1 ((c - f p.2) / (f p.1 - f p.2)) := fun p hp => by
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
      have hd : f p.1 - f p.2 ≠ 0 := (sub_pos.2 ((hN _ hp2).2.trans (hP _ hp1).2)).ne'
      rw [AffineMap.lineMap_apply_module, smul_add, smul_smul, smul_smul, add_comm]
      congr 2
      · field_simp
        ring
      · field_simp
    rw [show ∑ v ∈ s, w v • v = _ from (sum_pairs f id hS0 rfl hS').symm,
      Finset.sum_congr rfl hterm]
    refine (convex_convexHull ℝ _).sum_mem (fun p hp => ?_) ?_ fun p hp => subset_convexHull ℝ _ ?_
    · obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
      exact div_nonneg (mul_nonneg (mul_nonneg (hw _ (hP _ hp1).1) (hw _ (hN _ hp2).1))
        (sub_pos.2 ((hN _ hp2).2.trans (hP _ hp1).2)).le) hS1.le
    · simp only [smul_eq_mul, mul_one, hw1] at h1
      rw [← h1]
      exact Finset.sum_congr rfl fun p _ => by ring
    · obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
      exact ⟨p.2, (hN _ hp2).1, p.1, (hP _ hp1).1, (hN _ hp2).2, (hP _ hp1).2, rfl⟩
  · refine convexHull_min ?_ fun x hx y hy a b ha hb hab => ?_
    · rintro _ ⟨u, hu, v, hv, huc, hvc, rfl⟩
      have huv : u ≠ v := fun h => (huc.trans hvc).ne (h ▸ rfl)
      have hd : 0 < f v - f u := sub_pos.2 (huc.trans hvc)
      set t := (c - f u) / (f v - f u) with ht
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 huc.le) hd.le
      have ht1 : 0 ≤ 1 - t := sub_nonneg.2 ((div_le_one hd).2 (by linarith))
      have hp : {u, v} ⊆ s := Finset.insert_subset hu (Finset.singleton_subset_iff.2 hv)
      have h := combination_mem_levelSet_iff (c := c) (w := fun x => if x = u then 1 - t else t) f
        (K.down_closed hs hp (Finset.insert_nonempty _ _)) (fun x _ => by split_ifs <;> assumption)
        (by rw [Finset.sum_pair huv, if_pos rfl, if_neg huv.symm, sub_add_cancel])
      rw [Finset.sum_pair huv, if_pos rfl, if_neg huv.symm, Finset.sum_pair huv, if_pos rfl,
        if_neg huv.symm] at h
      rw [AffineMap.lineMap_apply_module]
      refine ⟨h.2 ?_, ?_⟩
      · rw [ht]
        field_simp
        ring
      · exact convex_convexHull ℝ _ (subset_convexHull ℝ _ hu) (subset_convexHull ℝ _ hv) ht1 ht0
          (sub_add_cancel 1 t)
    · refine ⟨?_, convex_convexHull ℝ _ hx.2 hy.2 ha hb hab⟩
      obtain ⟨w, hw, hw1, rfl⟩ := Finset.mem_convexHull'.1 hx.2
      obtain ⟨w', hw', hw1', rfl⟩ := Finset.mem_convexHull'.1 hy.2
      have h1 := (combination_mem_levelSet_iff f hs hw hw1).1 hx.1
      have h2 := (combination_mem_levelSet_iff f hs hw' hw1').1 hy.1
      have hf : ∑ v ∈ s, (a * w v + b * w' v) * f v = c := by
        simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]
        rw [← add_mul, hab, one_mul]
      have hx : a • ∑ v ∈ s, w v • v + b • ∑ v ∈ s, w' v • v =
          ∑ v ∈ s, (a * w v + b * w' v) • v := by
        simp only [Finset.smul_sum, add_smul, mul_smul, Finset.sum_add_distrib]
      rw [hx]
      refine (combination_mem_levelSet_iff f hs
        (fun v hv => add_nonneg (mul_nonneg ha (hw v hv)) (mul_nonneg hb (hw' v hv))) ?_).2 hf
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw1, hw1', mul_one, mul_one,
        hab]

end Published2.PLLevelSetTests
