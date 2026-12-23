import Canon.Published2.PolyhedralCone
import Canon.Topology.PiecewiseLinear.Spine
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Tests for cones in a vector space

A set in a hyperplane that misses `c` is the base of a cone with vertex `c`; so a simplex is a cone
over the face opposite to a vertex. Conversely, a polyhedron that is the base of a cone lies in
finitely many hyperplanes that miss the vertex. A ball is the cone over the sphere from its centre.
An interval on a ray from the vertex is no base, nor is the vertex itself.
-/

namespace Published2.PolyhedralCone.Sanity

section General

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {c : E} {B X : Set E}

/-- A set in a hyperplane that misses `c` is the base of a cone with vertex `c`. -/
theorem isCone_of_affineMap (f : E →ᵃ[ℝ] ℝ) (hc : f c = 0) (hB : ∀ b ∈ B, f b = 1) :
    IsCone c B (insert c (convexJoin ℝ {c} B)) where
  notMem h := zero_ne_one (hc.symm.trans (hB c h))
  eq_insert := rfl
  eq_of_mem_segment := by
    rintro x hx b hb b' hb' ⟨r, t, -, -, hrt, rfl⟩ ⟨r', t', -, -, hrt', h⟩
    obtain rfl : t' = t := by
      simpa [Convex.combo_affine_apply, hrt, hrt', hc, hB b hb, hB b' hb'] using congrArg f h
    obtain rfl : r' = r := add_right_cancel (hrt'.trans hrt.symm)
    have ht : t' ≠ 0 := by
      rintro rfl
      exact hx (by rw [zero_smul, add_zero, ← add_zero r', hrt, one_smul])
    exact (smul_right_injective E ht (add_left_cancel h)).symm

/-- The vertex of a cone does not lie in the affine span of a simplex of the base. -/
theorem notMem_affineSpan (h : IsCone c B X) {s : Finset E}
    (hs : convexHull ℝ (s : Set E) ⊆ B) : c ∉ affineSpan ℝ (s : Set E) := by
  intro hc
  have hne : s.Nonempty := by
    rw [← Finset.coe_nonempty, ← affineSpan_nonempty ℝ]
    exact ⟨c, hc⟩
  -- `c` is an affine combination of the corners; the barycentre `x` is one with positive weights
  obtain ⟨w, hw, hwc⟩ : ∃ w : s → ℝ, ∑ v, w v = 1 ∧ c = ∑ v, w v • (v : E) := by
    have hc : c ∈ affineSpan ℝ (Set.range ((↑) : s → E)) := by simpa using hc
    obtain ⟨w, hw, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hc
    exact ⟨w, hw, Finset.affineCombination_eq_linear_combination _ _ _ hw⟩
  have hn : (0 : ℝ) < s.card := Nat.cast_pos.2 hne.card_pos
  have hmem (u : s → ℝ) (h0 : ∀ v, 0 ≤ u v) (h1 : ∑ v, u v = 1) : ∑ v, u v • (v : E) ∈ B :=
    hs ((convex_convexHull ℝ _).sum_mem (fun v _ => h0 v) h1
      fun v _ => subset_convexHull ℝ _ v.2)
  have hsum : ∑ _v : s, (s.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']
  set x : E := ∑ v : s, (s.card : ℝ)⁻¹ • (v : E) with hx
  have hxB : x ∈ B := hmem _ (fun _ => by positivity) hsum
  -- going on from `c` through `x` one stays in the simplex for a while
  obtain ⟨e, he, heB⟩ : ∃ e : ℝ, 0 < e ∧ x + e • (x - c) ∈ B := by
    have hM : 0 ≤ ∑ v, |w v| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨(s.card * (∑ v, |w v| + 1))⁻¹, by positivity, ?_⟩
    convert hmem (fun v => (s.card : ℝ)⁻¹ + (s.card * (∑ v, |w v| + 1))⁻¹ *
      ((s.card : ℝ)⁻¹ - w v)) (fun v => ?_) ?_ using 1
    · simp only [hwc, hx, add_smul, mul_smul, sub_smul, smul_sub, Finset.sum_add_distrib,
        Finset.smul_sum, Finset.sum_sub_distrib]
    · have hv : w v ≤ ∑ v, |w v| := (le_abs_self _).trans
        (Finset.single_le_sum (f := fun v => |w v|) (fun _ _ => abs_nonneg _) (Finset.mem_univ v))
      have h1 : (s.card * (∑ v, |w v| + 1))⁻¹ * w v ≤ (s.card : ℝ)⁻¹ := by
        rw [mul_inv, mul_assoc]
        exact mul_le_of_le_one_right (by positivity)
          (inv_mul_le_one_of_le₀ (by linarith) (by positivity))
      have h2 : 0 ≤ (s.card * (∑ v, |w v| + 1))⁻¹ * (s.card : ℝ)⁻¹ := by positivity
      rw [mul_sub]
      linarith
    · rw [Finset.sum_add_distrib, hsum, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum, hw,
        sub_self, mul_zero, add_zero]
  have hxc : x ≠ c := fun hxc => h.notMem (hxc ▸ hxB)
  have := h.eq_of_mem_segment x hxc x hxB _ heB (right_mem_segment ℝ c x)
    ⟨e / (1 + e), 1 / (1 + e), by positivity, by positivity, by field_simp; ring, ?_⟩
  · rw [left_eq_add, smul_eq_zero, sub_eq_zero] at this
    exact this.elim he.ne' hxc
  · match_scalars <;> field_simp
    ring

/-- A point outside the affine span of a simplex is separated from it by a hyperplane through the
simplex. -/
theorem exists_affineMap_of_notMem {s : Set E} (h : c ∉ affineSpan ℝ s) :
    ∃ f : E →ᵃ[ℝ] ℝ, f c = 0 ∧ ∀ b ∈ convexHull ℝ s, f b = 1 := by
  obtain rfl | ⟨v, hv⟩ := s.eq_empty_or_nonempty
  · exact ⟨AffineMap.const ℝ E 0, rfl, by simp⟩
  · have hv' : v ∈ affineSpan ℝ s := subset_affineSpan ℝ _ hv
    obtain ⟨g, hg, hker⟩ := Submodule.exists_le_ker_of_notMem
      (mt (AffineSubspace.vsub_right_mem_direction_iff_mem hv' c).1 h)
    refine ⟨(g (c -ᵥ v))⁻¹ • (AffineMap.const ℝ E (g c) - g.toAffineMap), by simp, fun b hb => ?_⟩
    have hb : g (b -ᵥ v) = 0 :=
      hker (AffineSubspace.vsub_mem_direction (convexHull_subset_affineSpan _ hb) hv')
    rw [vsub_eq_sub, map_sub, sub_eq_zero] at hb
    change (g (c - v))⁻¹ * (g c - g b) = 1
    rw [hb, ← map_sub]
    exact inv_mul_cancel₀ hg

/-- A simplex, or any other polytope that is a pyramid, is the cone from its apex over its base. -/
theorem isCone_convexHull_insert {s : Set E} (h : c ∉ affineSpan ℝ s) :
    IsCone c (convexHull ℝ s) (convexHull ℝ (insert c s)) := by
  obtain ⟨f, hc, hf⟩ := exists_affineMap_of_notMem h
  convert isCone_of_affineMap f hc hf using 1
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  · rw [convexHull_insert hs, Set.insert_eq_of_mem]
    obtain ⟨b, hb⟩ := hs.convexHull (𝕜 := ℝ)
    exact mem_convexJoin.2 ⟨c, rfl, b, hb, left_mem_segment ℝ c b⟩

/-- A compact polyhedron that is the base of a cone lies in finitely many hyperplanes that miss the
vertex. -/
theorem exists_finite_affineMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : E}
    {B X : Set E} (h : IsCone c B X) (hB : Geometry.SimplicialComplex.IsCompactPolyhedron B) :
    ∃ F : Set (E →ᵃ[ℝ] ℝ), F.Finite ∧ (∀ f ∈ F, f c = 0) ∧ ∀ b ∈ B, ∃ f ∈ F, f b = 1 := by
  obtain ⟨K, hK, rfl⟩ := hB
  choose! f hc hf using fun s (hs : s ∈ K.faces) =>
    exists_affineMap_of_notMem (notMem_affineSpan h (K.convexHull_subset_space hs))
  refine ⟨f '' K.faces, hK.image f, Set.forall_mem_image.2 hc, fun b hb => ?_⟩
  obtain ⟨s, hs, hb⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hb
  exact ⟨f s, ⟨s, hs, rfl⟩, hf s hs b hb⟩

end General

section Examples

/-- The ball is the cone from its centre over the sphere. -/
theorem isCone_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsCone (0 : E) (Metric.sphere 0 1) (Metric.closedBall 0 1) where
  notMem h := by simp at h
  eq_insert := by
    ext x
    rw [Set.mem_insert_iff, mem_convexJoin]
    constructor
    · refine fun hx => or_iff_not_imp_left.2 fun h0 => ⟨0, rfl, ‖x‖⁻¹ • x, ?_, 1 - ‖x‖, ‖x‖, ?_,
        norm_nonneg x, sub_add_cancel _ _, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
      · exact sub_nonneg.2 (mem_closedBall_zero_iff.1 hx)
      · rw [smul_zero, zero_add, smul_inv_smul₀ (norm_ne_zero_iff.2 h0)]
    · rintro (rfl | ⟨_, rfl, b, hb, hx⟩)
      · exact Metric.mem_closedBall_self zero_le_one
      · exact (convex_closedBall 0 1).segment_subset (Metric.mem_closedBall_self zero_le_one)
          (Metric.sphere_subset_closedBall hb) hx
  eq_of_mem_segment := by
    rintro x hx b hb b' hb' ⟨r, t, -, ht, -, rfl⟩ ⟨r', t', -, ht', -, h⟩
    rw [smul_zero, smul_zero, zero_add, zero_add] at h
    rw [mem_sphere_zero_iff_norm] at hb hb'
    obtain rfl : t' = t := by
      simpa [norm_smul, hb, hb', abs_of_nonneg, ht, ht'] using congrArg norm h
    exact (smul_right_injective E (by rintro rfl; simp at hx) h).symm

/-- An interval that lies on a ray from a point is no base of a cone with this vertex. -/
theorem not_isCone_Icc (X : Set ℝ) : ¬IsCone 0 (Set.Icc 1 2) X := fun h => by
  have := h.eq_of_mem_segment 1 one_ne_zero 1 (by simp) 2 (by simp) (right_mem_segment ℝ 0 1)
    (by rw [segment_eq_Icc zero_le_two]; norm_num)
  norm_num at this

/-- A point is not the cone over itself. -/
theorem not_isCone_self (X : Set ℝ) : ¬IsCone 0 {0} X := fun h => h.notMem rfl

/-- The cone over the empty set is its vertex. -/
theorem isCone_empty_iff (X : Set ℝ) : IsCone 0 ∅ X ↔ X = {0} := by
  refine ⟨fun h => by simpa using h.eq_insert, ?_⟩
  rintro rfl
  exact ⟨id, by simp, fun _ _ _ h => h.elim⟩

end Examples

end Published2.PolyhedralCone.Sanity
