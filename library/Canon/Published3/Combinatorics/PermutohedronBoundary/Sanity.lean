/-
Tests for the boundary of a permutohedron.
-/
import Canon.Published3.Combinatorics.PermutohedronBoundary
import Canon.Lemmas.StatementNotions.KhovanovFlow.PermutohedronSpan
import Canon.StatementNotions.Permutohedron.Sanity
import Mathlib.Analysis.Convex.Intrinsic

/-!
# Tests for the boundary of a permutohedron

* A facet is a product of two permutohedra, and facets of sets of the same size are disjoint.
* The boundary is Mathlib's relative boundary of the permutohedron in its affine span.
* The boundary of the segment consists of its end points; a point has no boundary.
-/

namespace Published3.PermutohedronBoundarySanity

open StatementNotions StatementNotions.KhovanovFlow Finset Topology

variable {ι : Type*}

/-! ### Facets -/

/-- The facet of `T` is the product of the permutohedra on `T` and on the rest of `S`. -/
theorem mem_permutohedronFacet_iff [DecidableEq ι] {S T : Finset ι} (hT : T ⊆ S) (x : ι → ℝ) :
    x ∈ permutohedronFacet S T ↔ (∀ i ∉ S, x i = 0) ∧
      (fun i => if i ∈ T then x i else 0) ∈ permutohedron T ∧
        (fun i => if i ∈ S \ T then x i - T.card else 0) ∈ permutohedron (S \ T) :=
  PermutohedronSanity.mem_facet_iff hT x

/-- Facets of two different sets with the same number of elements are disjoint. -/
theorem disjoint_permutohedronFacet [DecidableEq ι] {S T U : Finset ι} (hT : T ⊆ S) (hU : U ⊆ S)
    (h : T.card = U.card) (hne : T ≠ U) :
    Disjoint (permutohedronFacet S T) (permutohedronFacet S U) :=
  PermutohedronSanity.facet_disjoint hT hU h hne

/-- The permutohedron on two coordinates is the segment from `(1, 2)` to `(2, 1)`.  The first
coordinate is as small as possible at the first end, the second coordinate at the second end. -/
theorem permutohedronFacet_fin_two :
    permutohedronFacet (univ : Finset (Fin 2)) {0} = {![1, 2]} ∧
      permutohedronFacet (univ : Finset (Fin 2)) {1} = {![2, 1]} := by
  have h (x : Fin 2 → ℝ) (hx : x ∈ permutohedron univ) : x 0 + x 1 = 3 := by
    have h1 := hx.2.1
    rw [Fin.sum_univ_two] at h1
    norm_num at h1
    exact h1
  constructor <;> ext x <;> constructor
  · rintro ⟨hx, h1⟩
    have := h x hx
    norm_num at h1
    ext i
    fin_cases i <;> simp <;> linarith
  · rintro rfl
    refine ⟨?_, by norm_num⟩
    rw [PermutohedronSanity.permutohedron_fin_two]
    exact left_mem_segment ℝ _ _
  · rintro ⟨hx, h1⟩
    have := h x hx
    norm_num at h1
    ext i
    fin_cases i <;> simp <;> linarith
  · rintro rfl
    refine ⟨?_, by norm_num⟩
    rw [PermutohedronSanity.permutohedron_fin_two]
    exact right_mem_segment ℝ _ _

/-! ### The boundary -/

/-- The points of the boundary. -/
theorem mem_permutohedronBoundary {S : Finset ι} {x : ι → ℝ} :
    x ∈ permutohedronBoundary S ↔
      ∃ T, (T.Nonempty ∧ T ⊂ S) ∧ x ∈ permutohedronFacet S T := by
  simp only [permutohedronBoundary, Set.mem_iUnion, exists_prop]

/-- **The boundary is the relative boundary** of the permutohedron in its affine span. -/
theorem permutohedronBoundary_eq (S : Finset ι) :
    permutohedronBoundary S = intrinsicFrontier ℝ (permutohedron S) := by
  classical
  have hQ : IsClosed ((↑) ⁻¹' permutohedron S : Set (affineSpan ℝ (permutohedron S))) :=
    (isCompact_permutohedron (S := S)).isClosed.preimage continuous_subtype_val
  have hdir : (affineSpan ℝ (permutohedron S)).direction = tangent S := by
    rw [direction_affineSpan, vectorSpan_permutohedron]
  ext x
  rw [mem_permutohedronBoundary, mem_intrinsicFrontier, hQ.frontier_eq]
  constructor
  · rintro ⟨T, ⟨⟨j, hj⟩, hTS⟩, hx, hT⟩
    obtain ⟨i, hi, hiT⟩ := exists_of_ssubset hTS
    have hxA := subset_affineSpan ℝ _ hx
    refine ⟨⟨x, hxA⟩, ⟨hx, fun hint => ?_⟩, rfl⟩
    set d : ι → ℝ := Pi.single i 1 - Pi.single j 1 with hd
    have hsum : ∀ U : Finset ι, ∑ k ∈ U, d k = (if i ∈ U then 1 else 0) - if j ∈ U then 1 else 0 :=
      fun U => by simp [hd, sum_sub_distrib, Pi.single_apply]
    have hdS : d ∈ tangent S := by
      refine ⟨fun k hk => ?_, by rw [hsum, if_pos hi, if_pos (hTS.1 hj), sub_self]⟩
      have h1 : k ≠ i := fun h => hk (h ▸ hi)
      have h2 : k ≠ j := fun h => hk (h ▸ hTS.1 hj)
      simp [hd, h1, h2]
    have hmem : ∀ t : ℝ, x + t • d ∈ affineSpan ℝ (permutohedron S) := fun t => by
      rw [add_comm]
      exact AffineSubspace.vadd_mem_of_mem_direction (hdir ▸ (tangent S).smul_mem t hdS) hxA
    have hγ : Continuous fun t : ℝ => (⟨x + t • d, hmem t⟩ : affineSpan ℝ (permutohedron S)) :=
      Continuous.subtype_mk (by fun_prop) _
    have h0 : ∀ᶠ t : ℝ in 𝓝 0, x + t • d ∈ permutohedron S := by
      refine hγ.continuousAt.eventually_mem (s := (↑) ⁻¹' permutohedron S) ?_
      simp only [zero_smul, add_zero]
      exact mem_interior_iff_mem_nhds.1 hint
    obtain ⟨t, ht, ht0⟩ := ((h0.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
    have h1 := ht.2.2 T hTS.1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hsum, hT,
      if_neg hiT, if_pos hj] at h1
    have : 0 < t := ht0
    linarith
  · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
    by_contra h
    refine hy' (mem_interior_iff_mem_nhds.2 ?_)
    have hc : Filter.Tendsto (fun z : affineSpan ℝ (permutohedron S) => (z - y : ι → ℝ)) (𝓝 y)
        (𝓝 0) := by
      have : Continuous fun z : affineSpan ℝ (permutohedron S) => (z - y : ι → ℝ) := by fun_prop
      exact this.tendsto' y 0 (sub_self _)
    filter_upwards [hc.eventually (eventually_add_mem_permutohedron hy)] with z hz
    have hzt : (z - y : ι → ℝ) ∈ tangent S := hdir ▸ AffineSubspace.vsub_mem_direction z.2 y.2
    have := hz hzt fun T hT hs => ?_
    · rwa [add_sub_cancel] at this
    · rcases T.eq_empty_or_nonempty with rfl | hT0
      · rw [sum_empty]
      rcases eq_or_ne T S with rfl | hTS
      · exact hzt.2.ge
      · exact absurd ⟨T, ⟨hT0, hT.ssubset_of_ne hTS⟩, hy, sub_eq_zero.1 hs⟩ h

/-- The boundary of the segment consists of its two ends. -/
theorem permutohedronBoundary_fin_two :
    permutohedronBoundary (univ : Finset (Fin 2)) = {![1, 2], ![2, 1]} := by
  have h : ∀ T : Finset (Fin 2), T.Nonempty ∧ T ⊂ univ ↔ T = {0} ∨ T = {1} := by decide
  ext x
  simp only [mem_permutohedronBoundary, h, or_and_right, exists_or, exists_eq_left,
    permutohedronFacet_fin_two.1, permutohedronFacet_fin_two.2]
  rfl

/-- The permutohedron on one coordinate is a point and has no boundary. -/
theorem permutohedronBoundary_singleton (i : ι) : permutohedronBoundary {i} = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨T, ⟨hT, hT'⟩, -⟩ := mem_permutohedronBoundary.1 hx
  exact hT.ne_empty (ssubset_singleton_iff.1 hT')

end Published3.PermutohedronBoundarySanity
