/-
Tests of the links of the points of a simple polyhedron.
-/
import Canon.Lemmas.Links2.DualSpine.Butterfly
import Canon.Published2.SimpleLink.Basic
import Canon.Published2.SimplicialComplex.Generated
import Canon.Topology.PiecewiseLinear.SpecialPolyhedron
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Order.IntermediateValue

/-!
# Tests of the links of the points of a simple polyhedron

None of the three links embeds in a line, so an interval is not one of them.  The cone over the
edges of a tetrahedron is the model of a true vertex that the library uses.
-/

namespace Published2.SimpleLink.BasicSanity

open Set

/-- If any two of three points of a set lie in a connected part without the third, then the set has
no continuous injection into the line. -/
theorem not_injective_of_joined {E : Type*} [TopologicalSpace E] {X : Set E} {f : X → ℝ}
    (hf : Continuous f) {p : Fin 3 → E} (h : ∀ k, ∃ S ⊆ X, IsPreconnected S ∧ p k ∉ S ∧
      ∀ i, i ≠ k → p i ∈ S) : ¬ Function.Injective f := by
  intro hi
  have hX (k : Fin 3) : p k ∈ X := by
    obtain ⟨i, hik⟩ := exists_ne k
    obtain ⟨S, hSX, -, -, hS⟩ := h i
    exact hSX (hS k hik.symm)
  have key (i j k : Fin 3) (hik : i ≠ k) (hjk : j ≠ k) (h1 : f ⟨p i, hX i⟩ ≤ f ⟨p k, hX k⟩)
      (h2 : f ⟨p k, hX k⟩ ≤ f ⟨p j, hX j⟩) : False := by
    obtain ⟨S, hSX, hS, hSk, hSi⟩ := h k
    have hS' : IsPreconnected (Subtype.val ⁻¹' S : Set X) := by
      rwa [← Topology.IsInducing.subtypeVal.isPreconnected_image,
        Subtype.image_preimage_coe, inter_eq_right.2 hSX]
    obtain ⟨x, hx, hxk⟩ := (hS'.image f hf.continuousOn).Icc_subset
      (mem_image_of_mem f (hSi i hik)) (mem_image_of_mem f (hSi j hjk)) ⟨h1, h2⟩
    exact hSk (by rw [← show (x : E) = p k from congrArg Subtype.val (hi hxk)]; exact hx)
  rcases le_total (f ⟨p 0, hX 0⟩) (f ⟨p 1, hX 1⟩) with h01 | h01 <;>
    rcases le_total (f ⟨p 1, hX 1⟩) (f ⟨p 2, hX 2⟩) with h12 | h12 <;>
    rcases le_total (f ⟨p 0, hX 0⟩) (f ⟨p 2, hX 2⟩) with h02 | h02
  · exact key 0 2 1 (by decide) (by decide) h01 h12
  · exact key 0 2 1 (by decide) (by decide) h01 h12
  · exact key 0 1 2 (by decide) (by decide) h02 h12
  · exact key 2 1 0 (by decide) (by decide) h02 h01
  · exact key 1 2 0 (by decide) (by decide) h01 h02
  · exact key 1 0 2 (by decide) (by decide) h12 h02
  · exact key 2 0 1 (by decide) (by decide) h12 h01
  · exact key 2 0 1 (by decide) (by decide) h12 h01

theorem not_injective_circle {f : Circle → ℝ} (hf : Continuous f) : ¬ Function.Injective f := by
  intro hi
  have hg : Continuous fun z : Circle => f z - f (-z) := by fun_prop
  obtain ⟨z, hz⟩ : ∃ z, f z - f (-z) = 0 := by
    rcases le_total (f 1) (f (-1)) with h | h
    · exact mem_range_of_exists_le_of_exists_ge hg ⟨1, by simpa using h⟩ ⟨-1, by simpa using h⟩
    · exact mem_range_of_exists_le_of_exists_ge hg ⟨-1, by simpa using h⟩ ⟨1, by simpa using h⟩
  have h1 : (z : ℂ) = -z := congrArg (Subtype.val : Circle → ℂ) (hi (sub_eq_zero.1 hz))
  exact z.coe_ne_zero (self_eq_neg.1 h1)

theorem not_injective_circleWithDiameter {f : circleWithDiameter → ℝ} (hf : Continuous f) :
    ¬ Function.Injective f := by
  have hseg (a b : ℂ) : IsPreconnected (segment ℝ a b) := (convex_segment a b).isPreconnected
  have h0 : (0 : ℂ) ∈ segment ℝ (-1 : ℂ) 1 := ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
    by simp⟩
  refine not_injective_of_joined hf (p := ![-1, 0, 1]) fun k => ?_
  fin_cases k
  · refine ⟨segment ℝ 0 1, fun z hz => Or.inr ((convex_segment _ _).segment_subset h0
      (right_mem_segment ℝ _ _) hz), hseg _ _, ?_, fun i hi => ?_⟩
    · rintro ⟨a, b, -, hb, -, h⟩
      have := congrArg Complex.re h
      simp at this
      linarith
    · fin_cases i
      · exact absurd rfl hi
      · exact left_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _
  · refine ⟨Metric.sphere 0 1, fun z hz => Or.inl hz, isPreconnected_sphere ?_ _ _, ?_,
      fun i hi => ?_⟩
    · rw [Complex.rank_real_complex]
      exact Cardinal.one_lt_two
    · simp
    · fin_cases i
      · simp
      · exact absurd rfl hi
      · simp
  · refine ⟨segment ℝ (-1) 0, fun z hz => Or.inr ((convex_segment _ _).segment_subset
      (left_mem_segment ℝ _ _) h0 hz), hseg _ _, ?_, fun i hi => ?_⟩
    · rintro ⟨a, b, ha, -, -, h⟩
      have := congrArg Complex.re h
      simp at this
      linarith
    · fin_cases i
      · exact left_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _
      · exact absurd rfl hi

theorem not_injective_tetrahedralGraph {f : tetrahedralGraph → ℝ} (hf : Continuous f) :
    ¬ Function.Injective f := by
  refine not_injective_of_joined hf (p := fun i => Pi.single i.castSucc 1) fun k =>
    ⟨{x ∈ stdSimplex ℝ (Fin 4) | x k.castSucc = 0 ∧ x 3 = 0}, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨hx, hk, h3⟩
    obtain ⟨i, j, hij⟩ := (by decide : ∀ k : Fin 3, ∃ i j : Fin 4, ∀ l, l ≠ i → l ≠ j →
      l = k.castSucc ∨ l = 3) k
    exact ⟨hx, i, j, fun l hi hj => (hij l hi hj).elim (fun h => h ▸ hk) fun h => h ▸ h3⟩
  · refine Convex.isPreconnected ((convex_stdSimplex ℝ (Fin 4)).inter (Convex.inter ?_ ?_))
    · exact (convex_hyperplane (LinearMap.isLinear (LinearMap.proj (R := ℝ) k.castSucc)) 0)
    · exact (convex_hyperplane (LinearMap.isLinear (LinearMap.proj (R := ℝ) 3)) 0)
  · rintro ⟨-, hk, -⟩
    simp at hk
  · intro i hi
    refine ⟨single_mem_stdSimplex ℝ _, Pi.single_eq_of_ne ?_ _, Pi.single_eq_of_ne ?_ _⟩
    · exact fun h => hi (Fin.castSucc_injective 3 h).symm
    · exact (Fin.castSucc_lt_last i).ne'

/-- Property. None of the three links has a continuous injection into the line. -/
theorem not_injective {X : Type*} [TopologicalSpace X] (h : IsSimpleLink X) {f : X → ℝ}
    (hf : Continuous f) : ¬ Function.Injective f := by
  intro hi
  rcases h with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact not_injective_circle (hf.comp e.symm.continuous) (hi.comp e.symm.injective)
  · exact not_injective_circleWithDiameter (hf.comp e.symm.continuous) (hi.comp e.symm.injective)
  · exact not_injective_tetrahedralGraph (hf.comp e.symm.continuous) (hi.comp e.symm.injective)

/-- Non-example. An interval is not the link of a point of a simple polyhedron. -/
theorem not_isSimpleLink_Icc : ¬ IsSimpleLink (Icc (0 : ℝ) 1) := fun h =>
  not_injective h continuous_subtype_val Subtype.val_injective

/-- Property. Being such a link depends on the topology of the space alone. -/
theorem isSimpleLink_congr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    IsSimpleLink X ↔ IsSimpleLink Y := by
  have h (Z : Type) [TopologicalSpace Z] : Nonempty (X ≃ₜ Z) ↔ Nonempty (Y ≃ₜ Z) :=
    ⟨fun ⟨f⟩ => ⟨e.symm.trans f⟩, fun ⟨f⟩ => ⟨e.trans f⟩⟩
  rw [IsSimpleLink, IsSimpleLink, h, h, h]

/-- Link. The library's model of a true vertex of a simple polyhedron is the cone over the third
link, placed in space as the edges of a regular tetrahedron. -/
theorem vertexCone_eq_cone : SpineModel.vertexCone =
    {x | ∃ t ∈ Icc (0 : ℝ) 1, ∃ y ∈ tetrahedralGraph,
      x = t • ∑ i, y i • SpineModel.tetrahedronCorner i} := by
  ext x
  simp only [SpineModel.vertexCone, mem_iUnion, DualSpine.mem_convexHull_triple, mem_ofPred_eq]
  constructor
  · rintro ⟨i, j, hij, p, q, r, hp, hq, hr, hs, rfl⟩
    have hy (a b : ℝ) : ∑ k, (Pi.single i a + Pi.single j b : Fin 4 → ℝ) k •
        SpineModel.tetrahedronCorner k =
          a • SpineModel.tetrahedronCorner i + b • SpineModel.tetrahedronCorner j := by
      simp [add_smul, Finset.sum_add_distrib, Pi.single_apply]
    have hg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
        (Pi.single i a + Pi.single j b : Fin 4 → ℝ) ∈ tetrahedralGraph := by
      refine ⟨⟨fun k => ?_, ?_⟩, i, j, fun k hi hj => ?_⟩
      · simp only [Pi.add_apply, Pi.single_apply]
        split_ifs <;> simp [ha, hb, add_nonneg]
      · simp [Finset.sum_add_distrib, hab]
      · simp [hi, hj]
    rcases eq_or_lt_of_le (add_nonneg hq hr) with h | h
    · obtain ⟨rfl, rfl⟩ := (add_eq_zero_iff_of_nonneg hq hr).1 h.symm
      exact ⟨0, by simp, _, hg 1 0 zero_le_one le_rfl (add_zero 1), by simp⟩
    · refine ⟨q + r, ⟨h.le, by linarith⟩, _, hg (q / (q + r)) (r / (q + r)) (by positivity)
        (by positivity) (by field_simp), ?_⟩
      rw [hy, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h.ne', mul_div_cancel₀ _ h.ne',
        smul_zero, zero_add]
  · rintro ⟨t, ht, y, ⟨hy, i, j, hij⟩, rfl⟩
    obtain ⟨j, hne, hij⟩ : ∃ j, i ≠ j ∧ ∀ k, k ≠ i → k ≠ j → y k = 0 := by
      by_cases h : i = j
      · obtain ⟨k, hk⟩ := exists_ne i
        exact ⟨k, hk.symm, fun l hl _ => hij l hl (h ▸ hl)⟩
      · exact ⟨j, h, hij⟩
    have h1 : y i + y j = 1 := by
      rw [← hy.2, Fintype.sum_eq_add i j hne fun k hk => hij k hk.1 hk.2]
    refine ⟨i, j, hne, 1 - t, t * y i, t * y j, by linarith [ht.2], mul_nonneg ht.1 (hy.1 i),
      mul_nonneg ht.1 (hy.1 j), by linear_combination t * h1, ?_⟩
    rw [Fintype.sum_eq_add i j hne fun k hk => by rw [hij k hk.1 hk.2, zero_smul], smul_add,
      smul_smul, smul_smul, smul_zero, zero_add]

/-- Example. The diameter runs from one side of the circle to the other. -/
theorem re_mem_circleWithDiameter {u : ℝ} (h : |u| ≤ 1) : (u : ℂ) ∈ circleWithDiameter := by
  have h1 := abs_le.1 h
  refine Or.inr ⟨(1 - u) / 2, (1 + u) / 2, by linarith, by linarith, by ring, ?_⟩
  simp only [Complex.real_smul]
  push_cast
  ring

/-- Non-example. No other point inside the circle belongs to it. -/
theorem notMem_circleWithDiameter {z : ℂ} (h : ‖z‖ < 1) (h' : z.im ≠ 0) :
    z ∉ circleWithDiameter := by
  rintro (hz | ⟨a, b, -, -, -, rfl⟩)
  · rw [mem_sphere_zero_iff_norm] at hz
    exact h.ne hz
  · simp at h'

/-- Non-example. The barycentre of a face does not lie on an edge. -/
theorem centre_notMem_tetrahedralGraph : ![1 / 3, 1 / 3, 1 / 3, 0] ∉ tetrahedralGraph := by
  rintro ⟨-, i, j, h⟩
  obtain ⟨k, hk, hi, hj⟩ := (by decide : ∀ i j : Fin 4, ∃ k, k ≠ 3 ∧ k ≠ i ∧ k ≠ j) i j
  have h1 := h k hi hj
  fin_cases k <;> simp at h1 hk

/-- Value. The common edge of `n` triangles is a triple edge if and only if `n` is three. -/
theorem isTripleEdge_book_iff (n : ℕ) :
    IsTripleEdge (SimplicialComplex.generatedBy {t | ∃ i < n, t = {0, 1, i + 2}}) {0, 1} ↔
      n = 3 := by
  have hcard (i : ℕ) : ({0, 1, i + 2} : Finset ℕ).card = 3 :=
    Finset.card_eq_three.2 ⟨0, 1, i + 2, by omega, by omega, by omega, rfl⟩
  have h : {t ∈ PureComplex.facets (SimplicialComplex.generatedBy
      {t | ∃ i < n, t = {0, 1, i + 2}}) 2 | {0, 1} ⊆ t} =
      ((Finset.range n).image fun i => ({0, 1, i + 2} : Finset ℕ) : Finset (Finset ℕ)) := by
    ext t
    simp only [Finset.coe_image, Finset.coe_range, mem_image, mem_Iio]
    constructor
    · rintro ⟨⟨⟨-, _, ⟨i, hi, rfl⟩, hti⟩, ht⟩, -⟩
      exact ⟨i, hi, (Finset.eq_of_subset_of_card_le hti (by rw [hcard, ht])).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨⟨Finset.insert_nonempty _ _, _, ⟨i, hi, rfl⟩, subset_rfl⟩, hcard i⟩, by simp⟩
  have hinj : Function.Injective fun i : ℕ => ({0, 1, i + 2} : Finset ℕ) := by
    intro i j (hij : ({0, 1, i + 2} : Finset ℕ) = {0, 1, j + 2})
    have : i + 2 ∈ ({0, 1, j + 2} : Finset ℕ) := hij ▸ by simp
    simpa using this
  rw [IsTripleEdge, h, ncard_coe_finset, Finset.card_image_of_injective _ hinj, Finset.card_range]
  refine ⟨And.right, fun h3 => ⟨⟨⟨{0, 1, 0 + 2}, ?_⟩, rfl⟩, h3⟩⟩
  exact h.ge (Finset.mem_image_of_mem _ (Finset.mem_range.2 (h3 ▸ three_pos)))

end Published2.SimpleLink.BasicSanity
