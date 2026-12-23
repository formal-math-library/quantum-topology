import Canon.Published3.Convex.SimplexUnion
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Order.Interval.Set.Infinite

/-!
# Tests of polyhedra of bounded size

* For dimension 0 they are the sets with boundedly many points, and a finite polyhedron never has
  more points than simplices.
* The unit square is the union of two triangles; the line is not a polyhedron.
* Polyhedra are compact, and under unions the numbers of simplices add.
-/

namespace Published3

open Set

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {d s t : ℕ} {X Y : Set E}

/-- Property. A finite polyhedron does not have more points than simplices. -/
theorem IsPolyhedronOfSize.encard_le (h : IsPolyhedronOfSize d t X) (hX : X.Finite) :
    X.encard ≤ t := by
  obtain ⟨S, hS, hv, rfl⟩ := h
  have hsub : ∀ T ∈ S, T.Subsingleton := by
    rintro T hT a ha b hb
    by_contra hab
    obtain ⟨v, rfl⟩ := hv T hT
    refine (Icc_infinite (zero_lt_one' ℝ)).image (AffineMap.lineMap_injective ℝ hab).injOn
      ((hX.subset (subset_sUnion_of_mem hT)).subset ?_)
    rintro _ ⟨c, hc, rfl⟩
    exact (convex_convexHull ℝ _).segment_subset ha hb
      (segment_eq_image_lineMap ℝ a b ▸ mem_image_of_mem _ hc)
  choose! T hT hxT using fun x (hx : x ∈ ⋃₀ S) => hx
  exact (encard_le_encard_of_injOn (f := T) hT fun x hx y hy hxy =>
    hsub _ (hT x hx) (hxT x hx) (hxy ▸ hxT y hy)).trans hS

/-- Value. With simplices of dimension 0, which are points, one gets the sets with at most `t`
points. -/
theorem isPolyhedronOfSize_zero_iff : IsPolyhedronOfSize 0 t X ↔ X.encard ≤ t := by
  constructor
  · intro h
    refine h.encard_le ?_
    obtain ⟨S, hS, hv, rfl⟩ := h
    refine (finite_of_encard_le_coe hS).sUnion fun T hT => ?_
    obtain ⟨v, rfl⟩ := hv T hT
    rw [show v = fun _ => v 0 from funext fun i => congrArg v (by omega), range_const,
      convexHull_singleton]
    exact finite_singleton _
  · intro h
    refine ⟨(fun x => {x}) '' X, (encard_image_le _ _).trans h, ?_, ?_⟩
    · rintro _ ⟨x, -, rfl⟩
      exact ⟨fun _ => x, by rw [range_const, convexHull_singleton]⟩
    · simp

/-- Example. The unit square is the union of two triangles. -/
theorem isPolyhedronOfSize_square :
    IsPolyhedronOfSize 2 2 (Icc 0 1 ×ˢ Icc 0 1 : Set (ℝ × ℝ)) := by
  refine ⟨{convexHull ℝ (range ![(0, 0), (1, 0), (1, 1)]),
    convexHull ℝ (range ![(0, 0), (0, 1), (1, 1)])}, ?_, ?_, ?_⟩
  · exact (encard_insert_le _ _).trans (by rw [encard_singleton, one_add_one_eq_two]; rfl)
  · rintro T (rfl | rfl) <;> exact ⟨_, rfl⟩
  · rw [sUnion_pair]
    refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, hy0, hy1⟩
      dsimp only at hx0 hy0 hx1 hy1
      rcases le_total y x with h | h
      · refine Or.inl (mem_convexHull_of_exists_fintype ![1 - x, x - y, y]
          ![(0, 0), (1, 0), (1, 1)] ?_ ?_ (fun i => mem_range_self i) ?_)
        · intro i
          fin_cases i <;> simp [*]
        · simp [Fin.sum_univ_three]
        · simp [Fin.sum_univ_three]
      · refine Or.inr (mem_convexHull_of_exists_fintype ![1 - y, y - x, x]
          ![(0, 0), (0, 1), (1, 1)] ?_ ?_ (fun i => mem_range_self i) ?_)
        · intro i
          fin_cases i <;> simp [*]
        · simp [Fin.sum_univ_three]
        · simp [Fin.sum_univ_three]
    all_goals
      refine convexHull_min ?_ ((convex_Icc 0 1).prod (convex_Icc 0 1))
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> simp

/-- Property. Under unions the numbers of simplices add. -/
theorem IsPolyhedronOfSize.union (hX : IsPolyhedronOfSize d s X) (hY : IsPolyhedronOfSize d t Y) :
    IsPolyhedronOfSize d (s + t) (X ∪ Y) := by
  obtain ⟨S, hS, hv, rfl⟩ := hX
  obtain ⟨T, hT, hw, rfl⟩ := hY
  refine ⟨S ∪ T, (encard_union_le _ _).trans ?_, fun P hP => hP.elim (hv P) (hw P),
    (sUnion_union _ _).symm⟩
  rw [Nat.cast_add]
  exact add_le_add hS hT

/-- Property. A polyhedron is compact. -/
theorem IsPolyhedronOfSize.isCompact [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] (h : IsPolyhedronOfSize d t X) : IsCompact X := by
  obtain ⟨S, hS, hv, rfl⟩ := h
  refine (finite_of_encard_le_coe hS).isCompact_sUnion fun T hT => ?_
  obtain ⟨v, rfl⟩ := hv T hT
  exact (finite_range v).isCompact_convexHull ℝ

/-- Non-example. The line is not a polyhedron of any size. -/
theorem not_isPolyhedronOfSize_line : ¬ IsPolyhedronOfSize d t (univ : Set ℝ) := fun h =>
  noncompact_univ ℝ h.isCompact

end Published3
