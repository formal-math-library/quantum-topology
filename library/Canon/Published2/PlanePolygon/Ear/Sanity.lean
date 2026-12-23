import Canon.Published2.PlanePolygon.Ear
import Canon.Lemmas.Links2.PlanePolygon.Quadrilateral
import Mathlib.Tactic

/-!
# Tests for ears of plane polygons
-/

namespace Published2.PlanePolygon.EarSanity

open Set Complex

/-! ### Triangles have no ears -/

/-- A polygon with an ear has at least four vertices: in a triangle the segment between the
neighbours of a vertex is a side. -/
theorem four_le_of_isEar {n : ℕ} {P : Polygon ℂ n} {i : Fin n} (h : IsEar P i) : 4 ≤ n := by
  have hv : ∀ j, P j ∈ P.boundary ℝ := fun j =>
    mem_iUnion.2 ⟨j, left_mem_affineSegment ℝ _ _⟩
  by_contra! hn
  have hn0 := i.pos
  interval_cases n
  · have h1 : (finRotate 1).symm i = finRotate 1 i := Subsingleton.elim _ _
    rw [IsEar, h1, openSegment_same] at h
    exact (h rfl).1 (hv _)
  · have h1 : ∀ i, (finRotate 2).symm i = finRotate 2 i := by decide
    rw [IsEar, h1, openSegment_same] at h
    exact (h rfl).1 (hv _)
  · have h1 : ∀ i, (finRotate 3).symm i = finRotate 3 (finRotate 3 i) := by decide
    refine (h (midpoint_mem_openSegment (𝕜 := ℝ) _ _)).1 (mem_iUnion.2 ⟨finRotate 3 i, ?_⟩)
    rw [Polygon.edgeSet, affineSegment_eq_segment, h1, midpoint_comm]
    exact midpoint_mem_segment _ _

/-! ### The unit square -/

/-- All four corners of the square are ears. -/
theorem isEar_square (i : Fin 4) : IsEar square i := by
  have h0 : openSegment ℝ I 1 ⊆ Jordan.inside (square.boundary ℝ) := by
    refine Subset.trans ?_ subset_inside_square
    rintro _ ⟨s, t, hs, ht, hst, rfl⟩
    simp
    exact ⟨⟨ht, by linarith⟩, hs, by linarith⟩
  have h1 : openSegment ℝ 0 (1 + I) ⊆ Jordan.inside (square.boundary ℝ) := by
    refine Subset.trans ?_ subset_inside_square
    rintro _ ⟨s, t, hs, ht, hst, rfl⟩
    simp
    exact ⟨ht, by linarith⟩
  fin_cases i
  exacts [h0, h1, (openSegment_symm ℝ 1 I).le.trans h0,
    (openSegment_symm ℝ (1 + I) 0).le.trans h1]

/-! ### A dart -/

/-- The dart has exactly two ears, the corners `-2 - i` and `2 - i`.  The reflex corner `0` is none,
and neither is the corner `3i`, although the angle there is less than half a turn. -/
theorem isEar_dart_iff (i : Fin 4) : IsEar dart i ↔ i = 1 ∨ i = 3 := by
  have h1 : openSegment ℝ (3 * I) 0 ⊆ Jordan.inside (dart.boundary ℝ) := by
    refine Subset.trans ?_ subset_inside_dart
    rintro _ ⟨s, t, hs, ht, hst, rfl⟩
    simp
    exact ⟨hs, by linarith⟩
  have h2 : ¬ openSegment ℝ (-2 - I) (2 - I) ⊆ Jordan.inside (dart.boundary ℝ) := fun h =>
    neg_I_notMem_inside_dart (h ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
      Complex.ext (by simp) (by simp; norm_num)⟩)
  fin_cases i
  · exact iff_of_false (fun h => h2 ((openSegment_symm ℝ _ _).le.trans h)) (by decide)
  · exact iff_of_true h1 (by decide)
  · exact iff_of_false h2 (by decide)
  · exact iff_of_true ((openSegment_symm ℝ _ _).le.trans h1) (by decide)

/-! ### Corner triangles -/

/-- The points of the corner triangle are the weighted means of its three corners. -/
theorem mem_cornerTriangle_iff {n : ℕ} (P : Polygon ℂ n) (i : Fin n) (z : ℂ) :
    z ∈ cornerTriangle P i ↔ ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
      z = a • P ((finRotate n).symm i) + b • P i + c • P (finRotate n i) := by
  constructor
  · refine fun hz => convexHull_min (t := {z | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
      z = a • P ((finRotate n).symm i) + b • P i + c • P (finRotate n i)}) ?_ ?_ hz
    · rintro _ (rfl | rfl | rfl)
      exacts [⟨1, 0, 0, by simp⟩, ⟨0, 1, 0, by simp⟩, ⟨0, 0, 1, by simp⟩]
    · rintro _ ⟨a, b, c, ha, hb, hc, h, rfl⟩ _ ⟨a', b', c', ha', hb', hc', h', rfl⟩ s t hs ht hst
      exact ⟨s * a + t * a', s * b + t * b', s * c + t * c', by positivity, by positivity,
        by positivity, by linear_combination s * h + t * h' + hst, by module⟩
  · rintro ⟨a, b, c, ha, hb, hc, h, rfl⟩
    have h3 := (convex_convexHull ℝ {P ((finRotate n).symm i), P i, P (finRotate n i)}).sum_mem
      (t := Finset.univ) (w := ![a, b, c])
      (z := ![P ((finRotate n).symm i), P i, P (finRotate n i)])
      (fun j _ => by fin_cases j <;> assumption) (by simp [Fin.sum_univ_three, h])
      (fun j _ => subset_convexHull _ _ (by fin_cases j <;> simp))
    rwa [Fin.sum_univ_three] at h3

/-- The corner triangle of the unit square at the corner `0`. -/
theorem cornerTriangle_square :
    cornerTriangle square 0 = {z : ℂ | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im ≤ 1} := by
  ext z
  refine (mem_cornerTriangle_iff square 0 z).trans ⟨?_, fun ⟨h1, h2, h3⟩ =>
    ⟨z.im, 1 - z.re - z.im, z.re, h2, by linarith, h1, by ring, ?_⟩⟩
  · rintro ⟨a, b, c, ha, hb, hc, h, rfl⟩
    change a • I + b • (0 : ℂ) + c • (1 : ℂ) ∈ {z : ℂ | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im ≤ 1}
    simp
    exact ⟨hc, ha, by linarith⟩
  · change z = z.im • I + (1 - z.re - z.im) • (0 : ℂ) + z.re • (1 : ℂ)
    exact Complex.ext (by simp) (by simp)

/-- The corner triangle contains the two sides at its vertex. -/
theorem edgeSet_subset_cornerTriangle {n : ℕ} (P : Polygon ℂ n) (i : Fin n) :
    P.edgeSet ℝ ((finRotate n).symm i) ⊆ cornerTriangle P i ∧
      P.edgeSet ℝ i ⊆ cornerTriangle P i := by
  simp only [Polygon.edgeSet, affineSegment_eq_segment, Equiv.apply_symm_apply]
  exact ⟨segment_subset_convexHull (by simp) (by simp),
    segment_subset_convexHull (by simp) (by simp)⟩

/-- If the three corners do not lie on a line, the corner triangle is the closed interior of the
simplex with these corners. -/
theorem cornerTriangle_eq_closedInterior {n : ℕ} (P : Polygon ℂ n) (i : Fin n)
    (h : AffineIndependent ℝ ![P ((finRotate n).symm i), P i, P (finRotate n i)]) :
    cornerTriangle P i = (Affine.Simplex.mk _ h).closedInterior := by
  rw [← Affine.Simplex.convexHull_eq_closedInterior, cornerTriangle]
  congr 1
  rw [Matrix.range_cons, Matrix.range_cons_cons_empty, singleton_union]

end Published2.PlanePolygon.EarSanity
