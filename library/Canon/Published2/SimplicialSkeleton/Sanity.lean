/-
Tests for skeletons of simplicial complexes and boundaries of simplices.
-/
import Canon.Lemmas.Checks.RegularTriangulationFaces
import Canon.Published2.SimplicialSkeleton
import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Tests for skeletons and boundaries of simplices

* The `q`-skeleton is the space of a subcomplex; the `0`-skeleton is the set of the vertices, and
  the skeletons exhaust the space of the complex.
* The boundary of a simplex is its relative boundary, and the union of its facets; that of the
  standard simplex consists of the points with a vanishing coordinate.
* Example: the complex of all faces of a simplex of dimension `n + 1`, whose `n`-skeleton is the
  boundary of the simplex.
-/

namespace Published2.SimplicialSkeleton.Sanity

open Geometry Set

section Skeleton

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  (K : SimplicialComplex 𝕜 E)

/-- The `0`-skeleton is the set of the vertices. -/
theorem skeleton_zero : skeleton K 0 = K.vertices := by
  ext x
  constructor
  · rintro ⟨s, hs, hc, hx⟩
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1
      (le_antisymm hc (K.nonempty_of_mem_faces hs).card_pos)
    rw [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hx
    exact hx ▸ hs
  · intro hx
    exact ⟨{x}, hx, le_rfl, by simp⟩

/-- The skeletons increase with the dimension. -/
theorem skeleton_mono : Monotone (skeleton K) := by
  rintro p q hpq x ⟨s, hs, hc, hx⟩
  exact ⟨s, hs, hc.trans (Nat.succ_le_succ hpq), hx⟩

/-- The `q`-skeleton of a complex of dimension at most `q` is the whole space of the complex. -/
theorem skeleton_eq_space {q : ℕ} (hK : ∀ s ∈ K.faces, s.card ≤ q + 1) :
    skeleton K q = K.space := by
  ext x
  rw [SimplicialComplex.mem_space_iff]
  exact ⟨fun ⟨s, hs, _, hx⟩ => ⟨s, hs, hx⟩, fun ⟨s, hs, hx⟩ => ⟨s, hs, hK s hs, hx⟩⟩

/-- The skeletons exhaust the space of the complex. -/
theorem iUnion_skeleton : ⋃ q, skeleton K q = K.space := by
  ext x
  rw [mem_iUnion, SimplicialComplex.mem_space_iff]
  exact ⟨fun ⟨_, s, hs, _, hx⟩ => ⟨s, hs, hx⟩,
    fun ⟨s, hs, hx⟩ => ⟨s.card, s, hs, Nat.le_succ _, hx⟩⟩

/-- The `q`-skeleton is the space of a subcomplex of dimension at most `q`, which has all simplices
of `K` of these dimensions. -/
theorem exists_subcomplex (q : ℕ) : ∃ L : SimplicialComplex 𝕜 E, L ≤ K ∧
    (∀ s, s ∈ L.faces ↔ s ∈ K.faces ∧ s.card ≤ q + 1) ∧ L.space = skeleton K q := by
  let L : SimplicialComplex 𝕜 E :=
    { faces := {s | s ∈ K.faces ∧ s.card ≤ q + 1}
      isRelLowerSet_faces := fun s hs => ⟨K.nonempty_of_mem_faces hs.1, fun t hts ht =>
        ⟨K.down_closed hs.1 hts ht, (Finset.card_le_card hts).trans hs.2⟩⟩
      indep := fun hs => K.indep hs.1
      inter_subset_convexHull := fun hs ht => K.inter_subset_convexHull hs.1 ht.1 }
  refine ⟨L, fun s hs => hs.1, fun s => Iff.rfl, ?_⟩
  ext x
  rw [SimplicialComplex.mem_space_iff]
  exact ⟨fun ⟨s, hs, hx⟩ => ⟨s, hs.1, hs.2, hx⟩, fun ⟨s, hs, hc, hx⟩ => ⟨s, ⟨hs, hc⟩, hx⟩⟩

end Skeleton

section Boundary

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- The boundary of a simplex is the union of its facets, each obtained by dropping one vertex. -/
theorem simplexBoundary_eq_iUnion [DecidableEq E] (s : Finset E) :
    simplexBoundary 𝕜 s = ⋃ v ∈ s, convexHull 𝕜 (s.erase v : Set E) := by
  ext x
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨t, hts, hx⟩
    obtain ⟨v, hvs, hvt⟩ := Finset.exists_of_ssubset hts
    exact ⟨v, hvs, convexHull_mono (Finset.coe_subset.2
      (Finset.subset_erase.2 ⟨hts.1, hvt⟩)) hx⟩
  · rintro ⟨v, hvs, hx⟩
    exact ⟨s.erase v, Finset.erase_ssubset hvs, hx⟩

/-- The boundary of a point is empty. -/
theorem simplexBoundary_singleton (x : E) : simplexBoundary 𝕜 {x} = ∅ := by
  classical
  simp [simplexBoundary_eq_iUnion]

/-- The boundary of a segment consists of its two ends. -/
theorem simplexBoundary_pair [DecidableEq E] {x y : E} (h : x ≠ y) :
    simplexBoundary 𝕜 {x, y} = {x, y} := by
  rw [simplexBoundary_eq_iUnion]
  ext z
  simp [h]

end Boundary

/-- The boundary of the standard simplex consists of its points with a vanishing coordinate. -/
theorem simplexBoundary_stdSimplex (ι : Type*) [Fintype ι] [DecidableEq ι] :
    simplexBoundary ℝ (Finset.univ.image fun i : ι => (Pi.single i 1 : ι → ℝ)) =
      {x ∈ stdSimplex ℝ ι | ∃ i, x i = 0} := by
  have hinj : Function.Injective fun i : ι => (Pi.single i 1 : ι → ℝ) := fun i j h => by
    by_contra hij
    simpa [hij] using congrFun h i
  ext x
  constructor
  · rintro ⟨t, hts, hx⟩
    obtain ⟨v, hv, hvt⟩ := Finset.exists_of_ssubset hts
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    have ht : (t : Set (ι → ℝ)) ⊆ stdSimplex ℝ ι ∩ {y | y i = 0} := fun y hy => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (hts.1 hy)
      refine ⟨single_mem_stdSimplex ℝ j, ?_⟩
      have : i ≠ j := fun h => hvt (h ▸ hy)
      simp [this]
    have hc : Convex ℝ (stdSimplex ℝ ι ∩ {y : ι → ℝ | y i = 0}) := by
      refine (convex_stdSimplex ℝ ι).inter fun y hy z hz a b _ _ _ => ?_
      simp_all
    exact ⟨(convexHull_min ht hc hx).1, i, (convexHull_min ht hc hx).2⟩
  · rintro ⟨hx, i, hi⟩
    refine ⟨(Finset.univ.erase i).image fun i : ι => (Pi.single i 1 : ι → ℝ),
      (Finset.image_ssubset_image hinj).2 (Finset.erase_ssubset (Finset.mem_univ i)), ?_⟩
    have hsum : ∑ j ∈ Finset.univ.erase i, x j = 1 := by
      rw [← hx.2, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi, zero_add]
    have hx' : x = ∑ j ∈ Finset.univ.erase i, x j • (Pi.single j 1 : ι → ℝ) := by
      funext k
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_erase, Finset.mem_univ, and_true]
      split_ifs with hk
      · rfl
      · rw [not_not.1 hk, hi]
    rw [hx']
    exact (convex_convexHull ℝ _).sum_mem (fun j _ => hx.1 j) hsum fun j hj =>
      subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hj))

/-- The boundary of a simplex is its relative boundary: the boundary as a subset of the plane that
it spans. -/
theorem simplexBoundary_eq_intrinsicFrontier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E)) :
    simplexBoundary ℝ s = intrinsicFrontier ℝ (convexHull ℝ (s : Set E)) := by
  classical
  have hc : IsClosed (convexHull ℝ (s : Set E)) := s.finite_toSet.isClosed_convexHull ℝ
  rw [← closure_sdiff_intrinsicInterior, hc.closure_eq,
    ← Checks.RegularTriangulation.relint_eq_intrinsicInterior]
  ext x
  constructor
  · rintro ⟨t, hts, hx⟩
    refine ⟨convexHull_mono (Finset.coe_subset.2 hts.1) hx, ?_⟩
    rintro ⟨w, hw, hw1, hwx⟩
    obtain ⟨w', hw', hw1', hwx'⟩ := Finset.mem_convexHull'.1 hx
    obtain ⟨v, hvs, hvt⟩ := Finset.exists_of_ssubset hts
    have h := hs.eq_zero_of_sum_eq_zero_subtype
      (w := fun p => w p - if p ∈ t then w' p else 0)
      (by simp [Finset.inter_eq_right.2 hts.1, hw1, hw1'])
      (by simp [sub_smul, ite_smul, Finset.inter_eq_right.2 hts.1, hwx, hwx'])
      v hvs
    exact (hw v hvs).ne' (by simpa [hvt] using h)
  · rintro ⟨hx, hx'⟩
    obtain ⟨w, hw, hw1, rfl⟩ := Finset.mem_convexHull'.1 hx
    obtain ⟨v, hv, hv0⟩ : ∃ v ∈ s, w v = 0 := by
      by_contra! h
      exact hx' ⟨w, fun p hp => (hw p hp).lt_of_ne' (h p hp), hw1, rfl⟩
    refine ⟨s.erase v, Finset.erase_ssubset hv, Finset.mem_convexHull'.2
      ⟨w, fun p hp => hw p (Finset.mem_of_mem_erase hp), ?_, ?_⟩⟩
    · rw [← hw1, ← Finset.add_sum_erase _ _ hv, hv0, zero_add]
    · rw [← Finset.add_sum_erase _ _ hv, hv0, zero_smul, zero_add]

/-- Example.  The faces of an `(n + 1)`-simplex form a complex, and its `n`-skeleton is the boundary
of the simplex. -/
theorem exists_skeleton_eq_boundary {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) {n : ℕ} (hn : s.card = n + 2) :
    ∃ K : SimplicialComplex ℝ E, K.space = convexHull ℝ (s : Set E) ∧
      skeleton K n = simplexBoundary ℝ s := by
  classical
  let K : SimplicialComplex ℝ E :=
    { faces := {t | t.Nonempty ∧ t ⊆ s}
      isRelLowerSet_faces := fun t ht => ⟨ht.1, fun u hut hu => ⟨hu, hut.trans ht.2⟩⟩
      indep := fun ht => hs.mono (Finset.coe_subset.2 ht.2)
      inter_subset_convexHull := fun ht hu => by
        rw [hs.convexHull_inter ht.2 hu.2] }
  refine ⟨K, ?_, ?_⟩
  · ext x
    rw [SimplicialComplex.mem_space_iff]
    exact ⟨fun ⟨t, ht, hx⟩ => convexHull_mono (Finset.coe_subset.2 ht.2) hx, fun hx =>
      ⟨s, ⟨Finset.card_pos.1 (by omega), subset_rfl⟩, hx⟩⟩
  · ext x
    constructor
    · rintro ⟨t, ht, hc, hx⟩
      exact ⟨t, ht.2.ssubset_of_ne fun h => by rw [h] at hc; omega, hx⟩
    · rintro ⟨t, hts, hx⟩
      have := Finset.card_lt_card hts
      refine ⟨t, ⟨?_, hts.1⟩, by omega, hx⟩
      exact Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨x, hx⟩)

/-- Example.  The boundary of the unit interval consists of its two ends. -/
theorem simplexBoundary_Icc : simplexBoundary ℝ ({0, 1} : Finset ℝ) = {0, 1} :=
  simplexBoundary_pair zero_ne_one

/-- Example.  The unit interval is the space of a complex whose `0`-skeleton consists of the two
ends of the interval. -/
theorem exists_skeleton_Icc :
    ∃ K : SimplicialComplex ℝ ℝ, K.space = Icc 0 1 ∧ skeleton K 0 = {0, 1} := by
  have hs : AffineIndependent ℝ ((↑) : ({0, 1} : Finset ℝ) → ℝ) :=
    (affineIndependent_of_ne ℝ (zero_ne_one' ℝ)).range.mono (by simp [pair_comm])
  obtain ⟨K, hK, h⟩ := exists_skeleton_eq_boundary hs (n := 0) (Finset.card_pair zero_ne_one)
  refine ⟨K, ?_, h.trans simplexBoundary_Icc⟩
  rw [hK, Finset.coe_pair, convexHull_pair, segment_eq_Icc zero_le_one]

end Published2.SimplicialSkeleton.Sanity
