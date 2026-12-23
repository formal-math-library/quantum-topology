import Canon.Knot.Polygonal
import Canon.Lemmas.Links2.SpanningDisc.Quadrilateral
import Canon.Published2.SpanningDisc
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic.Widening.CheckHomeomorphic
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Boundary

/-!
# Tests of the spanning discs
-/

namespace Published2.SpanningDisc.Sanity

open Geometry

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {D : SimplicialComplex ℝ E} {m : ℕ}
  {c : ZMod m → E}

/-- The edges of the boundary of a spanning disc are those of the polygon. -/
theorem mem_boundary_iff (h : IsSpanningDisc D c) (e : Finset E) :
    e ∈ (D.boundary 2).faces ∧ e.card = 2 ↔ ∃ i, (e : Set E) = {c i, c (i + 1)} := by
  rw [← h.2.2.2 e]
  refine and_congr_left fun _ => ⟨fun he => ⟨D.nonempty_of_mem_faces he.1, he.2⟩, fun he => ?_⟩
  obtain ⟨hne, u, hu, heu, hu'⟩ := he
  exact ⟨D.down_closed hu heu hne, u, hu, heu, hu'⟩

/-- The boundary of a spanning disc, as a set of points, is the closed polygon. -/
theorem space_boundary (h : IsSpanningDisc D c) :
    (D.boundary 2).space = ⋃ i, segment ℝ (c i) (c (i + 1)) := by
  ext x
  simp only [SimplicialComplex.mem_space_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨t, ht, hx⟩
    obtain ⟨u, hu, htu, hcard, hw⟩ := ht.2
    obtain ⟨i, hi⟩ := (mem_boundary_iff h u).1 ⟨⟨hu, u, hu, subset_rfl, hcard, hw⟩, hcard⟩
    exact ⟨i, by rw [← convexHull_pair, ← hi]; exact convexHull_mono (by exact_mod_cast htu) hx⟩
  · rintro ⟨i, hx⟩
    classical
    have hi : (({c i, c (i + 1)} : Finset E) : Set E) = {c i, c (i + 1)} := by simp
    exact ⟨_, ((mem_boundary_iff h _).2 ⟨i, hi⟩).1, by rwa [hi, convexHull_pair]⟩

/-- The points of a segment in its parametrisation. -/
private theorem lineMap_mem_segment (x y : E) {s : ℝ} (hs : 0 ≤ s ∧ s < 1) :
    (AffineMap.lineMap x y s : E) ∈ segment ℝ x y := by
  rw [segment_eq_image_lineMap]
  exact ⟨s, ⟨hs.1, hs.2.le⟩, rfl⟩

/-- If an edge of the polygon has a point in common with another one that is not its end point, then
its starting point belongs to the other edge. -/
theorem mem_edge_of_lineMap_mem (h : IsSpanningDisc D c) {i j : ZMod m} {s : ℝ} (hs : 0 ≤ s ∧ s < 1)
    (hx : (AffineMap.lineMap (c i) (c (i + 1)) s : E) ∈ segment ℝ (c j) (c (j + 1))) :
    c i = c j ∨ c i = c (j + 1) := by
  classical
  have he : ∀ i, ({c i, c (i + 1)} : Finset E) ∈ D.faces := fun i =>
    ((mem_boundary_iff h _).2 ⟨i, by simp⟩).1.1
  have hne : c i ≠ c (i + 1) := fun h' => by
    have := ((mem_boundary_iff h {c i, c (i + 1)}).2 ⟨i, by simp⟩).2
    rw [← h'] at this
    simp at this
  have h1 := lineMap_mem_segment (c i) (c (i + 1)) hs
  have h2 := D.inter_subset_convexHull (he i) (he j)
    ⟨by simpa [convexHull_pair] using h1, by simpa [convexHull_pair] using hx⟩
  by_contra hc
  have h3 : (({c i, c (i + 1)} : Finset E) : Set E) ∩ ({c j, c (j + 1)} : Finset E) ⊆
      {c (i + 1)} := by
    rintro y ⟨hy, hy'⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hy hy' ⊢
    exact hy.resolve_left fun hyi => hc (by rwa [hyi] at hy')
  have h4 := convexHull_mono h3 h2
  rw [convexHull_singleton, Set.mem_singleton_iff, AffineMap.lineMap_eq_right_iff] at h4
  exact h4.elim hne hs.2.ne

/-- The polygon is run through once: the edges, without their end points, have no point in common
and pass through no point twice. -/
theorem eq_of_lineMap_eq (h : IsSpanningDisc D c) {i j : ZMod m} {s t : ℝ} (hs : 0 ≤ s ∧ s < 1)
    (ht : 0 ≤ t ∧ t < 1) (hst : (AffineMap.lineMap (c i) (c (i + 1)) s : E) =
      AffineMap.lineMap (c j) (c (j + 1)) t) : i = j ∧ s = t := by
  obtain ⟨hm, hc, -⟩ := h.2
  have h1 : (1 : ZMod m) ≠ 0 := by
    have : Fact (1 < m) := ⟨by omega⟩
    exact one_ne_zero
  have h2 : (1 + 1 : ZMod m) ≠ 0 := fun h' => by
    have h3 : ((2 : ℕ) : ZMod m) = 0 := by rw [← h']; norm_num
    exact absurd (Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 m).1 h3)) (by omega)
  have hi := mem_edge_of_lineMap_mem h (i := i) (j := j) hs
    (hst ▸ lineMap_mem_segment (c j) (c (j + 1)) ht)
  have hj := mem_edge_of_lineMap_mem h (i := j) (j := i) ht
    (hst ▸ lineMap_mem_segment (c i) (c (i + 1)) hs)
  obtain rfl : i = j := by
    by_contra hij
    have hi' := hc (hi.resolve_left fun h' => hij (hc h'))
    rw [hc (hj.resolve_left fun h' => hij (hc h').symm), add_assoc] at hi'
    exact h2 (by simpa using hi')
  exact ⟨rfl, AffineMap.lineMap_injective ℝ (fun h' => h1 (by simpa using hc h')) hst⟩

/-- The boundary of a spanning disc is a polygonal knot. -/
theorem isPolygonal_space_boundary (h : IsSpanningDisc D c) :
    Knot.IsPolygonal (D.boundary 2).space := by
  rw [space_boundary h]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by have := h.2.1; omega⟩
  refine ⟨n, c, ?_, ?_⟩
  · rintro ⟨i, s⟩ ⟨-, hs⟩ ⟨j, t⟩ ⟨-, ht⟩ hst
    exact Prod.ext_iff.2 (eq_of_lineMap_eq h hs ht hst)
  · refine Set.Subset.antisymm ?_ (Set.iUnion_subset fun i => ?_)
    · rintro _ ⟨⟨i, s⟩, ⟨-, hs⟩, rfl⟩
      exact Set.mem_iUnion.2 ⟨i, lineMap_mem_segment _ _ hs⟩
    · rw [segment_eq_image_lineMap]
      rintro _ ⟨s, hs, rfl⟩
      rcases hs.2.lt_or_eq with hs' | rfl
      · exact ⟨(i, s), ⟨trivial, hs.1, hs'⟩, rfl⟩
      · exact ⟨((i + 1 : ZMod (n + 1)), 0), ⟨trivial, le_rfl, one_pos⟩,
          (AffineMap.lineMap_apply_zero _ _).trans (AffineMap.lineMap_apply_one _ _).symm⟩

/-- Two faces of a tetrahedron are a spanning disc of the closed polygon through its four
vertices. -/
theorem isSpanningDisc_twoTriangles :
    IsSpanningDisc (SimplicialComplex.onFinsupp (𝕜 := ℝ) twoTriangles)
      fun i : ZMod 4 => Finsupp.single (i : Fin 4) (1 : ℝ) :=
  ⟨SimplicialComplex.isCombinatorialBall_onFinsupp_omittingFaces (b := 1) (by simp)
    (Finset.subset_univ _) (Finset.mem_univ _) (by decide) rfl,
    isBoundaryCycle_onFinsupp isBoundaryCycle_twoTriangles⟩

/-- The same disc does not span the boundary of one of its two triangles. -/
theorem not_isSpanningDisc_oneTriangle :
    ¬ IsSpanningDisc (SimplicialComplex.onFinsupp (𝕜 := ℝ) twoTriangles)
      fun i : ZMod 3 => Finsupp.single ((![0, 1, 3] : Fin 3 → Fin 4) i) (1 : ℝ) := by
  intro h
  have h1 := (isSpanningDisc_twoTriangles.2.2.2
    ({Finsupp.single 1 1, Finsupp.single 2 1} : Finset (Fin 4 →₀ ℝ))).2 ⟨1, by
      rw [Finset.coe_pair]
      rfl⟩
  obtain ⟨i, hi⟩ := (h.2.2.2 _).1 h1
  have h2 : Finsupp.single 2 (1 : ℝ) ∈ (({Finsupp.single 1 1, Finsupp.single 2 1} :
    Finset (Fin 4 →₀ ℝ)) : Set (Fin 4 →₀ ℝ)) := by simp
  rw [hi] at h2
  have h3 : ∀ i : Fin 3, (![0, 1, 3] : Fin 3 → Fin 4) i ≠ 2 := by decide
  exact h2.elim (fun h' => h3 _ (SimplicialComplex.single_one_injective h').symm)
    fun h' => h3 _ (SimplicialComplex.single_one_injective h').symm

/-- A triangle together with an isolated point is no disc, although its boundary is that of the
triangle. -/
theorem not_isSpanningDisc_triangleAndPoint :
    ¬ IsSpanningDisc (SimplicialComplex.onFinsupp (𝕜 := ℝ) triangleAndPoint)
      fun i : ZMod 3 => Finsupp.single ((![0, 1, 2] : Fin 3 → Fin 4) i) (1 : ℝ) := by
  rintro ⟨hD, -⟩
  let _ (k : ℕ) : TopologicalSpace (Fin k →₀ ℝ) :=
    TopologicalSpace.induced (fun f : Fin k →₀ ℝ => (f : Fin k → ℝ)) inferInstance
  obtain ⟨_, _, _⟩ := SimplicialComplex.finsupp_induced_isHausdorffVectorTopology 3
  obtain ⟨_, _, _⟩ := SimplicialComplex.finsupp_induced_isHausdorffVectorTopology 4
  obtain ⟨-, f, -⟩ := hD.exists_homeomorph
  have hs : (SimplicialComplex.stdSimplex 2).space = convexHull ℝ
      ((Finset.univ.image fun i => Finsupp.single i 1 : Finset (Fin 3 →₀ ℝ)) : Set _) := by
    ext x
    refine ⟨fun hx => (SimplicialComplex.mem_convexHull_image_single _ x).2 ?_, fun hx =>
      SimplicialComplex.mem_space_iff.2 ⟨_,
        (SimplicialComplex.image_single_mem_faces_onFinsupp _ _).2 Finset.univ_nonempty, hx⟩⟩
    obtain ⟨h0, h1⟩ := SimplicialComplex.sum_eq_one_of_mem_space_onFinsupp hx
    exact ⟨h0, h1, fun i hi => absurd (Finset.mem_univ i) hi⟩
  have : PreconnectedSpace (SimplicialComplex.stdSimplex 2).space :=
    isPreconnected_iff_preconnectedSpace.1 (hs ▸ (convex_convexHull ℝ _).isPreconnected)
  have := f.symm.surjective.denseRange.preconnectedSpace f.symm.continuous
  have hmem (i : Fin 4) : Finsupp.single i (1 : ℝ) ∈
      (SimplicialComplex.onFinsupp (𝕜 := ℝ) triangleAndPoint).space := by
    refine (SimplicialComplex.mem_space_onFinsupp _ _).2 ⟨{i}, ⟨by simp, ?_⟩, fun j => ?_, by simp,
      fun j hj => Finsupp.single_eq_of_ne (by simpa using hj)⟩
    · revert i
      decide
    · rw [Finsupp.single_apply]
      split_ifs <;> simp
  obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge (c := (1 / 2 : ℝ))
    (f := fun x : (SimplicialComplex.onFinsupp (𝕜 := ℝ) triangleAndPoint).space => x.1 3)
    ((continuous_apply 3).comp (continuous_induced_dom.comp continuous_subtype_val))
    ⟨⟨_, hmem 0⟩, (Finsupp.single_eq_of_ne (by decide)).trans_le (by norm_num)⟩
    ⟨⟨_, hmem 3⟩, by norm_num⟩
  obtain ⟨s, ⟨-, hs⟩, -, h1, h0⟩ := (SimplicialComplex.mem_space_onFinsupp _ _).1 x.2
  have h3 : 3 ∈ s := by
    by_contra h3
    exact absurd (hx.symm.trans (h0 3 h3)) (by norm_num)
  rcases hs with hs | hs
  · exact absurd (hs h3) (by decide)
  · obtain rfl := hs.antisymm (Finset.singleton_subset_iff.2 h3)
    rw [Finset.sum_singleton] at h1
    exact absurd (hx.symm.trans h1) (by norm_num)

end Published2.SpanningDisc.Sanity
