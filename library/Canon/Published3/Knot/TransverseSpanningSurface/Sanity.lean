/-
Tests for polyhedral spanning surfaces in general position.
-/
import Canon.Lemmas.FurtherTheory.SurfaceLinks
import Canon.Lemmas.Links3.SimplicialComplex.CoordinateDiagonal
import Canon.Lemmas.Links3.SimplicialComplex.InfiniteStrip
import Canon.Lemmas.Links3.SimplicialComplex.SurfaceExamples
import Canon.Published3.Knot.TransverseSpanningSurface
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Tests for polyhedral spanning surfaces in general position

The surface of the tests is the triangle spanned by the unit vectors of a space of dimension three.
It spans the boundary of the triangle, and it is transverse to the diagonal of the unit cube, which
crosses it at its centre, and not to itself.  A triangle with a further edge is no surface, and two
disjoint triangles are not connected.  A spanning surface is compact, and its link has no ends; so
an infinite strip does not span the two lines that bound it.
-/

namespace Published3.Polyhedral

open Geometry Geometry.SimplicialComplex Geometry.SimplicialComplex.CoordinateTriangle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K P : SimplicialComplex ℝ E}
  {A L : Set E}

/-! ### First properties -/

/-- Being transverse is a symmetric relation. -/
theorem isTransverse_comm : IsTransverse K P A ↔ IsTransverse P K A :=
  ⟨fun h s hs t ht x hx h₁ h₂ => by rw [Set.union_comm]; exact h t ht s hs x hx h₂ h₁,
    fun h s hs t ht x hx h₁ h₂ => by rw [Set.union_comm]; exact h t ht s hs x hx h₂ h₁⟩

/-- The dimensions of two simplices of transverse complexes that meet outside `A` add up to at least
the dimension of the space.  So in a space of dimension three the vertices of a surface miss the
triangles of the other complex, and its edges miss the edges. -/
theorem IsTransverse.finrank_add_two_le [FiniteDimensional ℝ E] (h : IsTransverse K P A)
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ P.faces) {x : E} (hx : x ∉ A)
    (hxs : x ∈ convexHull ℝ (s : Set E)) (hxt : x ∈ convexHull ℝ (t : Set E)) :
    Module.finrank ℝ E + 2 ≤ s.card + t.card := by
  classical
  have hspan := h s hs t ht x hx hxs hxt
  have h₁ : x ∈ affineSpan ℝ (s : Set E) := convexHull_subset_affineSpan _ hxs
  have h₂ : x ∈ affineSpan ℝ (t : Set E) := convexHull_subset_affineSpan _ hxt
  have hdir := AffineSubspace.direction_sup h₁ h₂
  rw [← AffineSubspace.span_union, hspan, AffineSubspace.direction_top, vsub_self,
    Submodule.span_zero_singleton, sup_bot_eq] at hdir
  have hle : ∀ u : Finset E, u.Nonempty →
      Module.finrank ℝ (affineSpan ℝ (u : Set E)).direction + 1 ≤ u.card := by
    intro u hu
    rw [direction_affineSpan]
    have := finrank_vectorSpan_image_finset_le ℝ (id : E → E) u
      (Nat.sub_add_cancel hu.card_pos).symm
    rw [Finset.image_id] at this
    have := hu.card_pos
    omega
  have hsum := Submodule.finrank_add_le_finrank_add_finrank
    (affineSpan ℝ (s : Set E)).direction (affineSpan ℝ (t : Set E)).direction
  rw [← hdir, finrank_top] at hsum
  have := hle s (K.nonempty_of_mem_faces hs)
  have := hle t (P.nonempty_of_mem_faces ht)
  omega

/-! ### The triangle of the unit vectors -/

/-- The triangle is transverse to the diagonal of the cube. -/
theorem isTransverse_complex_diagonal :
    IsTransverse complex diagonal boundarySet := by
  classical
  intro s hs t ht x hx hxs hxt
  obtain ⟨u, -, rfl⟩ := (mem_faces s).1 hs
  obtain ⟨h₀, h₁, h₂⟩ := mem_convexHull_image_vertex.1 hxs
  have hu : ∀ i, i ∈ u := fun i => by_contra fun hi => hx ⟨h₀, h₁, i, h₂ i hi⟩
  obtain ⟨t', ht', rfl⟩ := (mem_faces_imageOfInjOn _ _ _).1 ht
  have hzero : (0 : ℝ) ∈ t' := by
    by_contra h
    have hsub : t' ⊆ {1} := fun a ha => by
      rcases Finset.mem_insert.1 (ht'.2 ha) with rfl | ha
      exacts [(h ‹_›).elim, ha]
    have hx1 := convexHull_mono (Finset.coe_subset.2 (Finset.image_subset_image hsub)) hxt
    rw [Finset.image_singleton, Finset.coe_singleton, convexHull_singleton] at hx1
    rw [Set.mem_singleton_iff.1 hx1] at h₁
    norm_num [Fin.sum_univ_three] at h₁
  set S : Set (EuclideanSpace ℝ (Fin 3)) := _ ∪ _ with hS
  have h0S : (0 : EuclideanSpace ℝ (Fin 3)) ∈ affineSpan ℝ S :=
    subset_affineSpan ℝ S (Or.inr (Finset.mem_coe.2 (Finset.mem_image.2 ⟨0, hzero, by simp⟩)))
  rw [← AffineSubspace.direction_eq_top_iff_of_nonempty ⟨0, h0S⟩, eq_top_iff]
  intro y _
  have hy : y = ∑ i, y i • vertex i := by
    ext j
    simp [vertex, toEuclid_apply, Finsupp.single_apply]
  rw [hy]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  have hi := AffineSubspace.vsub_mem_direction
    (subset_affineSpan ℝ S (Or.inl (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (hu i))))) h0S
  rwa [vsub_eq_sub, sub_zero] at hi

/-- The triangle is not transverse to itself: it meets itself in its centre, and it spans a plane.
-/
theorem not_isTransverse_complex_self :
    ¬ IsTransverse complex complex boundarySet := by
  intro h
  have hmem := (mem_faces _).2 ⟨Finset.univ, Finset.univ_nonempty, rfl⟩
  have hc : (WithLp.toLp 2 fun _ => 1 / 3 : EuclideanSpace ℝ (Fin 3)) ∈ convexHull ℝ
      (Finset.univ.image vertex : Set (EuclideanSpace ℝ (Fin 3))) :=
    mem_convexHull_image_vertex.2 ⟨fun _ => by norm_num, by norm_num [Fin.sum_univ_three],
      fun i hi => (hi (Finset.mem_univ i)).elim⟩
  have htop := h _ hmem _ hmem _ (fun ⟨_, _, i, hi⟩ => by norm_num at hi) hc hc
  have hle := finrank_vectorSpan_image_finset_le ℝ vertex Finset.univ
    (n := 2) (by simp)
  rw [Set.union_self] at htop
  rw [← direction_affineSpan, htop, AffineSubspace.direction_top, finrank_top,
    finrank_euclideanSpace, Fintype.card_fin] at hle
  omega

/-- The triangle is transverse to its boundary away from the boundary, where they do not meet. -/
theorem isTransverse_complex_boundary :
    IsTransverse complex (complex.boundary 2)
      boundarySet :=
  fun _ _ _ ht _ hx _ hxt => (hx (space_boundary_complex ▸ mem_space_iff.2 ⟨_, ht, hxt⟩)).elim

/-- The triangle is a spanning surface of its boundary in general position to the diagonal. -/
theorem isTransverseSpanningSurface_complex :
    IsTransverseSpanningSurface complex diagonal boundarySet where
  isSurface := by
    classical
    convert isCombinatorialManifoldWithBoundary_complex <;> rfl
  isConnected := isConnected_space_complex
  nonempty := ⟨_, vertex_mem_boundarySet 0⟩
  space_boundary := space_boundary_complex
  isTransverse := isTransverse_complex_diagonal

/-- The triangle is not a spanning surface in general position to itself. -/
theorem not_isTransverseSpanningSurface_self : ¬ IsTransverseSpanningSurface
    complex complex boundarySet :=
  fun h => not_isTransverse_complex_self h.isTransverse

/-- A triangle with a further edge attached to it is not a spanning surface. -/
theorem not_isTransverseSpanningSurface_triangleWithEdge : ¬ IsTransverseSpanningSurface
    (onPi triangleWithEdge) ⊥ ((onPi triangleWithEdge).boundary 2).space :=
  fun h => not_isCombinatorialManifoldWithBoundary_triangleWithEdge (by convert h.isSurface <;> rfl)

/-- Two disjoint triangles do not count as a spanning surface of their boundary. -/
theorem not_isTransverseSpanningSurface_twoTriangles : ¬ IsTransverseSpanningSurface
    (onPi twoTriangles) ⊥ ((onPi twoTriangles).boundary 2).space :=
  fun h => not_isPreconnected_space_twoTriangles h.isConnected.isPreconnected

/-- A spanning surface contains its link. -/
theorem IsTransverseSpanningSurface.subset_space (h : IsTransverseSpanningSurface K P L) :
    L ⊆ K.space := by
  intro x hx
  obtain ⟨t, ht, hxt⟩ := mem_space_iff.1 (h.space_boundary.ge hx)
  exact mem_space_iff.2 ⟨t, ht.1, hxt⟩

/-! ### Compact surfaces and closed links -/

/-- A spanning surface has finitely many triangles. -/
theorem IsTransverseSpanningSurface.finite_faces (h : IsTransverseSpanningSurface K P L) :
    K.faces.Finite :=
  h.isSurface.1

/-- A spanning surface is compact. -/
theorem IsTransverseSpanningSurface.isCompact_space (h : IsTransverseSpanningSurface K P L) :
    IsCompact K.space :=
  isCompact_space_of_finite_faces h.finite_faces

/-- A link with a spanning surface is compact.  So it is no line. -/
theorem IsTransverseSpanningSurface.isCompact (h : IsTransverseSpanningSurface K P L) :
    IsCompact L :=
  h.space_boundary ▸ isCompact_space_of_finite_faces (h.finite_faces.subset fun _ ht => ht.1)

/-- A link with a spanning surface has no ends: each of its corners has two neighbours on it. -/
theorem IsTransverseSpanningSurface.ncard_neighbours (h : IsTransverseSpanningSurface K P L) {v : E}
    (hv : {v} ∈ (K.boundary 2).faces) :
    {w | v ≠ w ∧ ∃ e ∈ (K.boundary 2).faces, v ∈ e ∧ w ∈ e}.ncard = 2 := by
  classical
  have hK : K.IsCombinatorialManifoldWithBoundary 2 := by convert h.isSurface
  have hone (w : E) : (∃! t, t ∈ K.faces ∧ {v, w} ⊆ t ∧ t.card = 3) ↔
      {t | t ∈ K.faces ∧ t.card = 3 ∧ v ∈ t ∧ w ∈ t}.ncard = 1 := by
    have e (t : Finset E) : (t ∈ K.faces ∧ {v, w} ⊆ t ∧ t.card = 3) ↔
        t ∈ K.faces ∧ t.card = 3 ∧ v ∈ t ∧ w ∈ t := by
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff, and_comm (a := _ ∧ _)]
    simp only [Set.ncard_eq_one, Set.eq_singleton_iff_unique_mem, ExistsUnique, e,
      Set.mem_ofPred_eq]
  have hset : {w | v ≠ w ∧ ∃ e ∈ (K.boundary 2).faces, v ∈ e ∧ w ∈ e} =
      {w | v ≠ w ∧ {v, w} ∈ K.faces ∧
        {t | t ∈ K.faces ∧ t.card = 3 ∧ v ∈ t ∧ w ∈ t}.ncard = 1} := by
    ext w
    refine and_congr_right fun hvw => ?_
    rw [← hone]
    constructor
    · rintro ⟨e, ⟨-, u, hu, heu, hu2, huniq⟩, hve, hwe⟩
      obtain rfl : {v, w} = u := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset (heu hve) (Finset.singleton_subset_iff.2 (heu hwe)))
        (by rw [hu2, Finset.card_pair hvw])
      exact ⟨hu, huniq⟩
    · exact fun ⟨hu, huniq⟩ => ⟨_, ⟨hu, _, hu, subset_rfl, Finset.card_pair hvw, huniq⟩, by simp,
        by simp⟩
  obtain ⟨-, u, hu, hvu, hu2, huniq⟩ := hv
  obtain ⟨w, hwu, hwv⟩ := Finset.exists_mem_ne (by omega : 1 < u.card) v
  have hmem : w ∈ {w | v ≠ w ∧ ∃ e ∈ (K.boundary 2).faces, v ∈ e ∧ w ∈ e} :=
    ⟨hwv.symm, u, ⟨hu, u, hu, subset_rfl, hu2, huniq⟩, hvu (Finset.mem_singleton_self v), hwu⟩
  rw [hset] at hmem ⊢
  refine (FurtherTheory.SurfaceLinks.ncard_boundary_edges hK v).resolve_left fun h0 => ?_
  have hfin : {w | v ≠ w ∧ {v, w} ∈ K.faces ∧
      {t | t ∈ K.faces ∧ t.card = 3 ∧ v ∈ t ∧ w ∈ t}.ncard = 1}.Finite := by
    refine (hK.1.preimage (f := fun w => ({w} : Finset E))
      Finset.singleton_injective.injOn).subset fun w hw => ?_
    exact K.down_closed hw.2.1 (by simp) (Finset.singleton_nonempty w)
  exact Set.eq_empty_iff_forall_notMem.1 ((Set.ncard_eq_zero hfin).1 h0) w hmem

/-- An infinite strip, cut into triangles, is not a spanning surface of the two lines that bound it.
-/
theorem not_isTransverseSpanningSurface_strip : ¬ IsTransverseSpanningSurface strip ⊥
    {x | x 2 = 1 ∧ (x 0 = x 1 ∨ x 0 = x 1 + 1)} :=
  fun h => infinite_faces_strip h.finite_faces

end Published3.Polyhedral
