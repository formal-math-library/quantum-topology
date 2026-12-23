/-
Barycentric coordinates in a listed surface.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.ListComplex
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.SurfaceComplex

/-!
# Barycentric coordinates in a listed surface

In a surface that a list writes, a triangle is a set of three labels inside one member of the
list.  A point is given by its coordinates: it lies in a triangle, it is inner to a triangle when
all three coordinates are positive, and an edge has at most two triangles.

## Main definitions

* `NormalSurfaces.Conjugacy.IsTriangle c t`: the labels `t` span a triangle of `c`.
-/

open Set Manifold3 AbstractSimplicialComplex Canon Canon.TriangleSurface

namespace NormalSurfaces.Conjugacy

variable {c : ℕ × List (List ℕ)} {t : Finset (Fin (c.1 + 1))} {x : Fin (c.1 + 1) → ℝ}

/-- The labels span a triangle of the list. -/
def IsTriangle (c : ℕ × List (List ℕ)) (t : Finset (Fin (c.1 + 1))) : Prop :=
  t.card = 3 ∧ ∃ l ∈ c.2, ∀ i ∈ t, (i : ℕ) ∈ l

/-- A triangle is a largest simplex. -/
theorem IsTriangle.mem_topFaces (ht : IsTriangle c t) :
    t.map unitVertex ∈ topFaces (finite_faces_listComplex c) 2 := by
  refine (Canon.mem_topFaces _).2 ⟨(mem_faces_listComplex c).2 ⟨?_, ht.2⟩, ?_⟩
  · rw [← Finset.card_pos, ht.1]
    norm_num
  · rw [Finset.card_map, ht.1]

/-- The vertices of a triangle span a simplex. -/
theorem IsTriangle.mem_faces (ht : IsTriangle c t) : t.map unitVertex ∈ (listComplex c).faces :=
  ((Canon.mem_topFaces _).1 ht.mem_topFaces).1

/-- A largest simplex is a triangle. -/
theorem exists_isTriangle_of_mem_topFaces {s : Finset (Fin (c.1 + 1) → ℝ)}
    (hs : s ∈ topFaces (finite_faces_listComplex c) 2) :
    ∃ t, IsTriangle c t ∧ t.map unitVertex = s := by
  obtain ⟨hf, hcard⟩ := (Canon.mem_topFaces _).1 hs
  obtain ⟨t, rfl⟩ := exists_map_eq_of_mem_faces c hf
  exact ⟨t, ⟨by simpa using hcard, ((mem_faces_listComplex c).1 hf).2⟩, rfl⟩

/-- The coordinates of a point of the space are nonnegative and add up to one. -/
theorem mem_stdSimplex_of_mem (hx : x ∈ (listComplex c).space) :
    x ∈ stdSimplex ℝ (Fin (c.1 + 1)) := by
  rw [space_listComplex, tetrahedraSpace] at hx
  obtain ⟨l, -, hxl⟩ := mem_iUnion₂.1 hx
  exact hxl.1

/-- The coordinates are nonnegative. -/
theorem nonneg_of_mem (hx : x ∈ (listComplex c).space) (i : Fin (c.1 + 1)) : 0 ≤ x i :=
  (mem_stdSimplex_of_mem hx).1 i

/-- A point with no coordinates off a triangle has coordinates there that add up to one. -/
theorem sum_eq_one (hx : x ∈ (listComplex c).space) (h : ∀ i ∉ t, x i = 0) :
    ∑ i ∈ t, x i = 1 := by
  rw [Finset.sum_subset t.subset_univ fun i _ hi => h i hi]
  exact (mem_stdSimplex_of_mem hx).2

/-- Nonnegative coordinates on a triangle adding up to one give a point of the space. -/
theorem IsTriangle.mem_space (ht : IsTriangle c t) (h0 : ∀ i ∈ t, 0 ≤ x i)
    (h : ∀ i ∉ t, x i = 0) (h1 : ∑ i ∈ t, x i = 1) :
    x ∈ convexHull ℝ ((t.map unitVertex) : Set (Fin (c.1 + 1) → ℝ)) ∧
      x ∈ (listComplex c).space := by
  have hx : x ∈ closedFace t := by
    refine ⟨⟨fun i => ?_, ?_⟩, h⟩
    · by_cases hi : i ∈ t
      exacts [h0 i hi, (h i hi).ge]
    · rw [← Finset.sum_subset t.subset_univ fun i _ hi => h i hi, h1]
  have hx' := (convexHull_map_unitVertex t).symm.subset hx
  exact ⟨hx', (listComplex c).convexHull_subset_space ht.mem_faces hx'⟩

/-- A point of the hull of a triangle has no coordinates off it. -/
theorem eq_zero_of_mem_convexHull
    (hx : x ∈ convexHull ℝ ((t.map unitVertex) : Set (Fin (c.1 + 1) → ℝ))) :
    ∀ i ∉ t, x i = 0 := by
  rw [convexHull_map_unitVertex] at hx
  exact hx.2

/-- Every point of a listed surface is in a triangle. -/
theorem exists_isTriangle (hM : TopManifold.IsTopologicalManifold 2 (listComplex c).space)
    (hx : x ∈ (listComplex c).space) : ∃ t, IsTriangle c t ∧ ∀ i ∉ t, x i = 0 := by
  obtain ⟨f, hf, hxf⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
  obtain ⟨s, hs, hfs⟩ := exists_triangle_superset (finite_faces_listComplex c) hM hf
  obtain ⟨t, ht, rfl⟩ := exists_isTriangle_of_mem_topFaces hs
  exact ⟨t, ht, eq_zero_of_mem_convexHull (convexHull_mono (Finset.coe_subset.2 hfs) hxf)⟩

/-- The only triangle of a point with three positive coordinates. -/
theorem eq_of_forall_pos {t' : Finset (Fin (c.1 + 1))} (ht : IsTriangle c t)
    (ht' : IsTriangle c t') (hpos : ∀ i ∈ t, 0 < x i) (h : ∀ i ∉ t', x i = 0) : t = t' :=
  Finset.eq_of_subset_of_card_le (fun i hi => by_contra fun hi' => (hpos i hi).ne' (h i hi'))
    (by rw [ht.1, ht'.1])

/-- The open face of a triangle is where its three coordinates are positive. -/
theorem IsTriangle.mem_openFace_iff (ht : IsTriangle c t) :
    x ∈ openFace ((t.map unitVertex)) ↔
      (∀ i ∈ t, 0 < x i) ∧ (∀ i ∉ t, x i = 0) ∧ ∑ i ∈ t, x i = 1 := by
  classical
  constructor
  · rintro ⟨w, hw, hw1, rfl⟩
    have hval : ∀ j, (∑ y ∈ t.map unitVertex, w y • y) j =
        if j ∈ t then w (unitVertex j) else 0 := fun j => by
      simp only [Finset.sum_map, Finset.sum_apply, Pi.smul_apply, unitVertex_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
    · rw [hval, if_pos hi]
      exact hw _ (Finset.mem_map_of_mem _ hi)
    · rw [hval, if_neg hi]
    · rw [← hw1, Finset.sum_map t unitVertex w]
      exact Finset.sum_congr rfl fun i hi => by rw [hval, if_pos hi]
  · rintro ⟨hpos, h, h1⟩
    obtain ⟨hx, -⟩ := ht.mem_space (fun i hi => (hpos i hi).le) h h1
    obtain ⟨f, hft, hf, hxf⟩ := exists_mem_openFace hx
    obtain ⟨u, hu, rfl⟩ := Finset.subset_map_iff.1 hft
    suffices u = t from this ▸ hxf
    refine Finset.Subset.antisymm hu fun i hi => by_contra fun hiu => (hpos i hi).ne' ?_
    exact eq_zero_of_mem_convexHull (openFace_subset_convexHull _ hxf) i hiu

/-- An edge is in at most two triangles. -/
theorem eq_or_eq_or_eq (hM : TopManifold.IsTopologicalManifold 2 (listComplex c).space)
    {a b : Fin (c.1 + 1)} (hab : a ≠ b) {t₁ t₂ t₃ : Finset (Fin (c.1 + 1))}
    (h₁ : IsTriangle c t₁) (h₂ : IsTriangle c t₂) (h₃ : IsTriangle c t₃)
    (ha : a ∈ t₁ ∧ a ∈ t₂ ∧ a ∈ t₃) (hb : b ∈ t₁ ∧ b ∈ t₂ ∧ b ∈ t₃) :
    t₁ = t₂ ∨ t₁ = t₃ ∨ t₂ = t₃ := by
  classical
  by_contra! hne
  let e : Finset (Fin (c.1 + 1) → ℝ) := ({a, b} : Finset (Fin (c.1 + 1))).map unitVertex
  have hinj : ∀ {s s' : Finset (Fin (c.1 + 1))},
      s.map unitVertex = s'.map unitVertex → s = s' :=
    fun h => Finset.map_injective _ h
  have hsub : ∀ {s : Finset (Fin (c.1 + 1))}, a ∈ s → b ∈ s → e ⊆ (s.map unitVertex) := fun h h' =>
    Finset.map_subset_map.2 (Finset.insert_subset h (Finset.singleton_subset_iff.2 h'))
  have he : e ∈ edges (topFaces (finite_faces_listComplex c) 2) := mem_edges.2
    ⟨by rw [Finset.card_map, Finset.card_pair hab], _, h₁.mem_topFaces, hsub ha.1 hb.1⟩
  refine absurd (degree_le_two (finite_faces_listComplex c) hM subset_rfl he)
    (not_le.2 (Finset.two_lt_card_iff.2 ⟨t₁.map unitVertex, t₂.map unitVertex,
      t₃.map unitVertex,
      Finset.mem_filter.2 ⟨h₁.mem_topFaces, hsub ha.1 hb.1⟩,
      Finset.mem_filter.2 ⟨h₂.mem_topFaces, hsub ha.2.1 hb.2.1⟩,
      Finset.mem_filter.2 ⟨h₃.mem_topFaces, hsub ha.2.2 hb.2.2⟩,
      fun h => hne.1 (hinj h), fun h => hne.2.1 (hinj h), fun h => hne.2.2 (hinj h)⟩))

end NormalSurfaces.Conjugacy
