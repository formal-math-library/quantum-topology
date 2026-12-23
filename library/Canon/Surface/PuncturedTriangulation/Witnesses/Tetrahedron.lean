/-
The closed triangle and the boundary of the tetrahedron, with their triangulations.
-/
import Canon.Lemmas.Surface.PuncturedTriangulation

/-!
# Two triangulated surfaces

* `Surface.PuncturedIdealTriangulation.triangle`: the closed triangle, punctured at its three
  corners, with its triangulation by one triangle.
* `Surface.PuncturedIdealTriangulation.tetrahedron`: the boundary of the tetrahedron, a sphere,
  punctured at the four vertices, with its triangulation by the four faces.
-/

namespace Surface

namespace PuncturedIdealTriangulation

/-- The closed triangle with its three corners as punctures, triangulated by one triangle with
three different edges. -/
noncomputable def triangle :
    PuncturedIdealTriangulation (stdSimplex ℝ (Fin 3)) (Set.range triangleCorner) Unit (Fin 3) :=
  ofFaceMaps (fun _ k => k) (fun e => ⟨(), e, rfl⟩) (fun _ _ _ h _ => Or.inl (Prod.ext rfl h))
    (fun _ x => x) (fun _ => continuous_id) (fun s => ⟨(), s, rfl⟩)
    (by
      rintro p q ⟨k, l, hne, hs, -⟩
      exact absurd (Prod.ext (Subsingleton.elim _ _) hs) hne)
    (by
      rintro ⟨⟨⟩, x⟩ ⟨⟨⟩, y⟩ h
      cases h
      exact Relation.EqvGen.refl _)
    (by
      ext x
      exact ⟨fun ⟨c, hc⟩ => ⟨c.2, hc⟩, fun ⟨k, hk⟩ => ⟨((), k), hk⟩⟩)

/-- The corners of the faces of the tetrahedron with the vertices `0, 1, 2, 3`: the face `f` is
the one opposite to the vertex `f`, and its corners `0, 1, 2` are listed so that every edge of
the tetrahedron is run through in opposite directions by its two faces. -/
def tetraVertex : Fin 4 → Fin 3 → Fin 4 :=
  ![![1, 2, 3], ![0, 3, 2], ![0, 1, 3], ![0, 2, 1]]

/-- The edges of the tetrahedron on which the sides of its faces lie; the six edges are numbered
`0, …, 5` in the order `01, 02, 03, 12, 13, 23` of their pairs of vertices. -/
def tetraSide : Fin 4 → Fin 3 → Fin 6 :=
  ![![3, 5, 4], ![2, 5, 1], ![0, 4, 2], ![1, 3, 0]]

/-- The boundary of the tetrahedron: the points of the simplex of barycentric coordinates on
four vertices at which some coordinate is zero. -/
def tetraBoundary : Set (stdSimplex ℝ (Fin 4)) :=
  {y | ∃ v, (y : Fin 4 → ℝ) v = 0}

/-- The barycentric coordinates in the tetrahedron of a point of the face `f`, given by its
barycentric coordinates in the triangle. -/
def tetraFun (f : Fin 4) (x : stdSimplex ℝ (Fin 3)) (v : Fin 4) : ℝ :=
  ∑ i, if tetraVertex f i = v then (x : Fin 3 → ℝ) i else 0

theorem tetraVertex_ne (f : Fin 4) (i : Fin 3) : tetraVertex f i ≠ f := by
  revert f i
  decide

theorem tetraVertex_injective (f : Fin 4) : Function.Injective (tetraVertex f) := by
  revert f
  decide

theorem eq_or_exists_tetraVertex (f w : Fin 4) : w = f ∨ ∃ i, tetraVertex f i = w := by
  revert f w
  decide

/-- The coordinate of a point of the face `f` at the vertex `f` is zero. -/
theorem tetraFun_self (f : Fin 4) (x : stdSimplex ℝ (Fin 3)) : tetraFun f x f = 0 :=
  Finset.sum_eq_zero fun i _ => if_neg (tetraVertex_ne f i)

/-- The coordinate of a point of the face `f` at the corner `i` of the face. -/
theorem tetraFun_tetraVertex (f : Fin 4) (x : stdSimplex ℝ (Fin 3)) (i : Fin 3) :
    tetraFun f x (tetraVertex f i) = (x : Fin 3 → ℝ) i := by
  unfold tetraFun
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl]
  · intro j _ hj
    exact if_neg fun h => hj (tetraVertex_injective f h)
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem tetraFun_mem (f : Fin 4) (x : stdSimplex ℝ (Fin 3)) :
    tetraFun f x ∈ stdSimplex ℝ (Fin 4) := by
  refine ⟨fun v => Finset.sum_nonneg fun i _ => ?_, ?_⟩
  · split_ifs
    · exact x.2.1 i
    · exact le_rfl
  · unfold tetraFun
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact x.2.2

/-- The affine map from the closed triangle onto the face `f` of the tetrahedron. -/
def tetraMap (f : Fin 4) (x : stdSimplex ℝ (Fin 3)) : tetraBoundary :=
  ⟨⟨tetraFun f x, tetraFun_mem f x⟩, f, tetraFun_self f x⟩

theorem tetraMap_apply (f : Fin 4) (x : stdSimplex ℝ (Fin 3)) (v : Fin 4) :
    ((tetraMap f x : stdSimplex ℝ (Fin 4)) : Fin 4 → ℝ) v = tetraFun f x v :=
  rfl

theorem continuous_tetraMap (f : Fin 4) : Continuous (tetraMap f) := by
  refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun v => ?_) _) _
  refine continuous_finsetSum _ fun i _ => ?_
  by_cases h : tetraVertex f i = v
  · simp only [if_pos h]
    exact (continuous_apply i).comp continuous_subtype_val
  · simp only [if_neg h]
    exact continuous_const

theorem tetraMap_ext {a b : tetraBoundary}
    (h : ∀ v, ((a : stdSimplex ℝ (Fin 4)) : Fin 4 → ℝ) v =
      ((b : stdSimplex ℝ (Fin 4)) : Fin 4 → ℝ) v) : a = b :=
  Subtype.ext (Subtype.ext (funext h))

theorem tetraSide_glued (f f' : Fin 4) (k l : Fin 3) (hne : (f, k) ≠ (f', l))
    (hs : tetraSide f k = tetraSide f' l) :
    tetraVertex f k = tetraVertex f' (l + 1) ∧ tetraVertex f (k + 1) = tetraVertex f' l ∧
      tetraVertex f (k + 2) = f' ∧ tetraVertex f' (l + 2) = f := by
  revert f f' k l
  decide

theorem exists_tetraSide_eq (f f' : Fin 4) (h : f ≠ f') :
    ∃ k l, tetraSide f k = tetraSide f' l := by
  revert f f'
  decide

theorem cases_fin3 (k i : Fin 3) : i = k ∨ i = k + 1 ∨ i = k + 2 := by
  revert k i
  decide

/-- Glued points of the triangles have the same image in the tetrahedron. -/
theorem tetraMap_eq_of_glued (p q : (_ : Fin 4) × stdSimplex ℝ (Fin 3))
    (h : ClosedSideGlued tetraSide p q) : tetraMap p.1 p.2 = tetraMap q.1 q.2 := by
  obtain ⟨k, l, hne, hs, hx, hy, h1, h2⟩ := h
  obtain ⟨e1, e2, e3, e4⟩ := tetraSide_glued p.1 q.1 k l hne hs
  refine tetraMap_ext fun w => ?_
  rw [tetraMap_apply, tetraMap_apply]
  rcases eq_or_exists_tetraVertex p.1 w with rfl | ⟨i, rfl⟩
  · rw [tetraFun_self, ← e4, tetraFun_tetraVertex, hy]
  · rcases cases_fin3 k i with rfl | rfl | rfl
    · rw [tetraFun_tetraVertex, e1, tetraFun_tetraVertex, h2]
    · rw [tetraFun_tetraVertex, e2, tetraFun_tetraVertex, h1]
    · rw [tetraFun_tetraVertex, e3, tetraFun_self, hx]

/-- Points of the triangles with the same image in the tetrahedron are equal or glued. -/
theorem eqvGen_of_tetraMap_eq (p q : (_ : Fin 4) × stdSimplex ℝ (Fin 3))
    (h : tetraMap p.1 p.2 = tetraMap q.1 q.2) :
    Relation.EqvGen (ClosedSideGlued tetraSide) p q := by
  obtain ⟨f, x⟩ := p
  obtain ⟨f', y⟩ := q
  have hv : ∀ v, tetraFun f x v = tetraFun f' y v := fun v =>
    congrArg (fun a : tetraBoundary => ((a : stdSimplex ℝ (Fin 4)) : Fin 4 → ℝ) v) h
  by_cases hf : f = f'
  · subst hf
    have hxy : x = y := DFunLike.ext _ _ fun i => by
      rw [← tetraFun_tetraVertex f x i, ← tetraFun_tetraVertex f y i, hv]
    rw [hxy]
    exact Relation.EqvGen.refl _
  · obtain ⟨k, l, hs⟩ := exists_tetraSide_eq f f' hf
    have hne : (f, k) ≠ (f', l) := fun e => hf (congrArg Prod.fst e)
    obtain ⟨e1, e2, e3, e4⟩ := tetraSide_glued f f' k l hne hs
    refine Relation.EqvGen.rel _ _ ⟨k, l, hne, hs, ?_, ?_, ?_, ?_⟩
    · rw [← tetraFun_tetraVertex f x (k + 2), e3, hv, tetraFun_self]
    · rw [← tetraFun_tetraVertex f' y (l + 2), e4, ← hv, tetraFun_self]
    · rw [← tetraFun_tetraVertex f' y l, ← e2, ← hv, tetraFun_tetraVertex]
    · rw [← tetraFun_tetraVertex f' y (l + 1), ← e1, ← hv, tetraFun_tetraVertex]

theorem tetraSide_surjective (e : Fin 6) : ∃ f k, tetraSide f k = e := by
  revert e
  decide

theorem tetraSide_le_two : SideLeTwo tetraSide := by
  unfold SideLeTwo
  decide

/-- The vertices of the tetrahedron, as points of its boundary: the points at which some
coordinate is `1`. -/
def tetraVertices : Set tetraBoundary :=
  {y | ∃ v, ((y : stdSimplex ℝ (Fin 4)) : Fin 4 → ℝ) v = 1}

/-- A point of the tetrahedron with a coordinate equal to `1` has its other coordinates zero. -/
theorem apply_eq_zero_of_apply_eq_one {a : stdSimplex ℝ (Fin 4)} {v w : Fin 4}
    (ha : (a : Fin 4 → ℝ) v = 1) (hw : w ≠ v) : (a : Fin 4 → ℝ) w = 0 := by
  have h0 := a.2.1 0
  have h1 := a.2.1 1
  have h2 := a.2.1 2
  have h3 := a.2.1 3
  have hs := a.2.2
  rw [Fin.sum_univ_four] at hs
  change (a : Fin 4 → ℝ) 0 + (a : Fin 4 → ℝ) 1 + (a : Fin 4 → ℝ) 2 + (a : Fin 4 → ℝ) 3 = 1 at hs
  change 0 ≤ (a : Fin 4 → ℝ) 0 at h0
  change 0 ≤ (a : Fin 4 → ℝ) 1 at h1
  change 0 ≤ (a : Fin 4 → ℝ) 2 at h2
  change 0 ≤ (a : Fin 4 → ℝ) 3 at h3
  fin_cases v <;> fin_cases w <;> simp at ha hw ⊢ <;> linarith

theorem exists_tetraVertex_eq (v : Fin 4) : ∃ f i, tetraVertex f i = v := by
  revert v
  decide

/-- Every point of the boundary of the tetrahedron lies on a face. -/
theorem exists_tetraMap_eq (s : tetraBoundary) : ∃ f x, tetraMap f x = s := by
  obtain ⟨y, v, hv⟩ := s
  have hv' : (y : Fin 4 → ℝ) v = 0 := hv
  have hs := y.2.2
  rw [Fin.sum_univ_four] at hs
  change (y : Fin 4 → ℝ) 0 + (y : Fin 4 → ℝ) 1 + (y : Fin 4 → ℝ) 2 + (y : Fin 4 → ℝ) 3 = 1 at hs
  refine ⟨v, ⟨fun i => (y : Fin 4 → ℝ) (tetraVertex v i), fun i => y.2.1 _, ?_⟩, ?_⟩
  · rw [Fin.sum_univ_three]
    fin_cases v <;> simp [tetraVertex] at hv' ⊢ <;> linarith
  · refine tetraMap_ext fun w => ?_
    rw [tetraMap_apply]
    rcases eq_or_exists_tetraVertex v w with rfl | ⟨i, rfl⟩
    · rw [tetraFun_self]
      exact hv'.symm
    · rw [tetraFun_tetraVertex]
      rfl

/-- The corners of the faces are mapped onto the vertices of the tetrahedron. -/
theorem range_tetraMap_triangleCorner :
    (Set.range fun c : Fin 4 × Fin 3 => tetraMap c.1 (triangleCorner c.2)) = tetraVertices := by
  ext y
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨tetraVertex c.1 c.2, ?_⟩
    rw [tetraMap_apply, tetraFun_tetraVertex, triangleCorner_apply, if_pos rfl]
  · rintro ⟨v, hv⟩
    obtain ⟨f, i, rfl⟩ := exists_tetraVertex_eq v
    refine ⟨(f, i), tetraMap_ext fun w => ?_⟩
    have h1 : ((tetraMap f (triangleCorner i) : stdSimplex ℝ (Fin 4)) : Fin 4 → ℝ)
        (tetraVertex f i) = 1 := by
      rw [tetraMap_apply, tetraFun_tetraVertex, triangleCorner_apply, if_pos rfl]
    by_cases hw : w = tetraVertex f i
    · rw [hw, h1, hv]
    · rw [apply_eq_zero_of_apply_eq_one h1 hw, apply_eq_zero_of_apply_eq_one hv hw]

/-- The boundary of the tetrahedron with its four vertices as punctures, triangulated by its
four faces; its six edges are each a side of two faces. -/
noncomputable def tetrahedron :
    PuncturedIdealTriangulation tetraBoundary tetraVertices (Fin 4) (Fin 6) :=
  ofFaceMaps tetraSide tetraSide_surjective tetraSide_le_two tetraMap continuous_tetraMap
    exists_tetraMap_eq tetraMap_eq_of_glued eqvGen_of_tetraMap_eq range_tetraMap_triangleCorner

end PuncturedIdealTriangulation

end Surface
