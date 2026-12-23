import Canon.Published2.GluingFlag.Triangulation
import Canon.Topology.Triangulation.Ideal.Sanity

/-!
# Tests for the barycentric subdivision of a triangulated 3-manifold

* There are 24 small tetrahedra in every tetrahedron, and each lies in its tetrahedron.
* The vertices that are not ideal are the barycentres of the faces of the tetrahedra.
* A triangulation of the hemisphere of the 3-sphere by two tetrahedra gives one by 48 tetrahedra.
-/

namespace Published2.GluingFlag.TriangulationSanity

open Equiv

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  (T : PartiallyIdealTriangulation M)

/-- The subdivision has 24 tetrahedra for every tetrahedron of the triangulation. -/
theorem card_tetrahedra :
    Nat.card (subdividedTriangulation T).gluing.ι = Nat.card T.gluing.ι * 24 := by
  change Nat.card (T.gluing.ι × Perm (Fin 4)) = _
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Perm (Fin 4)), Fintype.card_perm]
  rfl

/-- The small tetrahedron of an ordering of the vertices of the tetrahedron `t` lies in `t`. -/
theorem exists_pieceMap_eq (t : T.gluing.ι) (σ : Perm (Fin 4)) (x) :
    ∃ y, (subdividedTriangulation T).pieceMap ⟨(t, σ), x⟩ = T.pieceMap ⟨t, y⟩ := ⟨_, rfl⟩

/-- A small tetrahedron without an ideal vertex is mapped affinely onto the convex hull of the
barycentres of the faces: a point has the coordinates of the barycentres, weighted by its own
coordinates. -/
theorem pieceMap_of_not_truncated (t : T.gluing.ι) (σ : Perm (Fin 4)) (x)
    (ht : ¬T.gluing.truncated t (σ 0)) : ∃ y : truncatedTetrahedron (T.gluing.truncated t),
      (subdividedTriangulation T).pieceMap ⟨(t, σ), x⟩ = T.pieceMap ⟨t, y⟩ ∧
        ∀ k, y.1 (σ k) = ∑ j : Fin 4, x.1 j * if k ≤ j then 1 / ((j : ℕ) + 1 : ℝ) else 0 := by
  refine ⟨_, rfl, fun k => (pointOf_apply _ _ k).trans ?_⟩
  change sortedPoint (pushValue T.gluing (t, σ) x.1) k = _
  rw [show pushValue T.gluing (t, σ) x.1 = x.1 from if_neg ht]
  fin_cases k <;> simp [sortedPoint, Fin.sum_univ_four] <;> ring

/-- A vertex of a small tetrahedron that is not ideal is the barycentre of a face: the vertex `j` is
the barycentre of the first `j + 1` vertices of the ordering. -/
theorem pieceMap_vertex (t : T.gluing.ι) (σ : Perm (Fin 4)) (j : Fin 4)
    (x : truncatedTetrahedron ((subdividedTriangulation T).gluing.truncated (t, σ)))
    (hx : x.1 = Pi.single j 1) : ∃ y : truncatedTetrahedron (T.gluing.truncated t),
      (subdividedTriangulation T).pieceMap ⟨(t, σ), x⟩ = T.pieceMap ⟨t, y⟩ ∧
        ∀ k, y.1 (σ k) = if k ≤ j then 1 / ((j : ℕ) + 1 : ℝ) else 0 := by
  have h : pushValue T.gluing (t, σ) x.1 = Pi.single j 1 := by
    rw [← hx, pushValue]
    split_ifs with ht
    · refine push_of_eq_zero ?_
      have h0 := x.2.2 0 ⟨rfl, ht⟩
      rw [hx] at h0 ⊢
      rcases eq_or_ne j 0 with rfl | hj
      · norm_num at h0
      · exact Pi.single_eq_of_ne hj.symm 1
    · rfl
  refine ⟨_, rfl, fun k => (pointOf_apply _ _ k).trans ?_⟩
  change sortedPoint (pushValue T.gluing (t, σ) x.1) k = _
  rw [h]
  fin_cases j <;> fin_cases k <;> simp [sortedPoint] <;> norm_num

/-- Example. The triangulation of a hemisphere of the 3-sphere by two tetrahedra with one truncated
vertex has a subdivision with 48 tetrahedra. -/
theorem card_truncatedDouble :
    Nat.card (subdividedTriangulation PartiallyIdealTriangulation.Sanity.truncatedDouble).gluing.ι =
      48 := by
  rw [card_tetrahedra]
  exact congrArg (· * 24) (Nat.card_eq_fintype_card (α := Fin 2))

end Published2.GluingFlag.TriangulationSanity
