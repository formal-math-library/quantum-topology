/-
The face pairings of a triangulation as maps of points.
-/
import Canon.Topology.PiecewiseLinear.Pachner

/-!
# Face pairings as maps

A triangulation by glued tetrahedra identifies the points of each face with those of its partner.
In barycentric coordinates the point of a face and its image have the same coordinates at vertices
that are glued.

## Main definition

* `Published3.faceMap g f`: the map from the face `f` onto the face to which it is glued.
-/

namespace Published3

/-- The face of the standard tetrahedron opposite to its vertex `a`: the points whose barycentric
coordinate at `a` is zero. -/
abbrev OppositeFace (a : Fin 4) : Type :=
  {x : stdSimplex ℝ (Fin 4) // (x : Fin 4 → ℝ) a = 0}

/-- The affine map of the tetrahedron that permutes its vertices by `σ` permutes the barycentric
coordinates. -/
private theorem map_perm_apply (σ : Equiv.Perm (Fin 4)) (x : stdSimplex ℝ (Fin 4)) {a b : Fin 4}
    (h : σ a = b) : stdSimplex.map σ x b = x a := by
  subst h
  simp [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]

/-- The affine homeomorphism of two faces of the tetrahedron that sends the vertices of the first to
those of the second by the bijection `σ`. -/
noncomputable def affineFaceMap (σ : Equiv.Perm (Fin 4)) {a b : Fin 4} (h : σ a = b) :
    OppositeFace a ≃ₜ OppositeFace b where
  toFun x := ⟨stdSimplex.map σ x.1, (map_perm_apply σ x.1 h).trans x.2⟩
  invFun y := ⟨stdSimplex.map σ.symm y.1,
    (map_perm_apply σ.symm y.1 (σ.symm_apply_eq.2 h.symm)).trans y.2⟩
  left_inv x := by simp [stdSimplex.map_comp_apply]
  right_inv y := by simp [stdSimplex.map_comp_apply]
  continuous_toFun := ((stdSimplex.continuous_map _).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((stdSimplex.continuous_map _).comp continuous_subtype_val).subtype_mk _

/-- The **face pairing** of a triangulation at the face `f = (t, a)`, the triangle of the
tetrahedron `t` opposite to its vertex `a`: the affine homeomorphism from this triangle onto the one
to which it is glued. It sends the vertex `b ≠ a` to the vertex `g.vertexMap f b`.

See more: rst-traversing-three-manifold p.11 -/
noncomputable def faceMap {τ : Type*} (g : TetrahedralGluing τ) (f : τ × Fin 4) :
    OppositeFace f.2 ≃ₜ OppositeFace (g.partner f).2 :=
  affineFaceMap (g.vertexMap f) (g.vertexMap_self f)

end Published3
