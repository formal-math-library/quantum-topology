/-
Tests for the face pairings of a triangulation as maps of points.
-/
import Canon.Models.DoubledTetrahedron
import Canon.Published3.Triangulation.FaceMap
import Canon.Topology.PiecewiseLinear.Pachner.Sanity

/-!
# Tests for face pairings as maps

* The identifications that a gluing makes are those of its face pairings, so the triangulated space
  is the quotient by them.
* The face pairing of the partner of a face is the inverse.
* Face pairings are isometries and send vertices to vertices.
* In the doubled tetrahedron they keep every point, in the Gieseking manifold they do not.
-/

namespace Published3.FaceMapSanity

open Canon.Models.DoubledTetrahedron TetrahedralGluing.Sanity

variable {τ : Type*} (g : TetrahedralGluing τ)

/-- The coordinates of the image. -/
theorem faceMap_apply (f : τ × Fin 4) (x : OppositeFace f.2) (c : Fin 4) :
    (faceMap g f x).1 (g.vertexMap f c) = x.1 c := by
  simp [faceMap, affineFaceMap, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]

/-- **The identifications.** The points of the tetrahedra that a gluing identifies are those of the
faces with their images under the face pairings. -/
theorem glued_iff (x y : Σ _ : τ, stdSimplex ℝ (Fin 4)) : g.Glued x y ↔
    ∃ (a : Fin 4) (h : (x.2 : Fin 4 → ℝ) a = 0),
      y = ⟨(g.partner (x.1, a)).1, (faceMap g (x.1, a) ⟨x.2, h⟩).1⟩ := by
  obtain ⟨t, x⟩ := x
  obtain ⟨s, y⟩ := y
  refine exists_congr fun a => ⟨?_, ?_⟩
  · rintro ⟨h, rfl, hc⟩
    refine ⟨h, Sigma.ext rfl (heq_of_eq (stdSimplex.ext (funext fun c => ?_)))⟩
    obtain ⟨c, rfl⟩ := (g.vertexMap (t, a)).surjective c
    exact (hc c).trans (faceMap_apply g (t, a) ⟨x, h⟩ c).symm
  · rintro ⟨h, e⟩
    obtain rfl : s = _ := congrArg Sigma.fst e
    obtain rfl := eq_of_heq (Sigma.mk.inj e).2
    exact ⟨h, rfl, fun c => faceMap_apply g (t, a) ⟨x, h⟩ c⟩

/-- **The partner.** A face pairing followed by that of the partner face is the identity. -/
theorem faceMap_partner (f : τ × Fin 4) (x : OppositeFace f.2) :
    (faceMap g (g.partner f) (faceMap g f x)).1 = x.1 := by
  refine stdSimplex.ext (funext fun c => ?_)
  have := faceMap_apply g (g.partner f) (faceMap g f x) (g.vertexMap f c)
  rwa [g.vertexMap_partner, Equiv.Perm.inv_def, Equiv.symm_apply_apply, faceMap_apply] at this

/-- **Isometries.** Face pairings keep the distances of the points of a face, measured in the
regular tetrahedron whose vertices are the unit vectors. -/
theorem dist_faceMap (f : τ × Fin 4) (x y : OppositeFace f.2) :
    dist (WithLp.toLp 2 (faceMap g f x).1.1) (WithLp.toLp 2 (faceMap g f y).1.1) =
      dist (WithLp.toLp 2 x.1.1) (WithLp.toLp 2 y.1.1) := by
  simp only [EuclideanSpace.dist_eq]
  refine congrArg _ ((Equiv.sum_comp (g.vertexMap f) _).symm.trans ?_)
  exact Finset.sum_congr rfl fun c _ =>
    congrArg (· ^ 2) (congrArg₂ dist (faceMap_apply g f x c) (faceMap_apply g f y c))

/-- **Vertices.** The face pairing of the face `f` sends its vertex `b` to the vertex
`g.vertexMap f b`. -/
theorem faceMap_vertex (f : τ × Fin 4) (b : Fin 4) (h : (Pi.single b 1 : Fin 4 → ℝ) f.2 = 0) :
    (faceMap g f ⟨stdSimplex.vertex b, h⟩).1 = stdSimplex.vertex (g.vertexMap f b) :=
  stdSimplex.map_vertex _ _

/-- **The doubled tetrahedron.** Every point of a face is glued to the point with the same
coordinates of the other tetrahedron. -/
theorem faceMap_doubleGluing (f : Fin 2 × Fin 4) (x : OppositeFace f.2) :
    (faceMap doubleGluing f x).1 = x.1 :=
  stdSimplex.map_id_apply _

/-- **The Gieseking manifold.** The vertex `1` of the face `0` is glued to the vertex `3`. -/
theorem faceMap_giesekingGluing :
    (faceMap giesekingGluing ((), 0) ⟨stdSimplex.vertex 1, by simp⟩).1 =
      stdSimplex.vertex 3 :=
  faceMap_vertex giesekingGluing ((), 0) 1 _

end Published3.FaceMapSanity
