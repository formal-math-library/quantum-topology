/-
The ideal triangle, triangulated by itself.
-/
import Canon.Lemmas.Surface.IdealTriangulation

/-!
# The ideal triangle as a triangulated surface

One face, three boundary edges: the side `k` of the single face is the edge `k`.  Nothing is
glued, and the glued space is the ideal triangle itself.  The file also holds the disjoint union
of two triangles with the homeomorphism which exchanges them, and the triangle triangulated by
its mirror image.
-/

open Topology

namespace Surface

namespace IdealTriangulation

/-- The ideal triangle with its tautological ideal triangulation: one face, whose three sides are
three boundary edges. -/
noncomputable def triangle : IdealTriangulation idealTriangle Unit (Fin 3) where
  side := fun _ k => k
  finite_faces := inferInstance
  side_surjective e := ⟨(), e, rfl⟩
  side_le_two p q r hpq hqr := Or.inl (Prod.ext rfl hpq)
  toHomeomorph :=
    IdealRealization.homeomorphOfIsQuotientMap (fun p => p.2)
      (IsQuotientMap.of_inverse (f := Sigma.mk ()) continuous_sigmaMk
        (continuous_sigma fun _ => continuous_id) fun _ => rfl)
      (fun p q => by
        constructor
        · intro h
          exact Or.inl (Sigma.ext rfl (heq_of_eq h))
        · rintro (rfl | h)
          · rfl
          · exact absurd h (not_sideGlued_triangleSide p q))

/-- The face map of the tautological triangulation of the ideal triangle is the identity. -/
@[simp]
theorem triangle_faceMap (x : idealTriangle) : triangle.faceMap () x = x :=
  rfl

/-- The side labelling of the tautological triangulation of the ideal triangle. -/
@[simp]
theorem triangle_side (k : Fin 3) : triangle.side () k = k :=
  rfl

/-- The edge `k` of the ideal triangle is its side `k`, opposite to the vertex `k + 2`. -/
theorem triangle_edgeSet_eq (k : Fin 3) :
    triangle.edgeSet k = {x : idealTriangle | (x : Fin 3 → ℝ) (k + 2) = 0} := by
  ext x
  constructor
  · rintro ⟨f, l, y, hl, hy, rfl⟩
    obtain rfl : l = k := hl
    exact hy
  · intro hx
    exact ⟨(), k, x, rfl, hx, rfl⟩

/-! ### Two disjoint triangles -/

/-- The side labelling of two disjoint triangles: six edges, nothing glued. -/
def twoSide : Fin 2 → Fin 3 → Fin 2 × Fin 3 := fun f k => (f, k)

/-- Nothing is glued in two disjoint triangles. -/
theorem not_sideGlued_twoSide (p q : (_ : Fin 2) × idealTriangle) : ¬ SideGlued twoSide p q := by
  rintro ⟨k, l, hne, hs, -⟩
  exact hne hs

/-- The disjoint union of two ideal triangles, triangulated by them: two faces and six boundary
edges, the edge `(f, k)` being the side `k` of the face `f`. -/
def twoTriangles : IdealTriangulation (IdealRealization twoSide) (Fin 2) (Fin 2 × Fin 3) :=
  ofSide twoSide (fun e => ⟨e.1, e.2, rfl⟩) fun _ _ _ hpq _ => Or.inl hpq

/-- The index of the triangle which contains a point of the disjoint union of two triangles. -/
def twoIndex : IdealRealization twoSide → Fin 2 :=
  IdealRealization.faceIndex twoSide fun p q h => absurd h (not_sideGlued_twoSide p q)

/-- The index of a point of the triangle `f` is `f`. -/
@[simp]
theorem twoIndex_faceMap (f : Fin 2) (x : idealTriangle) :
    twoIndex (twoTriangles.faceMap f x) = f :=
  rfl

/-- The index of the triangle is a continuous function on the disjoint union. -/
theorem continuous_twoIndex : Continuous twoIndex :=
  IdealRealization.continuous_faceIndex _ _

/-- The homeomorphism of the disjoint union of two triangles which exchanges them. -/
def twoSwap : IdealRealization twoSide ≃ₜ IdealRealization twoSide :=
  IdealRealization.mapHomeomorph (Equiv.swap 0 1)
    ((Equiv.swap 0 1).prodCongr (Equiv.refl (Fin 3))) fun _ _ => rfl

/-- The exchange of the two triangles sends a point of one triangle to the point of the other
with the same barycentric coordinates. -/
@[simp]
theorem twoSwap_faceMap (f : Fin 2) (x : idealTriangle) :
    twoSwap (twoTriangles.faceMap f x) = twoTriangles.faceMap (Equiv.swap 0 1 f) x :=
  rfl

/-- The bijection of the labels of the six edges which exchanges the two triangles. -/
def twoSwapLabel : Fin 2 × Fin 3 ≃ Fin 2 × Fin 3 :=
  (Equiv.swap 0 1).prodCongr (Equiv.refl (Fin 3))

/-- The exchange of the two triangles carries the edge `e` onto the edge with the exchanged
label. -/
theorem twoSwap_image_edgeSet (e : Fin 2 × Fin 3) :
    twoSwap '' twoTriangles.edgeSet e = twoTriangles.edgeSet (twoSwapLabel e) := by
  ext s
  constructor
  · rintro ⟨_, ⟨f, k, x, he, hx, rfl⟩, rfl⟩
    exact ⟨Equiv.swap 0 1 f, k, x, by rw [← he]; rfl, hx, rfl⟩
  · rintro ⟨f, k, x, he, hx, rfl⟩
    refine ⟨twoTriangles.faceMap (Equiv.swap 0 1 f) x, ⟨Equiv.swap 0 1 f, k, x, ?_, hx, rfl⟩, ?_⟩
    · have h : twoSwapLabel (twoSide (Equiv.swap 0 1 f) k) = twoSwapLabel e := by
        rw [← he]
        change (Equiv.swap 0 1 (Equiv.swap 0 1 f), k) = (f, k)
        rw [Equiv.swap_apply_self]
      exact twoSwapLabel.injective h
    · rw [twoSwap_faceMap, Equiv.swap_apply_self]

/-- A point of an edge of the triangle `f` has index `f`. -/
theorem twoIndex_of_mem_edgeSet {f : Fin 2} {k : Fin 3} {s : IdealRealization twoSide}
    (hs : s ∈ twoTriangles.edgeSet (f, k)) : twoIndex s = f := by
  obtain ⟨g, l, x, he, -, rfl⟩ := hs
  rw [twoIndex_faceMap]
  exact congrArg Prod.fst he

/-! ### The mirror image of the triangle -/

/-- The ideal triangle triangulated by its mirror image: the single face is parametrised through
the reflection which exchanges the vertices `0` and `1`, and its sides `0, 1, 2` are the edges
`0, 2, 1` of the tautological triangulation. -/
noncomputable def triangleMirror : IdealTriangulation idealTriangle Unit (Fin 3) :=
  (triangle.relabel (Equiv.swap 1 2)).congr mirror

/-- The face map of the mirror triangulation is the reflection. -/
@[simp]
theorem triangleMirror_faceMap (x : idealTriangle) : triangleMirror.faceMap () x = mirror x :=
  rfl

/-- The side labelling of the mirror triangulation. -/
@[simp]
theorem triangleMirror_side (k : Fin 3) : triangleMirror.side () k = Equiv.swap 1 2 k :=
  rfl

/-- The mirror triangulation has the same edges as the tautological one, as subsets of the
triangle. -/
theorem triangleMirror_edgeSet (e : Fin 3) : triangleMirror.edgeSet e = triangle.edgeSet e := by
  have key : ∀ e : Fin 3, triangleMirror.edgeSet (Equiv.swap 1 2 e) = mirror '' triangle.edgeSet e :=
    fun e => by
      change ((triangle.relabel (Equiv.swap 1 2)).congr mirror).edgeSet _ = _
      rw [congr_edgeSet, relabel_edgeSet]
  have himg : ∀ j : Fin 3, mirror '' {x : idealTriangle | (x : Fin 3 → ℝ) j = 0}
      = {x : idealTriangle | (x : Fin 3 → ℝ) (Equiv.swap 0 1 j) = 0} := by
    intro j
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change (mirror y : Fin 3 → ℝ) (Equiv.swap 0 1 j) = 0
      rw [mirror_apply, Equiv.swap_apply_self]
      exact hy
    · intro hx
      refine ⟨mirror x, ?_, ?_⟩
      · change (mirror x : Fin 3 → ℝ) j = 0
        rw [mirror_apply]
        exact hx
      · ext i
        simp
  have h := key (Equiv.swap 1 2 e)
  rw [Equiv.swap_apply_self] at h
  rw [h, triangle_edgeSet_eq, triangle_edgeSet_eq, himg]
  fin_cases e <;> rfl

end IdealTriangulation

end Surface
