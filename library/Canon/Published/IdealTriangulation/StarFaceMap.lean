/-
The characteristic maps of the faces after subdividing a face from an interior point.
-/
import Canon.Lemmas.Surface.IdealTriangulation

/-!
# The faces of the star subdivision

A face of a triangulated surface is cut into three triangles by joining a point in its interior
to its three corners.

* `Published.IdealTriangulation.coneMap`: the affine map of the triangle onto the triangle spanned
  by a side and an interior point.
* `Published.IdealTriangulation.starFaceMap`: the characteristic maps of the faces after the
  subdivision.
* `Published.IdealTriangulation.starSide`: the edges on which the sides of these faces lie.
-/

noncomputable section

namespace Published.IdealTriangulation

open Surface

/-- A convex combination of two vertices of the triangle and an interior point lies in the ideal
triangle when it is not one of the three points. -/
theorem combination_mem {x y : Fin 3 → ℝ} (hx : x ∈ idealTriangle) (hx' : ∀ i, 0 < x i)
    (hy : y ∈ idealTriangle) {a b : Fin 3} (hab : a ≠ b) :
    y 0 • Pi.single a 1 + y 1 • Pi.single b 1 + y 2 • x ∈ idealTriangle := by
  obtain ⟨h0, h1, h2, hs, l0, l1, -⟩ := idealTriangle_facts ⟨y, hy⟩
  have hxs := idealTriangle_sum_three hx
  simp only at h0 h1 h2 hs l0 l1
  have p i := mul_nonneg h2 (hx' i).le
  have q0 i := mul_pos (sub_pos.2 l0) (sub_pos.2 (idealTriangle_lt_one hx i))
  have q1 i := mul_pos (sub_pos.2 l1) (sub_pos.2 (idealTriangle_lt_one hx i))
  have r0 i := mul_nonneg h0 (hx' i).le
  have r1 i := mul_nonneg h1 (hx' i).le
  rw [mem_idealTriangle_iff]
  refine ⟨fun i => ?_, ?_, fun i => ne_of_lt ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    have := p i
    split_ifs <;> linarith
  · have : y 2 * x 0 + y 2 * x 1 + y 2 * x 2 = y 2 := by linear_combination y 2 * hxs
    fin_cases a <;> fin_cases b <;> simp <;> linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    have := p i
    have := q0 i
    have := q1 i
    have := r0 i
    have := r1 i
    split_ifs with ha hb hb
    · exact absurd (ha.symm.trans hb) hab
    · nlinarith
    · nlinarith
    · nlinarith

/-- The points in the interior of the ideal triangle: all three barycentric coordinates are
positive. -/
abbrev InteriorPoint : Type :=
  {x : idealTriangle // ∀ i, 0 < x.1 i}

/-- The affine map of the ideal triangle that sends its vertices `0`, `1`, `2` to the vertex `k`,
the vertex `k + 1` and the interior point `x`. -/
def coneMap (x : InteriorPoint) (k : Fin 3) (y : idealTriangle) : idealTriangle :=
  ⟨y.1 0 • Pi.single k 1 + y.1 1 • Pi.single (k + 1) 1 + y.1 2 • x.1.1,
    combination_mem x.1.2 x.2 y.2 (by revert k; decide)⟩

variable {S F E : Type*} [TopologicalSpace S]

/-- The *characteristic maps of the star subdivision* of a triangulated surface at an interior point
of a face. The point with barycentric coordinates `x`, all positive, in the face `f` of the
triangulation `T` is the new vertex; joining it to the three corners of `f` cuts `f` into three
triangles, and every other face stays as it is.

The new faces are indexed by the sides of `f`. The vertices `0` and `1` of the new face `k` are the
ends of the side `k` of `f`, in this order, and its vertex `2` is the new vertex.

See more: bonahon-wong-representations-III p.22
Convention: the triangles are taken without their vertices, so the new vertex is a missing point of the three new faces, and the new edges are straight in the barycentric coordinates of the subdivided face. -/
def starFaceMap (T : Surface.IdealTriangulation S F E) (f : F) (x : InteriorPoint) :
    {g // g ≠ f} ⊕ Fin 3 → idealTriangle → S
  | .inl g, y => T.faceMap g y
  | .inr k, y => T.faceMap f (coneMap x k y)

/-- The edges on which the sides of the faces of the star subdivision at the face `f` lie, for a
triangulation whose side `i` of the face `g` lies on the edge `side g i`. The old edges remain, and
there are three new ones. The new edge `j` joins the new vertex to the corner of `f` opposite to the
side `j` of `f`, so that it is a side of the two new faces other than `j`. -/
def starSide (side : F → Fin 3 → E) (f : F) : {g // g ≠ f} ⊕ Fin 3 → Fin 3 → E ⊕ Fin 3
  | .inl g, i => .inl (side g i)
  | .inr k, i => if i = 0 then .inl (side f k) else .inr (k - i)

end Published.IdealTriangulation
