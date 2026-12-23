import Canon.Published2.IdealGluing

/-!
# Tests for surfaces glued from ideal triangles

* The faces are the triangles that are glued.
* Every ideal triangulation of a surface is carried by its homeomorphism from a glued surface.
* The boundary edges are the free sides. When every side is glued to another one, there are none:
  two triangles glued along their three sides form a surface without boundary, the once-punctured
  torus, whereas all sides of a single triangle are free.
-/

namespace Published2.IdealGluing.Sanity

open Surface

variable {F E : Type} [Finite F] {side : F → Fin 3 → E} {hsurj : ∀ e, ∃ f k, side f k = e}
  {hle : ∀ p q r : F × Fin 3, side p.1 p.2 = side q.1 q.2 → side q.1 q.2 = side r.1 r.2 →
    p = q ∨ q = r ∨ p = r}

/-- The faces of the triangulation are the triangles that are glued. -/
theorem faceMap_triangulation (f : F) (x : idealTriangle) :
    (triangulation side hsurj hle).faceMap f x = IdealRealization.mk side f x :=
  rfl

/-- The side `k` of the triangle `f` lies on the edge that is its label. -/
theorem mk_mem_edgeSet {f : F} {k : Fin 3} {x : idealTriangle} (hx : (x : Fin 3 → ℝ) (k + 2) = 0) :
    IdealRealization.mk side f x ∈ (triangulation side hsurj hle).edgeSet (side f k) :=
  ⟨f, k, x, rfl, hx, rfl⟩

/-- Every ideal triangulation of a surface is carried by its homeomorphism from a glued surface. -/
theorem faceMap_eq {S : Type} [TopologicalSpace S] (T : IdealTriangulation S F E) (f : F)
    (x : idealTriangle) : T.faceMap f x =
      T.toHomeomorph ((triangulation T.side T.side_surjective T.side_le_two).faceMap f x) :=
  rfl

/-- **Closed up surfaces.** If every side is glued to another side, there is no boundary edge. -/
theorem not_isBoundaryEdge (h : ∀ p : F × Fin 3, ∃ q ≠ p, side q.1 q.2 = side p.1 p.2) (e : E) :
    ¬ (triangulation side hsurj hle).IsBoundaryEdge e := by
  rintro ⟨p, rfl, hp⟩
  obtain ⟨q, hq, hqp⟩ := h p
  exact hq (hp q hqp)

/-- Two triangles that are glued along their three sides have no boundary edge. -/
theorem not_isBoundaryEdge_torus (e : Fin 3) :
    ¬ (triangulation (fun (_ : Fin 2) k => k) (by decide) (by decide)).IsBoundaryEdge e :=
  not_isBoundaryEdge (by decide) e

/-- The three sides of a single triangle are boundary edges. -/
theorem isBoundaryEdge_triangle (e : Fin 3) :
    (triangulation (fun (_ : Fin 1) k => k) (by decide) (by decide)).IsBoundaryEdge e :=
  ⟨(0, e), rfl, fun _ h => Prod.ext (Subsingleton.elim _ _) h⟩

end Published2.IdealGluing.Sanity
