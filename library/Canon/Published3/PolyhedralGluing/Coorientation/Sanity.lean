/-
Tests for the transverse orientations of surfaces in gluings of polyhedra.
-/
import Canon.Lemmas.Links3.PolyhedralGluing.IntersectionNumber
import Canon.Lemmas.Links3.PolyhedralGluing.OneCrossing
import Canon.Published3.PolyhedralGluing.Coorientation

/-!
# Tests for the transverse orientations of surfaces

* The meridian disc of the solid torus has a transverse orientation, and an edge that goes once
  around the solid torus has the intersection number `1` with it.
* The projective plane in the lens space `L(2, 1)` has no transverse orientation.
* The links of the vertices are oriented transversely by the directions away from the vertices.
  Every edge goes as often in this direction as against it.
* The intersection number changes its sign with the direction of the edge.
-/

namespace Published3.CoorientationSanity

open PolyhedralGluing Surface

variable {D : Type*} [Finite D] {G : PolyhedralGluing D}

/-- Every surface with a transverse orientation has the opposite one. -/
def opposite {S : G.Surface} (o : S.Coorientation) : S.Coorientation where
  sign p := -o.sign p
  sign_flip p := congrArg _ (o.sign_flip p)
  sign_glue p h := congrArg _ (o.sign_glue p h)
  sign_arc p := congrArg _ (o.sign_arc p)

/-- The intersection number with the opposite transverse orientation. -/
theorem signedCount_opposite {S : G.Surface} (o : S.Coorientation) (d : D) :
    (opposite o).signedCount d = -o.signedCount d := by
  simp [Coorientation.signedCount, opposite]

/-- The intersection number changes its sign with the direction of the edge. -/
theorem signedCount_flip {S : G.Surface} (o : S.Coorientation) (d : D) :
    o.signedCount (G.flip d) = -o.signedCount d :=
  o.signedCount_flip d

/-- The direction away from the vertices. -/
def awayFromVertices (G : PolyhedralGluing D) : G.vertexLink.Coorientation where
  sign p := if p.2.1 = 0 then 1 else -1
  sign_flip := by
    rintro ⟨d, i⟩
    fin_cases i <;> rfl
  sign_glue := by
    rintro ⟨d, i⟩ _
    fin_cases i <;> rfl
  sign_arc := by
    rintro ⟨d, i⟩
    fin_cases i <;> rfl

/-- Every edge goes once away from a vertex and once towards a vertex. -/
theorem signedCount_awayFromVertices (d : D) : (awayFromVertices G).signedCount d = 0 :=
  rfl

/-- The upward direction of the meridian disc. -/
def upward : meridianDisc.Coorientation where
  sign p := if p.1 = 3 then 1 else -1
  sign_flip := by decide
  sign_glue := by decide
  sign_arc := by decide

/-- The vertical edge goes once upward through the meridian disc. -/
theorem signedCount_upward : upward.signedCount 3 = 1 ∧ upward.signedCount 5 = -1 ∧
    upward.signedCount 0 = 0 := by
  decide

/-- The projective plane in the lens space `L(2, 1)` has no transverse orientation. -/
theorem isEmpty_projectivePlane : IsEmpty projectivePlane.Coorientation := by
  refine ⟨fun o => ?_⟩
  have h1 : o.sign ⟨(1, false), (0 : Fin 1)⟩ = -o.sign ⟨(1, true), (0 : Fin 1)⟩ :=
    o.sign_flip ⟨(1, true), (0 : Fin 1)⟩
  have h2 : o.sign ⟨(1, false), (0 : Fin 1)⟩ = -o.sign ⟨(0, true), (0 : Fin 1)⟩ :=
    o.sign_glue ⟨(0, true), (0 : Fin 1)⟩ (by decide)
  have h3 : o.sign ⟨(1, true), (0 : Fin 1)⟩ = -o.sign ⟨(0, true), (0 : Fin 1)⟩ :=
    o.sign_arc ⟨(0, true), (0 : Fin 1)⟩
  rw [h1, h3, neg_neg] at h2
  exact units_ne_neg_self _ h2

end Published3.CoorientationSanity
