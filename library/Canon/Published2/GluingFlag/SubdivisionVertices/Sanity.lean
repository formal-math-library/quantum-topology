import Canon.Lemmas.Links2.GluingFlag.SubdivisionSpace
import Canon.Published2.GluingFlag.SubdivisionVertices
import Canon.Topology.PiecewiseLinear.Pachner.Sanity

/-!
# Tests for the vertices of the barycentric subdivision of a gluing
-/

namespace Published2.GluingFlag.SubdivisionVerticesSanity

universe u

variable {τ : Type u} (g : TetrahedralGluing τ)

/-- The simplex of dimension `j` of a flag is the vertex `j` of the small tetrahedron. -/
theorem subdivisionVertexEquiv_mk (F : Flag τ) (j : Fin 4) :
    (subdivisionVertexEquiv g ⟨j, Cell.mk g _ F⟩ : (barycentricSubdivision g).space) =
      (barycentricSubdivision g).vertex F j := rfl

/-- The four vertices of a small tetrahedron are different, also where a large tetrahedron has
vertices that are glued together. -/
theorem vertex_injective (F : Flag τ) :
    Function.Injective ((barycentricSubdivision g).vertex F) := fun _ _ h =>
  congrArg Sigma.fst (subdivision_vertex_eq_iff.1 h)

/-- Small tetrahedra have the same barycentre of a tetrahedron when they lie in the same large
tetrahedron. -/
theorem vertex_three (F F' : Flag τ) :
    (barycentricSubdivision g).vertex F 3 = (barycentricSubdivision g).vertex F' 3 ↔
      F.1 = F'.1 := by
  rw [subdivision_vertex_eq_iff, tetrahedron_eq_iff]
  exact sigma_mk_injective.eq_iff

/-- In the triangulation of the figure-eight knot complement there is one simplex of dimension
zero, and its place is the vertex. -/
theorem figureEight_zero (c : Cell TetrahedralGluing.Sanity.figureEightGluing {0}ᶜ) (t : Fin 2)
    (a : Fin 4) :
    subdivisionHomeo _ (subdivisionVertexEquiv TetrahedralGluing.Sanity.figureEightGluing ⟨0, c⟩) =
      TetrahedralGluing.Sanity.figureEightGluing.vertex t a := by
  obtain ⟨F, rfl⟩ := c.exists_mk
  exact (subdivisionHomeo_vertex_zero F).trans
    (TetrahedralGluing.Sanity.figureEightGluing_vertex_eq _ _ _ _)

end Published2.GluingFlag.SubdivisionVerticesSanity
