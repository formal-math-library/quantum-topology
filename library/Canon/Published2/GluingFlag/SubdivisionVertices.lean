/-
The vertices of the barycentric subdivision are the simplices of the gluing.
-/
import Canon.Lemmas.Links2.GluingFlag.SubdivisionVertices

/-!
# Vertices of the barycentric subdivision of a gluing

* `Published2.GluingFlag.subdivisionVertexEquiv`: the bijection from the simplices of a gluing of
  tetrahedra, sorted by dimension, to the vertices of its barycentric subdivision.
-/

noncomputable section

namespace Published2.GluingFlag

/-- The bijection from the simplices of a gluing of tetrahedra, a simplex of dimension `j` being a
cell of flags of dimension `j`, to the vertices of the barycentric subdivision.  It takes the
simplex of dimension `j` of a flag to the vertex `j` of the small tetrahedron of the flag, which is
the barycentre of that simplex.

See more: rst-traversing-three-manifold p.14 -/
def subdivisionVertexEquiv {τ : Type*} (g : TetrahedralGluing τ) :
    (Σ j : Fin 4, Cell g {j}ᶜ) ≃ (barycentricSubdivision g).idealVertices :=
  Equiv.ofBijective
    (fun c => c.2.lift (fun F => ⟨(barycentricSubdivision g).vertex F c.1, (F, c.1), rfl⟩)
      fun _ _ h => Subtype.ext (subdivision_vertex_eq_iff.2 (congrArg _ (Quotient.sound h))))
    ⟨by
      rintro ⟨j, c⟩ ⟨j', c'⟩ h
      obtain ⟨F, rfl⟩ := c.exists_mk
      obtain ⟨F', rfl⟩ := c'.exists_mk
      exact subdivision_vertex_eq_iff.1 (congrArg Subtype.val h),
    fun ⟨_, ⟨F, j⟩, h⟩ => ⟨⟨j, Cell.mk g _ F⟩, Subtype.ext h⟩⟩

end Published2.GluingFlag
