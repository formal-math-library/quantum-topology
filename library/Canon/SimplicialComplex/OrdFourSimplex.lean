/-
Ordered 4-simplices of a complex with linearly ordered vertices.
-/
import Canon.SimplicialComplex.Ordered

/-!
# Ordered 4-simplices

The ordered 4-simplices of a complex on linearly ordered vertices are the increasing
quintuples of vertices that span a face; the face maps `∂ᵢ` omit the `i`-th vertex and give
ordered tetrahedra.  With the ordered triangles and tetrahedra of
`Canon.SimplicialComplex.Ordered` these are the simplices on which state sums of dimension
four are built.
-/

namespace PreAbstractSimplicialComplex

variable {V : Type*} [LinearOrder V]

/-- The ordered 4-simplices of a complex on linearly ordered vertices: the quintuples
`x₀ < x₁ < x₂ < x₃ < x₄` that span a face. -/
def OrdFourSimplex (K : PreAbstractSimplicialComplex V) : Type _ :=
  {p : V × V × V × V × V // p.1 < p.2.1 ∧ p.2.1 < p.2.2.1 ∧ p.2.2.1 < p.2.2.2.1 ∧
    p.2.2.2.1 < p.2.2.2.2 ∧ {p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2} ∈ K.faces}

variable {K : PreAbstractSimplicialComplex V}

namespace OrdFourSimplex

/-- The face `∂₀ (x₀, x₁, x₂, x₃, x₄) = (x₁, x₂, x₃, x₄)` of an ordered 4-simplex. -/
def face0 (ξ : K.OrdFourSimplex) : K.OrdTetrahedron :=
  ⟨(ξ.1.2.1, ξ.1.2.2.1, ξ.1.2.2.2.1, ξ.1.2.2.2.2), ξ.2.2.1, ξ.2.2.2.1, ξ.2.2.2.2.1,
    mem_faces_of_subset ξ.2.2.2.2.2 (by intro x; simp; tauto) ⟨ξ.1.2.1, by simp⟩⟩

/-- The face `∂₁ (x₀, x₁, x₂, x₃, x₄) = (x₀, x₂, x₃, x₄)` of an ordered 4-simplex. -/
def face1 (ξ : K.OrdFourSimplex) : K.OrdTetrahedron :=
  ⟨(ξ.1.1, ξ.1.2.2.1, ξ.1.2.2.2.1, ξ.1.2.2.2.2), ξ.2.1.trans ξ.2.2.1, ξ.2.2.2.1, ξ.2.2.2.2.1,
    mem_faces_of_subset ξ.2.2.2.2.2 (by intro x; simp; tauto) ⟨ξ.1.1, by simp⟩⟩

/-- The face `∂₂ (x₀, x₁, x₂, x₃, x₄) = (x₀, x₁, x₃, x₄)` of an ordered 4-simplex. -/
def face2 (ξ : K.OrdFourSimplex) : K.OrdTetrahedron :=
  ⟨(ξ.1.1, ξ.1.2.1, ξ.1.2.2.2.1, ξ.1.2.2.2.2), ξ.2.1, ξ.2.2.1.trans ξ.2.2.2.1, ξ.2.2.2.2.1,
    mem_faces_of_subset ξ.2.2.2.2.2 (by intro x; simp; tauto) ⟨ξ.1.1, by simp⟩⟩

/-- The face `∂₃ (x₀, x₁, x₂, x₃, x₄) = (x₀, x₁, x₂, x₄)` of an ordered 4-simplex. -/
def face3 (ξ : K.OrdFourSimplex) : K.OrdTetrahedron :=
  ⟨(ξ.1.1, ξ.1.2.1, ξ.1.2.2.1, ξ.1.2.2.2.2), ξ.2.1, ξ.2.2.1, ξ.2.2.2.1.trans ξ.2.2.2.2.1,
    mem_faces_of_subset ξ.2.2.2.2.2 (by intro x; simp; tauto) ⟨ξ.1.1, by simp⟩⟩

/-- The face `∂₄ (x₀, x₁, x₂, x₃, x₄) = (x₀, x₁, x₂, x₃)` of an ordered 4-simplex. -/
def face4 (ξ : K.OrdFourSimplex) : K.OrdTetrahedron :=
  ⟨(ξ.1.1, ξ.1.2.1, ξ.1.2.2.1, ξ.1.2.2.2.1), ξ.2.1, ξ.2.2.1, ξ.2.2.2.1,
    mem_faces_of_subset ξ.2.2.2.2.2 (by intro x; simp; tauto) ⟨ξ.1.1, by simp⟩⟩

/-- The ordering of an ordered 4-simplex as a function on `Fin 5`. -/
def toFun (ξ : K.OrdFourSimplex) : Fin 5 → V :=
  ![ξ.1.1, ξ.1.2.1, ξ.1.2.2.1, ξ.1.2.2.2.1, ξ.1.2.2.2.2]

end OrdFourSimplex

end PreAbstractSimplicialComplex
