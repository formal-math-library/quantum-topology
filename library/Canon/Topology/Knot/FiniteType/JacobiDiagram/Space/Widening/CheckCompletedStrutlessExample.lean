import Canon.Topology.Knot.FiniteType.JacobiDiagram.Space.Sanity
import Canon.Topology.Knot.FiniteType.JacobiDiagram.Space

namespace JacobiSpace

/-- The class of the `Y` diagram on the line with two labelled legs lies in the degree-`2` part
of `A_f(X ∪ Y)`: the diagram has degree `2`.
Catalogue: qt-def-space-of-jacobi-diagrams-modulo-stu-ihx-antisymmetry. -/
theorem mk_yDiagram_mem_gradedPart :
    (Submodule.Quotient.mk (Finsupp.single JacobiDiagram.Sanity.yDiagram (1 : ℚ)) :
      JacobiSpace ℚ (.twist 1) Bool) ∈ JacobiSpace.gradedPart ℚ (.twist 1) Bool 2 :=
  Submodule.subset_span ⟨_, JacobiDiagram.Sanity.yDiagram_degree, rfl⟩

end JacobiSpace
