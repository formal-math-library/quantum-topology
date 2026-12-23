import Canon.WKnot.ArrowSpace
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# Juxtaposition of arrow diagrams

The product of Bar-Natan and Dancso, *Finite type invariants of w-knotted objects I*,
Section 3.2: two arrow diagrams on a long line are multiplied by placing the second after
the first along the skeleton. This file defines the operation on diagrams, its bilinear
extension to formal combinations of diagrams, and the homogeneous parts of a formal
combination.
-/

namespace WKnot

namespace ArrowDiagram

/-- The juxtaposition of two arrow diagrams on a long line: the skeleton of the first
followed by the skeleton of the second, each with its arrows. In words, the word of the
first diagram is followed by the word of the second, whose arrows are numbered after those
of the first. The juxtaposition product `WKnot.ArrowSpace.mul` is induced by its bilinear
extension. -/
def juxtapose (D E : ArrowDiagram) : ArrowDiagram :=
  ofWord (D.word.map (Sum.map Sum.inl Sum.inl) ++ E.word.map (Sum.map Sum.inr Sum.inr))

end ArrowDiagram

namespace ArrowSpace

/-- The bilinear extension of juxtaposition to formal combinations of arrow diagrams. -/
noncomputable def freeMul :
    (ArrowDiagram →₀ ℚ) →ₗ[ℚ] (ArrowDiagram →₀ ℚ) →ₗ[ℚ] (ArrowDiagram →₀ ℚ) :=
  Finsupp.lsum ℚ fun D =>
    LinearMap.toSpanSingleton ℚ _ (Finsupp.lmapDomain ℚ ℚ (ArrowDiagram.juxtapose D))

/-- The part of degree `m` of a formal combination of arrow diagrams, read in the space of
arrow diagrams: the diagrams with `m` arrows keep their coefficients, the others are
dropped. -/
noncomputable def freeComponent (m : ℕ) : (ArrowDiagram →₀ ℚ) →ₗ[ℚ] degreePart m :=
  Finsupp.lsum ℚ fun D =>
    LinearMap.toSpanSingleton ℚ _
      (if h : D.degree = m then ⟨of D, Submodule.subset_span ⟨D, h, rfl⟩⟩ else 0)

end ArrowSpace

end WKnot
