/-
Smooth triangulations of a closed surface whose vertices are the punctures.
-/
import Canon.Lemmas.Surface.PuncturedTriangulation
import Canon.Published2.ManifoldOrientation.Induced
import Canon.Surface.IdealTriangulation.Smooth

/-!
# Smooth triangulations of a punctured surface, on the closed surface

An ideal triangulation of a punctured surface can be given on the closed surface, as a triangulation
whose vertices are the punctures.  Without its vertices every closed triangle is an ideal triangle
of the punctured surface, with the same sides.  For a smooth oriented surface the triangles should
be smoothly embedded up to their sides, and their corners in counterclockwise order.

## Main definitions

* `Published2.PuncturedTriangulation.IsSmooth I o K`: the triangulation `K` of a closed surface with
  the orientation `o` is smooth off its vertices, and its triangles are positively oriented.
-/

open scoped Manifold ContDiff

namespace Published2.PuncturedTriangulation

universe u

variable {F E : Type*} {E' H : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [TopologicalSpace H] (I : ModelWithCorners ℝ E' H)
  {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace H Sbar] [IsManifold I ∞ Sbar]
  {P : Set Sbar}

/-- A triangulation `K` of a closed surface `S̄` with an orientation `o`, whose vertices are the
punctures `P`, is **smooth** when the ideal triangulation of the punctured surface `S̄ \ P` that it
gives is smooth for the orientation induced by `o`.

See more: bonahon-wong-quantum-traces p.4 -/
def IsSmooth (o : Manifold.Orientation I Sbar)
    (K : Surface.PuncturedIdealTriangulation Sbar P F E) : Prop :=
  Surface.IdealTriangulation.IsSmooth I
    (S := (⟨Pᶜ, K.isClosed_punctures.isOpen_compl⟩ : TopologicalSpace.Opens Sbar))
    (ManifoldOrientation.restrict o _) K.toIdealTriangulation

end Published2.PuncturedTriangulation
