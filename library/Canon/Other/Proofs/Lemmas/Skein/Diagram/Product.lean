import Canon.Other.Proofs.Lemmas.Skein.EmbeddedProjection

/-!
# The flat lift of a diagram is the product of its components

The components of a simple diagram are disjoint, so the class of its flat lift in the skein algebra
is the product of the classes of the components, in any order of heights.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.SimpleDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F]

/-- The class of the flat lift of a simple diagram is the product of the classes of its
components. -/
theorem mk_flatLift_eq_prod (o : ManifoldOrientation I F) (R : Type*) [CommRing R] (A : Rˣ)
    (D : SimpleDiagram I F) :
    SkeinAlgebra.mk o R A D.flatLift =
      (List.ofFn fun i => SkeinAlgebra.mk o R A (D.component i).flatLift).prod :=
  SkeinAlgebra.mk_eq_prod_of_isVerticallyFramed o R A (L := D.flatLift)
    (fun _ _ => ⟨1, one_pos, rfl⟩) D.component (fun _ _ => rfl) D.disjoint

end Canon.SimpleDiagram
