/-
Surfaces attached to a subset of a 4-manifold along their boundaries.
-/
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Attached surfaces

The discs of a Casson tower, a grope or a Whitney tower are attached to what has been built before:
their boundary circles lie on it, and their interiors are disjoint from it.

## Main definition

* `Published3.IsAttachedTo I f X`: the surfaces `f i` are attached to `X` along their boundaries.
-/

namespace Published3

/-- The surfaces given by the maps `f i` are **attached** to the subset `X` along their boundaries:
their boundary points go to points of `X`, and their interior points do not.

Original citation: Freedman, Quinn, Topology of 4-manifolds.
See more: standard notion (Schneiderman, Introduction to Whitney towers, arXiv:2012.01475, Sections 1.3, 1.7)
Convention: the surfaces may be immersed and may meet one another; stated for maps of any manifolds with boundary, meant for discs in a 4-manifold. -/
def IsAttachedTo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {ι : Type*} {A : ι → Type*}
    [∀ i, TopologicalSpace (A i)] [∀ i, ChartedSpace H (A i)] {M : Type*}
    (f : ∀ i, A i → M) (X : Set M) : Prop :=
  ∀ i a, f i a ∈ X ↔ I.IsBoundaryPoint a

end Published3
