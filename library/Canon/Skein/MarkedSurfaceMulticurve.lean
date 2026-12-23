import Canon.Skein.MarkedSurfaceCurve

/-!
# Multicurves in a marked surface

A multicurve in a marked surface `(Σ, M)` is a finite collection of curves in `(Σ, M)`, without
any order and with repetitions allowed. Here it is given as a family of curves indexed by a
finite type.

## Main definition

* `Skein.MarkedSurface.IsMulticurve S J x`: the family `x i : C i → F`, indexed by a finite type,
  is a multicurve in the marked surface `S` on `(F, B)`.
-/

open scoped Manifold ContDiff

namespace Skein.MarkedSurface

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {B : Set F}

/-- A **multicurve** in the marked surface `(F, B)`: a family of curves `x i : C i → F` in
`(F, B)` indexed by a finite type `ι`. The index type carries no order and the same curve may
occur at several indices, so a multicurve is a finite unordered collection of curves in which
repetitions are allowed; the curves may cross themselves and each other.

Each source `C i` is a compact connected one-dimensional manifold over its own model `J i`, so
that arcs and loops may occur together. The empty family is a multicurve, and a single curve is
the multicurve with that curve as its only member.

See more: muller-skein-cluster-marked-surfaces p.8
See more: muller-skein-cluster-marked-surfaces p.8
Convention: the marked surface is a `Skein.MarkedSurface`, which need not be compact or connected; the source asks for a compact surface. The condition does not depend on the orientation of the surface. -/
def IsMulticurve (S : MarkedSurface F B) {ι : Type*} [Finite ι] {E H : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, TopologicalSpace (H i)]
    (J : ∀ i, ModelWithCorners ℝ (E i) (H i)) {C : ι → Type*} [∀ i, TopologicalSpace (C i)]
    [∀ i, T2Space (C i)] [∀ i, CompactSpace (C i)] [∀ i, ConnectedSpace (C i)]
    [∀ i, ChartedSpace (H i) (C i)] [∀ i, IsManifold (J i) ∞ (C i)] (x : ∀ i, C i → F) : Prop :=
  ∀ i, S.IsCurve (J i) (x i)

end Skein.MarkedSurface
