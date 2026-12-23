/-
The punctured surface of a marked surface, and unpunctured marked surfaces.
-/
import Canon.Published2.ManifoldOrientation.Induced
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# The punctured surface of a marked surface

A marked surface `(S, M)` is an oriented surface `S`, with or without boundary, with a finite set
`M` of marked points.  Skein algebras with states and quantum traces live on the surface without its
marked points: an open subset of `S`, oriented as `S` is.  When `S` is compact and every component
of its boundary has a marked point, this is a punctured bordered surface.

## Main definitions

* `Published2.MarkedSurface.punctured M`: the surface without the marked points, an open subset.
* `Published2.MarkedSurface.puncturedOrientation o M`: its orientation.
* `Published2.MarkedSurface.IsUnpunctured I M`: all marked points lie on the boundary.
-/

noncomputable section

namespace Published2.MarkedSurface

/-- The **punctured surface** `S ∖ M` of the marked surface `(S, M)`: the open subset of `S` that
is left when the finitely many marked points are removed.  As an open subset it is again a surface,
oriented by `Published2.MarkedSurface.puncturedOrientation`.

See more: le-triangular p.5
See more: costantino-le-stated-skein p.10
Convention: points are removed from any surface, compact or not; a punctured bordered surface arises when the surface is compact and each component of its boundary has a marked point. -/
def punctured {S : Type*} [TopologicalSpace S] [T1Space S] (M : Finset S) :
    TopologicalSpace.Opens S :=
  ⟨(M : Set S)ᶜ, M.finite_toSet.isClosed.isOpen_compl⟩

universe u v

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {S : Type v} [TopologicalSpace S] [ChartedSpace H S]

/-- The orientation of the punctured surface `S ∖ M` of an oriented marked surface: the one that
the open subset inherits from the orientation `o` of `S`.

See more: le-triangular p.5
See more: costantino-le-stated-skein p.10 -/
def puncturedOrientation [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I 1 S]
    [T1Space S] (o : Manifold.Orientation I S) (M : Finset S) :
    Manifold.Orientation I (punctured M) :=
  ManifoldOrientation.restrict o (punctured M)

/-- The marked surface `(S, M)` is **unpunctured**: all of its marked points lie on the boundary
of `S`, so that none of them is a puncture.

See more: msw-bases-cluster-algebras p.4
See more: fomin-shapiro-thurston-triangulated-surfaces p.5 -/
def IsUnpunctured (I : ModelWithCorners ℝ E H) (M : Finset S) : Prop :=
  ∀ p ∈ M, p ∈ I.boundary S

end Published2.MarkedSurface
