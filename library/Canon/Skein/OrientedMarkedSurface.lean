/-
Marked surfaces of Fock and Goncharov, with the marked points up to isotopy.
-/
import Canon.Skein.AmbientIsotopyB
import Canon.Skein.ConnectedMarkedSurface

/-!
# Marked surfaces, with the marked points up to isotopy

A marked surface of Fock and Goncharov is a compact connected oriented surface together with a
finite set of points on its boundary, and only the isotopy class of this set counts.  The
structure `Skein.ConnectedMarkedSurface F B` keeps a chosen set `B`; here the surface is compact and
the chosen sets that differ by an isotopy of the surface are identified.

## Main definitions

* `OrientedMarkedSurface F`: a structure of marked surface on the surface `F`.
* `OrientedMarkedSurface.markedPoints F`: the finite sets of boundary points of `F` up to
  isotopy.
* `OrientedMarkedSurface.ofRepresentative`: the marked surface of a chosen set of marked points.
-/

open scoped Manifold ContDiff

universe u

variable (F : Type u) [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

namespace OrientedMarkedSurface

/-- Two finite sets of boundary points are equivalent when an isotopy of the surface carries one
onto the other. -/
def markedPointsSetoid : Setoid {B : Set F // B.Finite ∧ B ⊆ (𝓡∂ 2).boundary F} where
  r B B' := Skein.AmbientIsotopic (𝓡∂ 2) B.1 B'.1
  iseqv := ⟨fun B => .refl B.1, Skein.AmbientIsotopic.symm, Skein.AmbientIsotopic.trans⟩

/-- The finite sets of points of the boundary of `F`, up to isotopy of `F`. -/
abbrev markedPoints : Type u :=
  Quotient (markedPointsSetoid F)

end OrientedMarkedSurface

/-- A **marked surface** `Ŝ` of Fock and Goncharov on the surface `F`: the surface `F` is compact,
connected and oriented, so that it is a closed oriented surface with finitely many open discs
removed, and finitely many points of its boundary are marked, where the set of marked points is
given up to isotopy of `F` only.  The set of marked points may be empty.

See more: fock-goncharov-moduli-local-systems p.7
See more: fock-goncharov-moduli-local-systems p.7
Convention: the isotopies of the marked points are the smooth isotopies of the surface, which preserve the boundary; by isotopy extension these are the same as motions of the points in the boundary. -/
structure OrientedMarkedSurface [T2Space F] [SecondCountableTopology F]
    [IsManifold (𝓡∂ 2) ∞ F] : Type u where
  /-- The orientation of the surface. -/
  orientation : Manifold.Orientation (𝓡∂ 2) F
  /-- The marked points, up to isotopy. -/
  marked : OrientedMarkedSurface.markedPoints F
  /-- The surface is connected. -/
  connected : ConnectedSpace F
  /-- The surface is compact. -/
  compact : CompactSpace F

namespace OrientedMarkedSurface

variable {F} [T2Space F] [SecondCountableTopology F] [IsManifold (𝓡∂ 2) ∞ F]

/-- The marked surface given by a chosen set of marked points on a compact surface. -/
def ofRepresentative [CompactSpace F] {B : Set F} (S : Skein.ConnectedMarkedSurface F B) :
    OrientedMarkedSurface F where
  orientation := S.orientation
  marked := Quotient.mk _ ⟨B, S.finite, S.subset_boundary⟩
  connected := S.connected
  compact := inferInstance

end OrientedMarkedSurface
