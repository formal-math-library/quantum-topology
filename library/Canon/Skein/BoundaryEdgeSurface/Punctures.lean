/-
Punctures of a marked surface with boundary edges: the components of the boundary with the
boundary edges removed, sorted into inner and boundary punctures, and the boundary components
that carry a boundary edge.
-/
import Canon.Skein.BoundaryEdgeSurface
import Mathlib.Analysis.Complex.Circle

/-!
# Punctures of a marked surface

Let `(S, A)` be a marked surface: a compact oriented surface `S` with a finite set `A` of
pairwise disjoint closed arcs in its boundary, the boundary edges.  Removing all the boundary
edges from the boundary `∂S` leaves a set whose connected components are the punctures of the
marked surface.  A puncture that is homeomorphic to a circle is an inner puncture; a puncture
that is homeomorphic to an open interval is a boundary puncture.  The components of `∂S` that
meet a boundary edge form a further set attached to the marked surface.

## Main definitions

* `Skein.BoundaryEdgeSurface.punctureSets`: the four sets of subsets of the surface that the
  boundary edges single out, as one quadruple.  Its members are
  * `Skein.BoundaryEdgeSurface.punctureSets.all`: the set of punctures of a marked surface;
  * `Skein.BoundaryEdgeSurface.punctureSets.inner`: the set of its inner punctures;
  * `Skein.BoundaryEdgeSurface.punctureSets.boundary`: the set of its boundary punctures;
  * `Skein.BoundaryEdgeSurface.punctureSets.markedComponents`: the set of the components of the
    boundary that meet a boundary edge.
-/

open scoped Manifold ContDiff

namespace Skein.BoundaryEdgeSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {A : Set (Set S)}

/-- The boundary of the surface with all the boundary edges removed. -/
def punctureSets.edgeComplement (M : BoundaryEdgeSurface S A) : Set S :=
  (𝓡∂ 2).boundary S \ ⋃ a : A, Set.range (M.param a)

/-- The set of punctures of a marked surface `(S, A)`: the connected components of the boundary
of `S` with all the boundary edges removed.  A puncture is a subset of `S`. -/
def punctureSets.all (M : BoundaryEdgeSurface S A) : Set (Set S) :=
  {P | ∃ x ∈ punctureSets.edgeComplement M,
    P = connectedComponentIn (punctureSets.edgeComplement M) x}

/-- The set of inner punctures of a marked surface `(S, A)`: the punctures that are homeomorphic
to a circle. -/
def punctureSets.inner (M : BoundaryEdgeSurface S A) : Set (Set S) :=
  {P | P ∈ punctureSets.all M ∧ Nonempty (↥P ≃ₜ Circle)}

/-- The set of boundary punctures of a marked surface `(S, A)`: the punctures that are
homeomorphic to an open interval of the real line. -/
def punctureSets.boundary (M : BoundaryEdgeSurface S A) : Set (Set S) :=
  {P | P ∈ punctureSets.all M ∧ Nonempty (↥P ≃ₜ Set.Ioo (0 : ℝ) 1)}

/-- The set of the boundary components of a marked surface `(S, A)` that meet a boundary edge:
the connected components of the boundary of `S` that contain a point of a boundary edge. -/
def punctureSets.markedComponents (M : BoundaryEdgeSurface S A) : Set (Set S) :=
  {C | ∃ x ∈ (𝓡∂ 2).boundary S, C = connectedComponentIn ((𝓡∂ 2).boundary S) x ∧
    ∃ (a : A) (t : unitInterval), M.param a t ∈ C}

/-- The **punctures** of a marked surface `(S, A)` with their two sorts, as a quadruple of sets
of subsets of `S`:

* the set of all punctures, the connected components of the boundary of `S` with all the
  boundary edges removed;
* the set `P̊` of the **inner punctures**, the punctures that are homeomorphic to a circle;
* the set `P^∂` of the **boundary punctures**, the punctures that are homeomorphic to an open
  interval;
* the set `Γ^∂` of the connected components of the boundary of `S` that meet a boundary edge.

See more: karuo-korinman-semi-weight p.6
See more: karuo-korinman-semi-weight p.46
See more: korinman-stated-skein-survey p.3 -/
def punctureSets (M : BoundaryEdgeSurface S A) :
    Set (Set S) × Set (Set S) × Set (Set S) × Set (Set S) :=
  (punctureSets.all M, punctureSets.inner M, punctureSets.boundary M,
    punctureSets.markedComponents M)

end Skein.BoundaryEdgeSurface
