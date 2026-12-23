/-
Annuli between curves and primitive diagrams.
-/
import Canon.Surface.Multicurve
import Mathlib.Topology.UnitInterval

/-!
# Primitive diagrams

A simple diagram (a multicurve, `Surface.IsMulticurve`) on a surface is *primitive* if no two of
its curves are parallel, that is, no two of them cobound an annulus in the surface.  Every simple
diagram consists of parallel copies of the curves of a primitive one, which is why bases of skein
algebras are indexed by primitive diagrams with a multiplicity or a colour on every curve.

As in `Canon.Surface.Curve` and `Canon.Surface.Multicurve`, the notions are stated for subsets
of an arbitrary topological space.

## Main definitions

* `Surface.CoboundAnnulus S S'`: the two curves `S` and `S'` are the boundary circles of an
  embedded closed annulus.
* `Surface.IsPrimitiveDiagram C`: `C` is a multicurve no two curves of which cobound an annulus.
-/

open Topology

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-- Two subsets `S` and `S'` of a topological space `X` *cobound an annulus* in `X` if there is a
topological embedding of the closed annulus `Circle × [0, 1]` into `X` that maps the boundary
circle at height `0` onto `S` and the boundary circle at height `1` onto `S'`.

Both sets are then simple closed curves, and they are disjoint.

See more: abdiel-frohman-frobenius p.3 -/
def CoboundAnnulus (S S' : Set X) : Prop :=
  ∃ f : Circle × unitInterval → X, IsEmbedding f ∧
    f '' {p | p.2 = 0} = S ∧ f '' {p | p.2 = 1} = S'

/-- A subset `C` of `X` is a *primitive diagram* if it is a multicurve (a finite union of pairwise
disjoint simple closed curves, none of them bounding a disc; the empty set is allowed) and no two
simple closed curves contained in `C` cobound an annulus in `X`.

The simple closed curves contained in a multicurve are its components, so the condition says
that no two curves of the diagram are parallel.

See more: abdiel-frohman-frobenius p.3 -/
def IsPrimitiveDiagram (C : Set X) : Prop :=
  IsMulticurve C ∧
    ∀ S S' : Set X, S ⊆ C → S' ⊆ C → IsSimpleClosedCurve S → IsSimpleClosedCurve S' →
      ¬ CoboundAnnulus S S'

end Surface
