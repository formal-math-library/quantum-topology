/-
Curves on surfaces: simple closed curves, curves bounding a disc, contractible curves.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Homotopy.Contractible

/-!
# Simple closed curves

The notions of this file are stated for subsets of an arbitrary topological space `X`; the
intended ambient spaces are surfaces (with or without boundary or punctures), but also the
boundary torus of a knot exterior, a Heegaard surface inside a 3-manifold, or the plane of
a link projection.

Curves are unoriented and unparametrised: they are subsets.  A parametrised simple closed
curve is a continuous map `γ : C(Circle, X)` with `Topology.IsEmbedding γ`, for which no
new notion is needed.

## Main definitions

* `Surface.IsSimpleClosedCurve C`: `C` is the image of an embedding of the circle.
* `Surface.BoundsDisk C`: `C` is the boundary circle of an embedded closed disc.
* `Surface.IsContractibleCurve C`: `C` is a simple closed curve which is null-homotopic.

Multicurves are in `Canon.Surface.Multicurve`.
-/

open Topology

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-- A subset `C` of a topological space `X` is a *simple closed curve* if it is the image of a
topological embedding of the circle `Circle` (the unit circle of `ℂ`) into `X`.

The curve is the subset: it carries neither a parametrisation nor an orientation.

See more: charles-marche-multicurves p.10
Convention: a simple closed curve need not be essential, it may bound a disc or be null-homotopic; it is a subset, unoriented and unparametrised. -/
def IsSimpleClosedCurve (C : Set X) : Prop :=
  ∃ γ : Circle → X, IsEmbedding γ ∧ Set.range γ = C

/-- A subset `C` of `X` *bounds a disc* in `X` if there is a topological embedding of the closed
unit disc of `ℂ` into `X` that maps the unit circle onto `C`.  On a surface these are the trivial
circles.

See more: bullock-frohman-kania-bartoszynska-understanding p.8
Convention: stated for a subset of any topological space; the disc is a topologically embedded closed disc. -/
def BoundsDisk (C : Set X) : Prop :=
  ∃ f : Metric.closedBall (0 : ℂ) 1 → X, IsEmbedding f ∧ f '' {z | ‖(z : ℂ)‖ = 1} = C

/-- A subset `C` of `X` is a *contractible* simple closed curve if it is the image of an embedding
of the circle that is homotopic in `X` to a constant map.

Any two embeddings of the circle with the same image differ by a self-homeomorphism of the
circle, so whether the parametrisation is null-homotopic depends on `C` alone.

A curve that bounds an embedded disc (`Surface.BoundsDisk`) is contractible, in every space.
The converse, a theorem of Epstein for surfaces, is proved in the tests for the plane, the sphere,
the closed disc, the torus and the annuli; in a space of higher dimension it can fail.

The notion concerns simple closed curves only: the loops without crossings that are set aside
when multicurves and pants decompositions are formed.  Contractible arcs at marked points are
`Skein.MarkedSurface.IsContractibleArc`.

See more: fkl-dimension-trace p.6
See more: przytycki-sikora-skein-algebras-surfaces p.5
Convention: a trivial or contractible loop is taken in the homotopy form, a simple closed curve that is null-homotopic; on surfaces this is the same as bounding a disc, and it is stated for a subset of any topological space, with no smooth structure. -/
def IsContractibleCurve (C : Set X) : Prop :=
  ∃ γ : C(Circle, X), IsEmbedding γ ∧ Set.range γ = C ∧ γ.Nullhomotopic

end Surface
