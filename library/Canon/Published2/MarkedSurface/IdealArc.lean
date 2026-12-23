/-
Ideal arcs of a surface with marked points, their isotopies and their homotopies.
-/
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Topology.Homotopy.Basic

/-!
# Ideal arcs

Let `S` be a surface, with or without boundary, and `M` a set of marked points of `S`.  An ideal
arc joins two marked points, possibly one and the same, and runs between them without meeting
itself or a marked point: it is an embedding of the open interval in `S \ M` whose two ends run
into marked points.  The ideal arcs that bound the triangles of an ideal triangulation are of two
kinds, arcs in the interior of the surface and segments of its boundary.

An arc is given by a path, a continuous map of the closed unit interval.

## Main definitions

* `Published2.MarkedSurface.IsIdealArc M γ`: the path `γ` is an ideal arc.
* `Published2.MarkedSurface.IsSmoothIdealArc I M γ`: the path `γ` is a smooth ideal arc.
* `Published2.MarkedSurface.IsInteriorArc I M γ`: the path `γ` is an interior ideal arc.
* `Published2.MarkedSurface.IsBoundarySegment I M γ`: the path `γ` is a boundary segment.
* `Published2.MarkedSurface.ArcIsotopic M γ δ`: the ideal arcs `γ` and `δ` are isotopic.
* `Published2.MarkedSurface.ArcHomotopic M γ δ`: the paths `γ` and `δ` are homotopic relative to
  the marked points.
-/

open Set Topology
open scoped Manifold ContDiff

namespace Published2.MarkedSurface

/-- The path `γ` is an **ideal arc** of the surface `S` with the set `M` of marked points: its two
ends are marked points, possibly one and the same, and its restriction to the open interval is an
embedding that takes no marked point as a value.

See more: costantino-le-stated-skein p.3
See more: costantino-le-stated-skein p.10
Convention: embeddings are topological; the smooth arcs are those of `Published2.MarkedSurface.IsSmoothIdealArc`. -/
structure IsIdealArc {S : Type*} [TopologicalSpace S] (M : Set S) (γ : C(unitInterval, S)) :
    Prop where
  /-- The path starts at a marked point. -/
  zero_mem : γ 0 ∈ M
  /-- The path ends at a marked point. -/
  one_mem : γ 1 ∈ M
  /-- Between its ends the path meets no marked point. -/
  notMem : ∀ t ∈ Ioo (0 : unitInterval) 1, γ t ∉ M
  /-- Between its ends the path is embedded. -/
  isEmbedding : IsEmbedding fun t : Ioo (0 : unitInterval) 1 => γ t

/-- The ideal arcs `γ` and `δ` of the surface `S` with the set `M` of marked points are
**isotopic**: a continuous family of ideal arcs leads from `γ` to `δ`.

See more: costantino-le-stated-skein p.10
See more: fkl-dimension-trace p.7 -/
def ArcIsotopic {S : Type*} [TopologicalSpace S] (M : Set S) (γ δ : C(unitInterval, S)) : Prop :=
  γ.HomotopicWith δ (IsIdealArc M)

/-- The paths `γ` and `δ` of the surface `S` with the set `M` of marked points are **homotopic
relative to the marked points**: a continuous family of paths with the same two ends leads from
`γ` to `δ`, and no path of the family meets a marked point between its ends.

See more: kashaev-quantization-teichmuller p.3
See more: fomin-shapiro-thurston-triangulated-surfaces p.29 -/
def ArcHomotopic {S : Type*} [TopologicalSpace S] (M : Set S) (γ δ : C(unitInterval, S)) : Prop :=
  γ.HomotopicWith δ fun c => c 0 = γ 0 ∧ c 1 = γ 1 ∧ ∀ t ∈ Ioo (0 : unitInterval) 1, c t ∉ M

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S] [ChartedSpace H S] (M : Set S)
  (γ : C(unitInterval, S))

/-- The path `γ` is a **smooth ideal arc** of the smooth surface `S` with the set `M` of marked
points: an ideal arc whose restriction to the open interval is a smooth embedding.

See more: costantino-le-stated-skein p.3
Convention: nothing is asked of the derivative at the two ends. -/
def IsSmoothIdealArc : Prop :=
  IsIdealArc M γ ∧ ContMDiffOn (𝓡∂ 1) I ∞ γ (Ioo 0 1) ∧
    ∀ t ∈ Ioo (0 : unitInterval) 1, Function.Injective (mfderiv (𝓡∂ 1) I γ t)

/-- The path `γ` is an **interior ideal arc** of the surface `S` with the set `M` of marked
points: an ideal arc which lies in the interior of `S`, its ends excepted.

See more: costantino-le-stated-skein p.17 -/
def IsInteriorArc : Prop :=
  IsIdealArc M γ ∧ ∀ t ∈ Ioo (0 : unitInterval) 1, γ t ∈ I.interior S

/-- The path `γ` is a **boundary segment** of the surface `S` with the set `M` of marked points:
an ideal arc which lies entirely on the boundary of `S`.

See more: msw-positivity-cluster-algebras p.10 -/
def IsBoundarySegment : Prop :=
  IsIdealArc M γ ∧ ∀ t, γ t ∈ I.boundary S

end Published2.MarkedSurface
