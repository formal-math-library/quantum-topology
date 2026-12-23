/-
The boundary elements of a boundary component with punctures in the stated skein algebra and in
the reduced stated skein algebra.
-/
import Canon.Skein.ReducedStated

/-!
# Boundary elements

Let `S` be an oriented surface with boundary, obtained from a marked surface by deleting its
marked points, so that a boundary component of the marked surface with `n` boundary punctures
becomes a cyclic chain of `n` boundary edges of `S`, consecutive edges meeting at a boundary
puncture.  Such a chain is recorded by the union `C` of its edges.

The boundary diagram of `C` consists of one corner arc at each of the `n` punctures, the regions
that the arcs cut off being disjoint.  Every edge carries two of the `2 n` ends: the boundary
being oriented by the orientation of `S`, the first of them belongs to the corner arc at the
puncture that the edge leaves and the second to the corner arc at the puncture where it arrives,
and in the height order `o⁺` the first is the lower one.  With the same state `ε` at all ends,
the class of this tangle is a boundary element of `C`.

## Main definitions

* `Skein.StatedTangle.IsBoundaryDiagram o C ε T`: the stated tangle `T` is the boundary diagram
  of `C` with the height order `o⁺` and the state `ε` at every end.
* `Skein.StatedSkein.IsBoundaryElement o R r C ε x`: `x` is the class of such a tangle in the
  stated skein algebra.
* `Skein.ReducedStatedSkein.IsBoundaryElement o R r C ε x`: `x` is its class in the reduced
  stated skein algebra.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-- The region of the half-plane without the origin that the standard curve cuts off around the
origin, the curve included: the points other than the origin with `4 x₀ ≤ 1 - x₁²`. -/
abbrev cornerSector : Set (EuclideanHalfSpace 2) :=
  {x | x ≠ 0 ∧ 4 * x.1 0 ≤ 1 - x.1 1 ^ 2}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The boundary edge that leaves the puncture of the chart `ψ`: the connected component of the
image of `(0, -1)` in the boundary of the surface. -/
abbrev leavingEdge (I : ModelWithCorners ℝ E H) (ψ : EuclideanHalfSpace 2 → S) : Set S :=
  connectedComponentIn (I.boundary S) (ψ ⟨!₂[0, -1], by simp⟩)

/-- The boundary edge that arrives at the puncture of the chart `ψ`: the connected component of
the image of `(0, 1)` in the boundary of the surface. -/
abbrev arrivingEdge (I : ModelWithCorners ℝ E H) (ψ : EuclideanHalfSpace 2 → S) : Set S :=
  connectedComponentIn (I.boundary S) (ψ ⟨!₂[0, 1], by simp⟩)

variable [IsManifold I ∞ S]

/-- The map `ψ` from the half-plane to the oriented surface `S` is an orientation-preserving
chart at a boundary puncture of `S`, the origin of the half-plane standing for the puncture.
Away from the origin it is smooth, its differential carries the standard orientation of the
half-plane to that of `S`, and it sends exactly the boundary points to the boundary; on the
standard half-disc without the origin it is a closed embedding.  Unlike
`Skein.IsOrientedCorner`, it does not ask the image of the standard curve to be a non-trivial
arc, so the puncture of a monogon has such a chart. -/
def IsPunctureChart (o : Manifold.Orientation I S) (ψ : EuclideanHalfSpace 2 → S) : Prop :=
  ContMDiffOn (𝓡∂ 2) I ∞ ψ {0}ᶜ ∧ (∀ x ≠ 0, halfPlaneOrientation.PreservesAt o ψ x) ∧
    Topology.IsClosedEmbedding ((standardHalfDisc \ {0}).domRestrict ψ) ∧
    ∀ x ≠ 0, (ψ x ∈ I.boundary S ↔ x.1 0 = 0)

/-- The stated tangle `T` of the oriented surface `S` is the boundary diagram of the boundary
component `C`, with the height order `o⁺` and the state `ε` at every end; `C` is given as the
union of the boundary edges between consecutive boundary punctures of that component.

There are a number `n ≥ 1` and, for each `j` modulo `n`, a chart `ψ j` at a boundary puncture
`p_j` and a change of heights `f j` such that:

* the regions around the punctures that the standard curve cuts off in the charts are pairwise
  disjoint;
* the edge that leaves `p_j` is the edge that arrives at `p_(j+1)`, the `n` edges leaving the
  `p_j` are distinct, and their union is `C`: so the `p_j` are all the punctures on the
  component, in their order along the oriented boundary;
* on the edge from `p_j` to `p_(j+1)` the end of the arc at `p_j`, which comes first along the
  edge, lies below the end of the arc at `p_(j+1)`: the heights increase in the direction of the
  oriented edge;
* the bands of `T` are the images of the standard corner arc under the maps `ψ j × f j`, and all
  their ends, and no others, have the state `ε`.

The states `+` and `-` are the units `1` and `-1` of `ℤ`, so `ε = 1` gives the state `s⁺` and
`ε = -1` the state `s⁻`.

Convention: the marked points are deleted from the surface and a boundary component is given by the union of its edges; the boundary is oriented outward normal first; a diagram is a tangle with vertical framing, its corner arcs cutting off disjoint regions; the corner arc at the puncture of a monogon is allowed, though trivial. -/
def StatedTangle.IsBoundaryDiagram (o : Manifold.Orientation I S) (C : Set S) (ε : ℤˣ)
    (T : StatedTangle I (I.boundary S) ℤˣ) : Prop :=
  ∃ n, 0 < n ∧ ∃ (ψ : Fin n → EuclideanHalfSpace 2 → S) (f : Fin n → ℝ → ℝ),
    (∀ j, IsPunctureChart o (ψ j)) ∧
    Pairwise (fun i j => Disjoint (ψ i '' cornerSector) (ψ j '' cornerSector)) ∧
    Function.Injective (fun j => leavingEdge I (ψ j)) ∧
    (∀ j, leavingEdge I (ψ j) = arrivingEdge I (ψ (finRotate n j))) ∧
    C = ⋃ j, leavingEdge I (ψ j) ∧
    (∀ j, IsHeightChange (f j)) ∧
    (∀ j, f j (1 / 4) < f (finRotate n j) (3 / 4)) ∧
    T.1.1 = ⋃ j, Prod.map (ψ j) (f j) '' cornerArc ∧
    T.1.2 = fun l => {p | l = ε ∧ ∃ j, p ∈ Prod.map (ψ j) (f j) '' (cornerStart ∪ cornerEnd)}

variable [FiniteDimensional ℝ E] (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (r : Rˣ)

/-- The element `x` of the stated skein algebra of the oriented surface `S` is a boundary element
of the boundary component `C` for the state `ε`: the class of a boundary diagram of `C`
(`Skein.StatedTangle.IsBoundaryDiagram`), that is of the disjoint union of the corner arcs at
all punctures on `C` with the height order `o⁺` and the state `ε` at every end.  For `ε = 1` it
is the element `[D_∂, s⁺]` and for `ε = -1` the element `[D_∂, s⁻]`.

See more: korinman-unicity-reduced-stated p.21
See more: korinman-unicity-reduced-stated p.21
Convention: a property of an element, so no representative diagram is chosen; C is the union of the boundary edges of the component. -/
def StatedSkein.IsBoundaryElement (C : Set S) (ε : ℤˣ) (x : StatedSkein o R r) : Prop :=
  ∃ T : StatedTangle I (I.boundary S) ℤˣ,
    T.IsBoundaryDiagram o C ε ∧ x = StatedSkein.mk o R r T

/-- The element `x` of the reduced stated skein algebra of the oriented surface `S` is a boundary
element of the boundary component `C` for the state `ε`: the image of a boundary element of the
stated skein algebra under the quotient map, that is the class of the disjoint union of the
corner arcs at all punctures on `C` with the height order `o⁺` and the state `ε` at every end.
For `ε = 1` it is the element `[D_∂, s⁺]` and for `ε = -1` the element `[D_∂, s⁻]`.

See more: korinman-unicity-reduced-stated p.21
See more: korinman-unicity-reduced-stated p.21
Convention: a property of an element, so no representative diagram is chosen; C is the union of the boundary edges of the component. -/
def ReducedStatedSkein.IsBoundaryElement (C : Set S) (ε : ℤˣ)
    (x : ReducedStatedSkein o R r) : Prop :=
  ∃ T : StatedTangle I (I.boundary S) ℤˣ,
    T.IsBoundaryDiagram o C ε ∧
      x = ReducedStatedSkein.ofStatedSkein o R r (StatedSkein.mk o R r T)

end Skein
