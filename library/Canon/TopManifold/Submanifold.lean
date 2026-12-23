/-
Submanifolds of topological manifolds, after Friedl–Nagel–Orson–Powell, Chapter 2.
-/
import Canon.TopManifold.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Locally flat submanifolds of topological manifolds

Everything here is intrinsic to the topology of the ambient space `M`: a chart is any
homeomorphism from an open subset of `M` onto an open subset of `ℝⁿ` (type (i)) or of the closed
half-space (type (ii)), not a member of a chosen atlas.  Mathlib's half-space
`EuclideanHalfSpace n` is cut out by the coordinate of index `0`, so that coordinate plays the
role of the last coordinate of the source, and the model `k`-plane is spanned by the first `k`
coordinates.

## Main definitions

* `TopManifold.IsSubmanifold n k S`: `S` is a `k`-dimensional submanifold of `M`.
* `TopManifold.IsProperSubmanifold n k S`: `S` is a proper `k`-dimensional submanifold of `M`.
* `TopManifold.IsLocallyFlatKnot f`: `f` is a knot in the `3`-manifold `Y`, in the topological
  category: a proper locally flat embedding of the circle.
-/

open Set

namespace TopManifold

variable {M : Type*} [TopologicalSpace M]

/-- The coordinate `k`-plane of `ℝⁿ`: the vectors whose coordinates of index `≥ k` all vanish. -/
def coordPlane (n k : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∀ i : Fin n, k ≤ (i : ℕ) → y i = 0}

/-- A submanifold chart of type (α) at `x`: a homeomorphism `Φ` from an open subset `U ∋ x` of `M`
onto an open subset `V` of `ℝⁿ` with `Φ (U ∩ S) = V ∩ (ℝᵏ × 0)`. -/
def HasFlatChartAt (n k : ℕ) (S : Set M) (x : M) : Prop :=
  ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)),
    x ∈ Φ.source ∧ Φ '' (Φ.source ∩ S) = Φ.target ∩ coordPlane n k

/-- A submanifold chart of type (β) at `x`: a homeomorphism `Φ` from an open subset `U ∋ x` of `M`
onto an open subset `V` of the closed half-space, taking `x` to the bounding hyperplane, with
`Φ (U ∩ S) = V ∩ (ℝᵏ × 0)`.  Here `0 < k`, since the half-space coordinate is a coordinate of the
model plane. -/
def HasBoundaryChartAt (n k : ℕ) [NeZero n] (S : Set M) (x : M) : Prop :=
  0 < k ∧ ∃ Φ : OpenPartialHomeomorph M (EuclideanHalfSpace n),
    x ∈ Φ.source ∧ (Φ x).1 0 = 0 ∧
      Φ '' (Φ.source ∩ S) = Φ.target ∩ {y | y.1 ∈ coordPlane n k}

/-- A submanifold chart of type (γ) at `x`: a homeomorphism `Φ` from an open subset `U ∋ x` of `M`
onto an open subset `V` of `ℝⁿ`, taking `x` to the hyperplane `y₀ = 0`, with
`Φ (U ∩ S) = V ∩ (ℝᵏ × 0) ∩ {y₀ ≥ 0}`.  Again `0 < k`. -/
def HasInteriorBoundaryChartAt (n k : ℕ) [NeZero n] (S : Set M) (x : M) : Prop :=
  0 < k ∧ ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)),
    x ∈ Φ.source ∧ Φ x 0 = 0 ∧
      Φ '' (Φ.source ∩ S) = Φ.target ∩ {y | y ∈ coordPlane n k ∧ 0 ≤ y 0}

/-- `S` is a `k`-dimensional submanifold of the `n`-manifold `M`: `M` is a topological manifold
of dimension `n`, possibly with boundary, `k ≤ n`, and every point of `S` has a submanifold chart
of type (α), (β) or (γ).  The types (β) and (γ) single out a coordinate, so they occur for
`n ≠ 0` only; in a manifold of dimension `0` every chart is of type (α).

See more: fnop-foundations-four-manifolds p.10
Convention: the chart carries `S` onto the whole slice of its image by the model (half-)plane, the source's printed inclusion being read as this equality; the half-space coordinate has index 0. -/
def IsSubmanifold (n k : ℕ) (S : Set M) : Prop :=
  IsTopologicalManifold n M ∧ k ≤ n ∧ ∀ x ∈ S, HasFlatChartAt n k S x ∨
    ∃ _ : NeZero n, HasBoundaryChartAt n k S x ∨ HasInteriorBoundaryChartAt n k S x

/-- `S` is a proper `k`-dimensional submanifold of the `n`-manifold `M`: `k ≤ n`, `S` is closed in
`M`, and every point of `S` has a submanifold chart of type (α) or (β).

See more: fnop-foundations-four-manifolds p.10
Convention: the chart carries `S` onto the whole slice of its image by the model plane, the source's printed inclusion being read as this equality; the half-space coordinate has index 0. -/
def IsProperSubmanifold (n k : ℕ) [NeZero n] (S : Set M) : Prop :=
  k ≤ n ∧ IsClosed S ∧ ∀ x ∈ S, HasFlatChartAt n k S x ∨ HasBoundaryChartAt n k S x

/-- `f` is a knot in the `3`-manifold `Y`, in the topological category: a proper locally flat
embedding of the circle in `Y`, that is, a map from the unit circle of `ℝ²` to `Y` that is a
homeomorphism onto its image and whose image is a proper `1`-dimensional submanifold of `Y`.

See more: fnop-foundations-four-manifolds p.11; fnop-foundations-four-manifolds p.123
Convention: a knot is the embedding itself, the source's proper locally flat embedding in the case of the circle in a `3`-manifold; the subset that the source calls the knot is the image of the map. -/
def IsLocallyFlatKnot {Y : Type*} [TopologicalSpace Y]
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → Y) : Prop :=
  Topology.IsEmbedding f ∧ IsProperSubmanifold 3 1 (range f)

end TopManifold
