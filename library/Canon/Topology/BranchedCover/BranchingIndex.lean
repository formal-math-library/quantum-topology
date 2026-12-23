import Canon.Topology.BranchedCover.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Branching indices

The branching index of a branched covering at a point over the branch set is the number of its
sheets near that point.  Near a point of a locally flat branch set of codimension two a branched
covering of manifolds is the map `(z, t) ↦ (z ^ m, t)` of the product of the open unit disc of `ℂ`
with an open unit ball of a real normed space `F` of directions along the branch set, and `m` is the
branching index at that point.  For surfaces `F` is the zero space and the map is `z ↦ z ^ m`; for
3-manifolds `F = ℝ` and the model lives on `D × (-1, 1)`.

## Main definitions

* `HasIndexOfBranching p B x m`: over arbitrarily small connected neighbourhoods of `p x` the
  component of `x` is a branched covering over `B` with `m` sheets.  This asks for no charts and
  makes sense at the vertices of a branch graph.
* `HasBranchingIndex F p B x m`: near `x` the map `p` is a branched covering over `B`, in charts that
  straighten `B` the map `(z, t) ↦ (z ^ m, t)`.
* `HasSmoothBranchingIndex F I J p B x m`: in charts that are diffeomorphisms and straighten `B`,
  the map `p` is `(z, t) ↦ (z ^ m, t)`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

/-- The open cylinder over the open unit disc of the plane, its product with the open unit ball of
`F`, on which the model maps `(z, t) ↦ (z ^ m, t)` live; for `F = ℝ` it is `D × (-1, 1)`. -/
def branchingCylinder {F : Type*} [NormedAddCommGroup F] : Set (ℂ × F) :=
  Metric.ball 0 1 ×ˢ Metric.ball 0 1

/-- The map `p : M → X` has **index of branching** `m` at the point `x` over the subset `B` of
`X`: the point `p x` lies in `B` and has arbitrarily small connected open neighbourhoods `V` for
which `p` restricts to a branched covering `O → V` over `B` with `m` sheets, where `O` is the
component of `x` in `p ⁻¹' V`; here `m` is a positive number.

Let `p` be a simplicial branched covering with the singular set `B`, and let `x` lie in the relative
interior of a face.  The open star of the image face, shrunk towards `p x`, gives such
neighbourhoods, all with the same number of sheets as the star itself.  Points over vertices of a
branch graph and points of complexes which are not manifolds are included.

See more: izmestiev-joswig-branched-coverings-triangulations p.19
Convention: spaces in place of complexes and arbitrarily small connected open neighbourhoods of `p x` in place of the open star; the map need be a branched covering near `x` only; `B` is given and contains the singular set, so index `1` is a point over `B` near which there is one sheet. -/
def HasIndexOfBranching {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] (p : M → X)
    (B : Set X) (x : M) (m : ℕ) : Prop :=
  0 < m ∧ p x ∈ B ∧ ∀ W ∈ nhds (p x), ∃ (V : Set X) (O : Set M) (h : MapsTo p O V),
    V ⊆ W ∧ IsOpen V ∧ p x ∈ V ∧ O = connectedComponentIn (p ⁻¹' V) x ∧ IsOpen O ∧
      IsBranchedCovering (h.restrict p O V) (Subtype.val ⁻¹' B) ∧
        ∀ v ∈ V, v ∉ B → (O ∩ p ⁻¹' {v}).ncard = m

/-- The map `p : M → X` has **branching index** `m` at the point `x` over the subset `B` of `X`,
with the directions along `B` modelled on the real normed space `F`: `m` is positive, and `p`
restricts to a branched covering over `B` between open neighbourhoods of `x` and of `p x` with
homeomorphisms onto `D × U`, `D` the open unit disc of `ℂ` and `U` the open unit ball of `F`, which
send `x` to the origin and the part of `B` to the axis `{0} × U`, and in which `p` is the map
`(z, t) ↦ (z ^ m, t)`.

So near `p x` the branch set `B` is locally flat of codimension two, like a link in a 3-manifold,
and `m` is the number of sheets that come together at `x`: if `M` is a Hausdorff space, `F` has
finite dimension and some chart around `p x` has `B` as its axis, then `p` has branching index `m`
at `x` if and only if it has index of branching `m` (`hasBranchingIndex_iff_hasIndexOfBranching`).
At a vertex of a branch graph, where no chart has `B` as its axis, there is only an index of
branching.  A map with such charts is a branched covering near `x` (`HasBranchingIndex.iff_charts`).

See more: standard textbooks
See more: izmestiev-joswig-branched-coverings-triangulations p.11
See more: izmestiev-joswig-branched-coverings-triangulations p.19
Convention: at a locally flat branch set of codimension two, like a link in a 3-manifold, small neighbourhoods replace open stars and the local form gives the sheets; `p` need be a branched covering near `x` only; `F` is the space along `B`; `B` is given, so index `1` is a point over `B` with one sheet nearby.  In full: at a locally flat branch set of codimension two, such as a link in a 3-manifold, the number of sheets near `x` is read off the local form, small neighbourhoods replacing open stars; `F` names the directions along `B`, and `B` is given, so index `1` is a point over `B` with a single sheet nearby. -/
def HasBranchingIndex (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] {M X : Type*}
    [TopologicalSpace M] [TopologicalSpace X] (p : M → X) (B : Set X) (x : M) (m : ℕ) : Prop :=
  0 < m ∧ ∃ (e : OpenPartialHomeomorph M (ℂ × F)) (e' : OpenPartialHomeomorph X (ℂ × F))
      (h : MapsTo p e.source e'.source),
    IsBranchedCovering (h.restrict p e.source e'.source) (Subtype.val ⁻¹' B) ∧
      x ∈ e.source ∧ e.target = branchingCylinder ∧ e'.target = branchingCylinder ∧
      e x = (0, 0) ∧ (∀ y ∈ e.source, e' (p y) = ((e y).1 ^ m, (e y).2)) ∧
      ∀ y ∈ e'.source, y ∈ B ↔ (e' y).1 = 0

/-- The map `p : M → X` has **smooth branching index** `m` at the point `x` over the subset `B` of
`X`, with the directions along `B` modelled on the real normed space `F`: `m` is positive, and
there are open neighbourhoods of `x` and of `p x` with diffeomorphisms onto `D × U`, `U` the open
unit ball of `F`, which send `x` to the origin and the part of `B` to the axis `{0} × U`, and in
which `p` is the map `(z, t) ↦ (z ^ m, t)`.

See more: standard textbooks
See more: izmestiev-joswig-branched-coverings-triangulations p.11
Convention: the branch set and the space `F` along it are given, as for `HasBranchingIndex`; charts are smooth of all orders with smooth inverses, so forgetting the smoothness gives `HasBranchingIndex`. -/
def HasSmoothBranchingIndex (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E E' H H' M X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H') [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace X] [ChartedSpace H' X]
    [IsManifold J ∞ X] (p : M → X) (B : Set X) (x : M) (m : ℕ) : Prop :=
  0 < m ∧ ∃ (e : PartialDiffeomorph I 𝓘(ℝ, ℂ × F) M (ℂ × F) ∞)
      (e' : PartialDiffeomorph J 𝓘(ℝ, ℂ × F) X (ℂ × F) ∞),
    x ∈ e.source ∧ e.target = branchingCylinder ∧ e'.target = branchingCylinder ∧
      MapsTo p e.source e'.source ∧ e x = (0, 0) ∧
      (∀ y ∈ e.source, e' (p y) = ((e y).1 ^ m, (e y).2)) ∧
      ∀ y ∈ e'.source, y ∈ B ↔ (e' y).1 = 0
