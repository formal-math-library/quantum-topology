import Canon.Topology.Pseudogroup.Foliation
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Foliations of codimension `k`

The homeomorphisms between open subsets of `ℝⁿ⁻ᵏ × ℝᵏ` that locally have the shape
`(x, y) ↦ (f (x, y), g y)` send pieces of the horizontal planes `ℝⁿ⁻ᵏ × {y}` into horizontal
planes, and they form a pseudogroup. A manifold modelled on this pseudogroup is a foliation of
codimension `k`: the horizontal planes of the charts fit together to the leaves, which have
dimension `n - k`. It is the foliation with a transverse structure for the pseudogroup of all
the homeomorphisms between open subsets of `ℝᵏ`, so that every foliation with a transverse
structure modelled on `ℝᵏ` refines a foliation of codimension `k`.

## Main definitions

* `Topology.Pseudogroup.homeomorphs N`: the pseudogroup of all the homeomorphisms between open
  subsets of the space `N`.
* `Topology.Pseudogroup.horizontal E N`: the pseudogroup of the homeomorphisms between open
  subsets of `E × N` that locally have the shape `(x, y) ↦ (f (x, y), g y)`.
* `Topology.Pseudogroup.CodimensionFoliation n k M`: the foliations of codimension `k` of the
  space `M`, with leaves of dimension `n - k`.
-/

namespace Topology.Pseudogroup

open Topology

/-- The pseudogroup of all the homeomorphisms between open subsets of the space `N`. -/
def homeomorphs (N : Type*) [TopologicalSpace N] : Pseudogroup N where
  members := Set.univ
  restr _ _ _ _ _ := Set.mem_univ _
  comp _ _ _ _ := Set.mem_univ _
  symm _ _ := Set.mem_univ _
  locality _ _ _ _ _ := Set.mem_univ _
  eqOnSource _ _ _ _ := Set.mem_univ _

/-- The pseudogroup of the homeomorphisms `φ` between open subsets of `E × N` that locally have
the shape `φ (x, y) = (f (x, y), g y)`, with `g` a homeomorphism between open subsets of `N`:
each point `z` of the domain of `φ` has a neighbourhood on which the second coordinate of `φ q`
is `g` applied to the second coordinate of `q`. These send pieces of the horizontal slices
`E × {y}` into horizontal slices. It is the pseudogroup that the pseudogroup of all the
homeomorphisms between open subsets of `N` defines on `E × N`, which gives its laws. -/
def horizontal (E N : Type*) [TopologicalSpace E] [TopologicalSpace N] : Pseudogroup (E × N) where
  members := {φ | ∀ z ∈ φ.source, ∃ g ∈ homeomorphs N,
    z.2 ∈ g.source ∧ ∀ᶠ q in 𝓝 z, (φ q).2 = g q.2}
  restr := (foliated E (homeomorphs N)).restr
  comp := (foliated E (homeomorphs N)).comp
  symm := (foliated E (homeomorphs N)).symm
  locality := (foliated E (homeomorphs N)).locality
  eqOnSource := (foliated E (homeomorphs N)).eqOnSource

/-- A foliation of codimension `k` of the space `M`, with leaves of dimension `n - k`: a
structure of manifold on `M` for the pseudogroup of the homeomorphisms between open subsets of
`ℝⁿ⁻ᵏ × ℝᵏ` that locally have the shape `(x, y) ↦ (f (x, y), g y)`, with `g` a homeomorphism
between open subsets of `ℝᵏ`; these send pieces of the horizontal planes `ℝⁿ⁻ᵏ × {y}` into
horizontal planes. So `M` is Hausdorff and second countable and carries a class of atlases of
charts in `ℝⁿ⁻ᵏ × ℝᵏ` whose transition maps all have this shape. It is the foliation of `M` with
leaves modelled on `ℝⁿ⁻ᵏ` and transverse structure given by the pseudogroup of all the
homeomorphisms between open subsets of `ℝᵏ`.

See more: thurston-gt3m-notes p.72; thurston-gt3m-notes p.72
Convention: `ℝⁿ⁻ᵏ × ℝᵏ` is `EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)`, and for `k > n`, outside the source's domain, `n - k` is `0`; the map `g` of the local shape is a homeomorphism between open subsets of `ℝᵏ`; `M` may be any topological space, where the source takes an `n`-manifold. -/
abbrev CodimensionFoliation (n k : ℕ) (M : Type*) [TopologicalSpace M] : Type _ :=
  (horizontal (EuclideanSpace ℝ (Fin (n - k))) (EuclideanSpace ℝ (Fin k))).Manifold M

end Topology.Pseudogroup
