import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Sets.Opens

/-!
# Branched coverings

Let `B` be a subset of a space `X` whose complement is dense and locally connected in `X`, such as a
link in a 3-manifold.  To a covering of the complement of `B` Fox adds the points that are missing
over `B`: one for every consistent choice of components of the preimages of the neighbourhoods of a
point of `B`.  The map of the completed space to `X` is a branched covering.

## Main definitions

* `IsBranchedCovering p B`: the map `p` is a covering off `B`, and it is the completion of this
  covering.
-/

open Set Topology TopologicalSpace

/-- The map `p : M → X` is a **branched covering** over the subset `B` of `X`: it is a covering off
`B`, and `M` is the completion of this covering by points over `B`, in the sense of Fox.

The last three conditions describe the completion.  The part of `M` off the preimage of `B` is dense
and locally connected in `M`; the components of the preimages of the open subsets of `X` are a basis
of the topology of `M`; and there are no missing points and no double ones: where a component of the
preimage is chosen over every open neighbourhood of a point `y` of `X`, smaller ones over smaller
neighbourhoods, exactly one point over `y` lies in all of them.

See more: izmestiev-joswig-branched-coverings-triangulations p.18
Original citation: Fox, Covering spaces with singularities.
See more: standard notion (Aaltonen, Monodromy representations of completed coverings, arXiv:1406.6484,
Definition 3.7; McMullen, Riemann Surfaces (after Fox, 1957))
Convention: covering spaces need not be connected, as in the source from the next page on; the set `B` off which the covering is given belongs to the data and may be larger than the singular set, which is the smallest such set. -/
structure IsBranchedCovering {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] (p : M → X)
    (B : Set X) : Prop where
  /-- The map is onto. -/
  surjective : Function.Surjective p
  /-- Off `B` the map is a covering. -/
  isCoveringMapOn : IsCoveringMapOn p Bᶜ
  /-- The complement of `B` is dense and locally connected in `X`. -/
  exists_isConnected_diff (y : X) {N : Set X} (hN : N ∈ 𝓝 y) :
    ∃ V ⊆ N, IsOpen V ∧ y ∈ V ∧ IsConnected (V \ B)
  /-- The complement of the preimage of `B` is dense and locally connected in `M`. -/
  exists_isConnected_diff_preimage (x : M) {N : Set M} (hN : N ∈ 𝓝 x) :
    ∃ V ⊆ N, IsOpen V ∧ x ∈ V ∧ IsConnected (V \ p ⁻¹' B)
  /-- The components of the preimages of the open sets are a basis of the topology. -/
  hasBasis_nhds (x : M) : (𝓝 x).HasBasis (fun U : Set X => IsOpen U ∧ p x ∈ U)
    fun U => connectedComponentIn (p ⁻¹' U) x
  /-- A consistent choice of components over the neighbourhoods of a point belongs to exactly one
  point over it. -/
  existsUnique_mem {y : X} {K : OpenNhdsOf y → Set M} (hK : Monotone K)
    (h : ∀ U : OpenNhdsOf y, ∃ x ∈ p ⁻¹' U, K U = connectedComponentIn (p ⁻¹' U) x) :
    ∃! x, p x = y ∧ ∀ U, x ∈ K U
