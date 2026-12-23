import Canon.Hyperbolic.UpperHalfSpace
import Mathlib.Order.Filter.Basic

/-!
# Geometric limits of groups along filters

Groups `Γ i` of isometries of hyperbolic 3-space, indexed by a set with a filter, converge
geometrically to a group when its elements are exactly the limits of elements of the groups `Γ i`.
For the natural numbers with the filter `atTop` this is geometric convergence of sequences; along an
ultrafilter every family of groups converges.

## Main definition

* `Published3.Hyperbolic.IsLimitGroup l Γ G`: the groups `Γ i` converge geometrically to `G` along
  the filter `l`. -/

namespace Published3.Hyperbolic

open _root_.Hyperbolic Filter Topology

/-- The group `G` of isometries of hyperbolic 3-space is the **geometric limit** of the groups `Γ i`
along the filter `l`.

* Each element of `G` is the limit along `l` of isometries `δ i` with `δ i ∈ Γ i`.
* If isometries `δ i ∈ Γ i` converge to an isometry along a finer filter, as the terms of a
  subsequence do, then this isometry is in `G`.

See more: thurston-gt3m-notes p.241
Convention: the Lie group is the group of all isometries of hyperbolic 3-space, in which isometries converge when their values at every point do; the groups need not be closed or discrete; for the natural numbers with the filter `atTop` this is convergence of sequences. -/
def IsLimitGroup {ι : Type*} (l : Filter ι) (Γ : ι → Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (G : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) : Prop :=
  (∀ γ ∈ G, ∃ δ : ι → UpperHalfSpace ≃ᵢ UpperHalfSpace, (∀ i, δ i ∈ Γ i) ∧
      ∀ p, Tendsto (fun i => δ i p) l (𝓝 (γ p))) ∧
    ∀ l' ≤ l, l'.NeBot → ∀ (δ : ι → UpperHalfSpace ≃ᵢ UpperHalfSpace)
      (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace), (∀ i, δ i ∈ Γ i) →
      (∀ p, Tendsto (fun i => δ i p) l' (𝓝 (γ p))) → γ ∈ G

end Published3.Hyperbolic
