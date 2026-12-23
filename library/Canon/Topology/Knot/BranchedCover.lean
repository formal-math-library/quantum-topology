import Canon.Topology.Knot.BranchedCover.Basic
import Canon.Knot.Tame

/-!
# Cyclic branched covers of the 3-sphere over a knot

## Main definitions

* `IsCyclicBranchedCoveringOverKnot K n p`: the map `p : M → S³` is an `n`-fold cyclic branched
  cover of the 3-sphere over the knot `K`.
-/

open Set Topology

variable {M : Type*} [TopologicalSpace M]

/-- The elements of a group `G` whose class in the abelianisation is an `n`-th power.  When the
abelianisation is infinite cyclic, this is the kernel of its reduction modulo `n`. -/
def Abelianization.kerModPow (G : Type*) [Group G] (n : ℕ) : Subgroup G :=
  (powMonoidHom n : Abelianization G →* Abelianization G).range.comap Abelianization.of

/-- The map `p : M → S³` is an `n`-fold cyclic branched cover of the 3-sphere over the knot `K`:
`K` is a tame knot and `p` a branched covering over it that is connected off `K`, where a loop
off `K` lifts to a loop exactly when its class in the first homology of `S³ − K`, an infinite
cyclic group, is divisible by `n`.

See more: thurston-gt3m-notes p.10
See more: thurston-gt3m-notes p.10
Convention: knots are tame; the kernel of the reduction of `H₁(S³ − K)` modulo `n` is written as the classes that are `n`-th powers, so that no generator of `H₁` has to be chosen; `n ≥ 1` is not a separate field, as compactness of `M` leaves no `0`-fold cover. -/
structure IsCyclicBranchedCoveringOverKnot (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (n : ℕ) (p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Prop
    extends IsBranchedCoveringOverLink K p where
  /-- The branch set is a tame knot. -/
  isTame : Knot.IsTame K
  /-- The covering of the complement of the knot is connected. -/
  isConnected_preimage_compl : IsConnected (p ⁻¹' Kᶜ)
  /-- The loops that lift to loops are the kernel of the reduction modulo `n`. -/
  range_map : ∀ x : p ⁻¹' Kᶜ,
    (FundamentalGroup.map ⟨Kᶜ.restrictPreimage p, continuous.restrictPreimage⟩ x).range =
      Abelianization.kerModPow _ n
