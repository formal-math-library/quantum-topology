import Canon.Other.Proofs.Lemmas.Topology.LocalCocycle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Potentials of local cocycles on simply connected spaces

On a simply connected space a cocycle that is given on small sets is the change of a function.
-/

open Set Path.Homotopic.Quotient

namespace Canon

variable {X G : Type*} [TopologicalSpace X] [SimplyConnectedSpace X] [Group G] {U : X → Set X}

/-- On a simply connected space a cocycle given on small open sets is, along small paths, the
change of a function of the points. -/
theorem exists_potential_of_localCocycle (hU : ∀ z, IsOpen (U z)) (hmem : ∀ z, z ∈ U z)
    (τ : X → X → G)
    (hτ : ∀ z, ∀ a ∈ U z, ∀ b ∈ U z, ∀ c ∈ U z, τ a b * τ b c = τ a c) :
    ∃ ψ : X → G, ∀ z a b (p : Path a b), range p ⊆ U z → ψ a * τ a b = ψ b := by
  obtain ⟨Φ, hΦ, hsmall⟩ := exists_isPathCharacter_of_localCocycle hU hmem τ hτ
  obtain ⟨o⟩ := (inferInstance : Nonempty X)
  refine ⟨fun a => Φ (mk (PathConnectedSpace.somePath o a)), fun z a b p hp => ?_⟩
  rw [← hsmall z p hp, ← hΦ, ← mk_trans,
    Subsingleton.elim (mk ((PathConnectedSpace.somePath o a).trans p))
      (mk (PathConnectedSpace.somePath o b))]

end Canon
