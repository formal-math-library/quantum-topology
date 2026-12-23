import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.Invariant

/-!
# The value after two modifications

A modification of a triple is admissible with the value of the triple, so the value of a
modification of a modification is again the value of the triple.

## Main results

* `Canon.ColouredTriple.IsExtendedCGPInvariant.eq_of_isLocalModification`
* `Canon.ColouredTriple.IsExtendedCGPInvariant.eq_of_modified_twice`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.ColouredTriple

variable {r : ℕ} [r.AtLeastTwo] {X : ColouredTriple r}
  {G G' : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
    (𝓡 3) X.manifold.carrier}
  {θ : singularHomology 1 ↥G.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
  {θ' : singularHomology 1 ↥G'.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}

/-- A value of a modification is the value of the triple. -/
theorem IsExtendedCGPInvariant.eq_of_isLocalModification {x y : ℂ}
    (hx : X.IsExtendedCGPInvariant x) {hG : G.numEnds = 0} (hm : X.IsLocalModification G θ)
    (hy : IsCGPInvariant ⟨X.manifold, G, hG, θ⟩ y) : x = y := by
  obtain ⟨z, -, hz⟩ := existsUnique_isExtendedCGPInvariant hy.2.1 X hx.1 hx.2.1
  exact (hz x hx).trans (hz y ⟨hx.1, hx.2.1, .inr ⟨G, hG, θ, hm, hy⟩⟩).symm

/-- A value of a modification of a modification is the value of the triple. -/
theorem IsExtendedCGPInvariant.eq_of_modified_twice {x y : ℂ} (hx : X.IsExtendedCGPInvariant x)
    {hG : G.numEnds = 0} (hm : X.IsLocalModification G θ) {hG' : G'.numEnds = 0}
    (hm' : IsLocalModification ⟨X.manifold, G, hG, θ⟩ G' θ')
    (hy : IsCGPInvariant ⟨X.manifold, G', hG', θ'⟩ y) : x = y := by
  obtain ⟨hG₀, hcomp⟩ : ∃ hG, IsCompatible ⟨X.manifold, G, hG, θ⟩ := by
    obtain ⟨φ, P, W, α, f, g, h⟩ := isLocalModification_iff.1 hm
    exact h.isCompatible
  obtain ⟨z, hz⟩ := exists_isCGPInvariant hy.2.1 ⟨X.manifold, G, hG, θ⟩ hx.1 hcomp
    hm.exists_omega_ne_int
  have hz' : IsExtendedCGPInvariant ⟨X.manifold, G, hG, θ⟩ z :=
    ⟨hx.1, ⟨hcomp, fun p => .inr (by
      obtain ⟨γ, hγ⟩ := hm.exists_omega_ne_int
      have := hx.1
      exact ⟨γ, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial, hγ⟩)⟩, .inl hz⟩
  exact (hx.eq_of_isLocalModification hm hz).trans (hz'.eq_of_isLocalModification hm' hy)

end Canon.ColouredTriple

end
