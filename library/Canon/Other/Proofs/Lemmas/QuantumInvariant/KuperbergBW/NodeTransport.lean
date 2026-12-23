import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorphTrans
import Canon.Other.Proofs.Lemmas.Manifold.SplittingImage
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.NodeInvariant
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.Reglue.Node

/-!
# The number of two systems through their node

The contraction of two cut systems on the splitting surface of a manifold, divided by the power of
the dimension, is an invariant of the manifold, as soon as an orientation-preserving
diffeomorphism identifies it with the manifold of their node.

## Main results

* `Kuperberg.isKuperbergInvariant_of_homeomorph`.
-/

noncomputable section

open Set Module Function
open scoped Manifold ContDiff

namespace Canon.Kuperberg

open Floer.Heegaard

universe u v

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H] [Module.Finite k H]
  [IsInvolutoryHopf k H] [NeZero (finrank k H : k)] {g : ℕ} {F : ClosedOrientedManifold 2}
  [ConnectedSpace F.carrier]

/-- Two transverse systems that bound disc systems on the sides of a surface in `M`, carried by a
homeomorphism to a node, give an invariant of `M`. -/
theorem isKuperbergInvariant_of_homeomorph {a b : CutVertex g F.carrier} {z : k}
    (hz : (codeValue k H).IsCurveValue F.orientation a.curve b.curve z)
    (hab : ∀ i j, (a.curve i).IsTransverse (b.curve j)) {M M' : ClosedOrientedManifold 3}
    [ConnectedSpace M.carrier] {ι : F.carrier → M.carrier} {U V : Set M.carrier}
    (hU : BoundsDiscSystem U (U ∩ V) fun i => ι '' (a.curve i).range)
    (hV : BoundsDiscSystem V (U ∩ V) fun i => ι '' (b.curve i).range)
    (N : SplittingNode M') (φ : F.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ N.middle.surface.carrier)
    (hφ : IsOrientationPreserving F.orientation N.middle.surface.orientation φ) (hg : N.genus = g)
    (Ψ : M'.carrier ≃ₜ M.carrier) (hι : ∀ p, Ψ (N.middle.collar (φ p, 0)) = ι p)
    (hlow : Ψ '' closure N.middle.lowSide = U) (hhigh : Ψ '' N.middle.lowSideᶜ = V)
    (Φ : M'.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier)
    (hΦ : IsOrientationPreserving M'.orientation M.orientation Φ) :
    IsKuperbergInvariant k H M (((finrank k H : k) ^ g)⁻¹ * z) := by
  have : ConnectedSpace M'.carrier := Ψ.symm.surjective.connectedSpace Ψ.symm.continuous
  have e1 : Ψ.symm '' U = closure N.middle.lowSide := by
    rw [← hlow, ← image_comp, Homeomorph.symm_comp_self, image_id]
  have e2 : Ψ.symm '' V = N.middle.lowSideᶜ := by
    rw [← hhigh, ← image_comp, Homeomorph.symm_comp_self, image_id]
  have e3 : ∀ s : Set F.carrier,
      Ψ.symm '' (ι '' s) = (fun p => N.middle.collar (φ p, 0)) '' s := fun s => by
    rw [image_image]
    exact image_congr fun p _ => by rw [← hι p, Ψ.symm_apply_apply]
  have hs := hg ▸ N.isHeegaardSplitting_lowSide
  have hU' := hU.imageHomeomorph Ψ.symm
  have hV' := hV.imageHomeomorph Ψ.symm
  simp only [image_inter Ψ.symm.injective, e1, e2, e3] at hU' hV'
  exact isKuperbergInvariant_of_node hz hab N φ hφ Φ hΦ hs hU' hV'

end Canon.Kuperberg

end
