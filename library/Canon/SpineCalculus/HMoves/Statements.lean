/-
The theorem of Baseilhac and Benedetti on moves between triangulations with a Hamiltonian link.
-/
import Canon.QuantumHyperbolic.DTriangulation
import Canon.SpineCalculus.HMoves
import Canon.TopManifold.Closed
import Canon.TopManifold.ROrientation

/-!
# Moves connect H-triangulations

A non-empty link in a closed connected oriented 3-manifold has H-triangulations, and isotopies and
H-moves join any two of them.
-/

open TuraevViro

namespace SpineCalculus

universe u

/-- **Moves connect triangulations with a Hamiltonian link.** Let `M` be a closed connected
oriented 3-manifold and `L` a non-empty tame link in it. Some link isotopic to `L` has an
H-triangulation, and any two H-triangulations of links isotopic to `L` are connected by isotopies
and H-moves through H-triangulations.

Catalogue: qt-thm-w-step-moves-on-hamiltonian-triangulations -/
theorem hTriangulations_connected_by_hMoves {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (hM : TopManifold.IsClosedManifold 3 M) (μ : TopManifold.ROrientation ℤ 3 M) {L : Set M}
    (hL : QuantumHyperbolic.IsTameLink L) (hne : L.Nonempty) :
    (∃ L' : Set M, Knot.AmbientIsotopic L L' ∧ Nonempty (HTriangulation M L')) ∧
      ∀ (L₁ L₂ : Set M) (H₁ : HTriangulation M L₁) (H₂ : HTriangulation M L₂),
        Knot.AmbientIsotopic L L₁ → Knot.AmbientIsotopic L L₂ → IsHMoveConnected L H₁ H₂ := sorry

end SpineCalculus
