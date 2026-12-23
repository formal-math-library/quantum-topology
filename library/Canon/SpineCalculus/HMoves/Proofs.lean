/-
Moves connect the triangulations with a Hamiltonian link.
-/
import Canon.Lemmas.SpineCalculus.Moves.MarkedStep
import Canon.Lemmas.SpineCalculus.Moves.Sweep.Rerouting
import Canon.SpineCalculus.HMoves.Proofs.EdgeStarring
import Canon.SpineCalculus.HMoves.Statements

/-!
# Moves connect H-triangulations

An H-triangulation exists, and any two are joined by isotopies, 2–3 H-moves and bubble H-moves:
the connection is first shown with additions of free vertices allowed, which are then absorbed.

## Main results

* `SpineCalculus.hTriangulations_connected_by_hMoves_proved`
-/

noncomputable section

open TuraevViro

namespace SpineCalculus

universe u

open LinkedTriangulation in
/-- **Moves connect triangulations with a Hamiltonian link.**

Route: departs from the proof of Baseilhac and Benedetti, which works with dual spines: no spine,
capping disc or lune move occurs here.
* In place of their Lemma `existadapte` and Proposition `existqr`, existence is
  `SpineCalculus.exists_hTriangulation`: subdividing edges and moving the link over triangles put
  every vertex of a triangulation of the pair on the link
  (`QuantumHyperbolic.exists_hamiltonian_isLinkEdges`).
* In place of Theorem 3.4.B of Turaev and Viro, used in their Lemmas `chemintype` and `exist1`,
  `LinkedTriangulation.eqvGen_of_carrier_eq` joins triangulations by moves and additions of free
  vertices: second derived subdivisions (`LinkedTriangulation.exists_derivedState_of_edgeStarring`)
  have, up to isotopy, weights linear over both (`SpineCalculus.exists_isotopic_common_weights`),
  linear subdivisions are chains of starrings and weldings
  (`SpineCalculus.IsStepClosed.rel_of_linear`, by `Canon.Stellar.exists_common_subdivision`), and
  `LinkedTriangulation.exists_isStarring_freeStep` stars edges.
* In place of Proposition `transitqr`, where capping discs repair bad moves, free vertices are
  absorbed (`AbsorptionSystem.eqvGen_move_of_eqvGen_free`): their stars grow until the link is
  rerouted through them (`LinkedTriangulation.Marked.absorbs_of_markedMove`), and two reroutings
  are joined by a sweep of the link sphere (`LinkedTriangulation.Touch.eqvGen_reroute`). -/
theorem hTriangulations_connected_by_hMoves_proved {M : Type u} [TopologicalSpace M]
    [ConnectedSpace M]
    (hM : TopManifold.IsClosedManifold 3 M) (μ : TopManifold.ROrientation ℤ 3 M) {L : Set M}
    (hL : QuantumHyperbolic.IsTameLink L) (hne : L.Nonempty) :
    (∃ L' : Set M, Knot.AmbientIsotopic L L' ∧ Nonempty (HTriangulation M L')) ∧
      ∀ (L₁ L₂ : Set M) (H₁ : HTriangulation M L₁) (H₂ : HTriangulation M L₂),
        Knot.AmbientIsotopic L L₁ → Knot.AmbientIsotopic L L₂ → IsHMoveConnected L H₁ H₂ := by
  refine ⟨⟨L, Knot.AmbientIsotopic.refl L, exists_hTriangulation hM μ hL hne⟩,
    fun L₁ L₂ H₁ H₂ h₁ h₂ => ?_⟩
  have := hM.compactSpace
  have := hM.t2Space
  obtain ⟨-, -, ⟨cs⟩⟩ := TopManifold.isClosedManifold_iff_nonempty_chartedSpace.1 hM
  have hle : ∀ X Y : LinkedTriangulation M, IsStep X Y → IsAdjusted IsStep X Y :=
    fun _ _ h => IsAdjusted.of_rel h
  exact isHMoveConnected_of_absorption isStepRelation_isStep.isAdjusted hle
    (fun hx hy => Marked.Red.eqvGen_or_exists_grow hle hx hy) Marked.absorbs_of_markedMove
    (Marked.exists_joined_add hle) (exists_isStarring_freeStep hle) hL hne H₁ H₂ h₁ h₂

end SpineCalculus

end
