/-
Proofs that a Heegaard surface is a closed surface and that every Heegaard splitting of an
oriented three-manifold has a marking.
-/
import Canon.Port.HeegaardSurface.Statements
import Canon.Lemmas.Manifold3.HeegaardSurfaceClosed
import Canon.Lemmas.Casson.HandlebodyIdentification

/-!
# Proofs: Heegaard surfaces and markings
-/

open scoped Manifold ContDiff
open Set

-- the same instance as in the statement, whatever the imports
attribute [local instance 50] CommCStarAlgebra.toNormedCommRing

namespace Port

/-- The Heegaard surface of a splitting of a smooth oriented three-manifold is a closed
topological surface.

Route: the surface is compact and homeomorphic to the standard surface of the same genus, which
has planar charts (`Manifold3.IsHeegaardSplitting.isClosedManifold_inter`); the orientation plays
no part. -/
theorem isClosedManifold_inter_proved {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) {g : ℕ} {U V : Set M}
    (h : Manifold3.IsHeegaardSplitting g U V) :
    TopManifold.IsClosedManifold 2 ↥(U ∩ V) :=
  h.isClosedManifold_inter

/-- Every Heegaard splitting of an oriented three-manifold has a marking.

Route: the homeomorphism with the standard handlebody that comes with the splitting has one local
sign on the connected open handlebody, and conjugation of the disc with holes reverses it
(`Manifold3.IsHeegaardSplitting.exists_positive_identification`); the identification with the
standard handlebody replaces the classification of handlebodies, which is part of the definition
of a splitting here; the boundary surface of the standard handlebody is the standard surface
(`Manifold3.nonempty_homeomorph_frontier_handlebody_standard`). -/
theorem exists_heegaardMarking_proved {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    (o : Manifold.Orientation (𝓡 3) M) {g : ℕ} {U V : Set M}
    (h : Manifold3.IsHeegaardSplitting g U V) :
    Nonempty (frontier (Manifold3.handlebody g) ≃ₜ Surface.standard g) ∧
      Nonempty (Manifold3.HeegaardMarking o g U V) := by
  obtain ⟨e, f, he, hf, hs⟩ := h.exists_positive_identification o
  refine ⟨Manifold3.nonempty_homeomorph_frontier_handlebody_standard g,
    ⟨⟨e, he, fun f' hf' p hp => (hs p hp).congr ?_⟩⟩⟩
  filter_upwards [(isOpen_interior.preimage Casson.planeSplit.continuous).mem_nhds hp] with q hq
  exact (hf q (interior_subset hq)).trans (hf' q (interior_subset hq)).symm

end Port
