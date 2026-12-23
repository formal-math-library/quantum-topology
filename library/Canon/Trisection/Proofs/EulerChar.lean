/-
The Euler characteristic of the manifold of a trisection diagram.
-/
import Canon.Lemmas.HandleCalculus.Euler.Pieces
import Canon.Trisection.Proofs.DiagramPieces

/-!
# The Euler characteristic of a trisected manifold

The three pieces of the manifold of a diagram have Euler characteristics `1 - k c`, their faces
`1 - g` and the surface `2 - 2 g`, so the manifold has `2 + g - k 0 - k 1 - k 2`.

## Main results

* `HandleCalculus.IsDiagramTube.hasFiniteEuler`.
* `HandleCalculus.eulerCharacteristic_of_isDiagramOf`.
-/

open Set Topology AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

namespace IsDiagramTube

variable {T : Trisection.Diagram} {X : Manifold.OrientedManifold.{0} (𝓡 4)}
  {Φ : T.surface.carrier × EuclideanSpace ℝ (Fin 2) → X.carrier} {piece : Fin 3 → Set X.carrier}

/-- The pieces of a diagram cut the manifold in three. -/
theorem isCutInThree (h : IsDiagramTube T X Φ piece) : IsCutInThree T.genus T.k piece where
  iUnion_eq := h.iUnion_eq
  piece c := by
    obtain ⟨f, -, hf, hi, he, -⟩ := h.pieceMap c
    have : CompactSpace (Trisection.model (T.k c)) :=
      isCompact_iff_compactSpace.1 (Model.isCompact_model _)
    have hK : IsEmbedding ((Trisection.model (T.k c)).domRestrict f) :=
      (hf.domRestrict.isClosedEmbedding (injOn_iff_injective.1 hi)).isEmbedding
    exact ⟨hK.toHomeomorph.trans (Homeomorph.setCongr (by rw [range_domRestrict, he])),
      fun q => (h.mem_frontier_model_iff c hf hi he q.2).symm⟩
  face := h.face

/-- **The Euler characteristic of the manifold of a diagram.** -/
theorem hasFiniteEuler (h : IsDiagramTube T X Φ piece) :
    HasFiniteEuler X.carrier (2 + T.genus - T.k 0 - T.k 1 - T.k 2) :=
  h.isCutInThree.hasFiniteEuler

end IsDiagramTube

/-- **The Euler characteristic of a manifold of a diagram** is `2 + g - k 0 - k 1 - k 2`. -/
theorem eulerCharacteristic_of_isDiagramOf {T : Trisection.Diagram}
    {X : Manifold.OrientedManifold.{0} (𝓡 4)} (h : Trisection.IsDiagramOf T X) :
    eulerCharacteristic X.carrier = 2 + T.genus - T.k 0 - T.k 1 - T.k 2 := by
  obtain ⟨Φ, piece, hT⟩ := exists_isDiagramTube h
  exact hT.hasFiniteEuler.eq

end HandleCalculus

end
