import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.PieceMatch
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.Reheight
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.GluingIndependence

/-!
# Normal position does not depend on the cutting

A diagram that is in normal position for one cutting of the surface into the triangles of a
triangulation is in normal position for every such cutting.

## Main results

* `Canon.SurfaceGluing.IsNormal.exists_isNormal_of_isCompatible`
-/

noncomputable section

open scoped Manifold

namespace Canon.SurfaceGluing

open Skein

variable {S : MarkedSurface} {G G' : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}
  {Tp' : ∀ k, IdealTriangulation (G'.piece k)}
  {π' : ∀ k, Fin (Tp' k).numEdges → Fin T.numEdges} {α : Tangle S.punctured}
  {β : ∀ k, Tangle (G.piece k).punctured}

/-- A diagram in normal position for one cutting into triangles is so for any other. -/
theorem IsNormal.exists_isNormal_of_isCompatible (h : G.IsNormal Tp α β)
    (htri : ∀ k, (G.piece k).IsIdealTriangle) (hG : G.IsCompatible T Tp π)
    (htri' : ∀ k, (G'.piece k).IsIdealTriangle) (hG' : G'.IsCompatible T Tp' π') :
    ∃ β', G'.IsNormal Tp' α β' := by
  obtain ⟨σ, φ, ε, hproj, -, -, -, -, hedge⟩ := exists_pieceMatch htri' hG' htri hG
  refine ⟨fun k => (β (σ k)).map (φ k).symm, isPreimage_reindex σ φ hproj h.isPreimage,
    h.isEmbeddedDiagram, fun k => h.numLoops_eq (σ k), fun k i e => h.endEdge_ne (σ k) i ?_⟩
  have key : ∀ b, (Tp (σ k)).endEdge (β (σ k)) (i, b) =
      ε k ((Tp' k).endEdge ((β (σ k)).map (φ k).symm) (i, b)) := fun b =>
    (Tp (σ k)).endEdge_eq_iff.2 <| by
      have hmem := (hedge k _ _).2 ((Tp' k).endOnEdge_endEdge ((β (σ k)).map (φ k).symm) (i, b))
      have he : φ k (((β (σ k)).map (φ k).symm).endPoint (i, b)).proj.1 =
          ((β (σ k)).endPoint (i, b)).proj.1 := (φ k).apply_symm_apply _
      rw [he] at hmem
      exact hmem
  rw [key, key, e]

end Canon.SurfaceGluing

end
