import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.NormalSystem.Motion
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.MotionIsotopy
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.NormalSystem

/-!
# Crossing numbers determine a normal diagram

The shadow of a diagram in normal position is a normal curve system, and its numbers of points on
the edges are the crossing numbers. Motions carry normal systems with equal numbers onto each
other, so positively ordered normal diagrams with equal crossing numbers are isotopic.

## Main results

* `Canon.SurfaceGluing.IsNormal.isIsotopic_of_crossingCount_eq`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.SurfaceGluing

open Skein

variable {S : MarkedSurface} {G : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}
  {α α' : Tangle S.punctured} {β β' : ∀ k, Tangle (G.piece k).punctured}

/-- The points of the shadow on an edge are counted by the crossing number. -/
lemma ncard_shadow_inter_inner (α : Tangle S.punctured) (e : Fin T.numEdges) :
    (Subtype.val '' (Prod.fst '' α.image) ∩ (T.edge e).inner).ncard = T.crossingCount α e := by
  rw [image_image]
  rfl

/-- Positively ordered normal diagrams with equal crossing numbers are isotopic when every boundary
circle has a marked point. -/
theorem IsNormal.isIsotopic_of_crossingCount_eq (htri : ∀ k, (G.piece k).IsIdealTriangle)
    (hG : G.IsCompatible T Tp π)
    (hb : ∀ x ∈ S.boundary, ∃ p ∈ S.marked, p ∈ connectedComponentIn S.boundary x)
    (h : G.IsNormal Tp α β) (h' : G.IsNormal Tp α' β') (hp : α.IsPositivelyOrdered)
    (hp' : α'.IsPositivelyOrdered) (hc : T.crossingCount α = T.crossingCount α') :
    α.IsIsotopic α' := by
  obtain ⟨Φ, hΦ, h0, h1, -, -⟩ := (h.isNormalSystem htri hG).exists_motion
    (h'.isNormalSystem htri hG)
    fun e => by rw [ncard_shadow_inter_inner, ncard_shadow_inter_inner, hc]
  refine Tangle.isIsotopic_of_motion hb h.isEmbeddedDiagram h'.isEmbeddedDiagram hp hp' hΦ h0
    fun x => ?_
  rw [← h1]
  exact (Φ 1).injective.mem_set_image

end Canon.SurfaceGluing

end
