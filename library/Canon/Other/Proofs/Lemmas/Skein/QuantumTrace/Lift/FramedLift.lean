import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.LiftExtension
import Canon.Other.Proofs.Lemmas.Manifold.TangentLift
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LocalRelations.Column
import Canon.Other.Proofs.Lemmas.Skein.StatedCharacter.GluedSigns
import Mathlib.Analysis.Convex.PathConnected

/-!
# Lifts of framed curves and surfaces to the pieces

A smooth map into the framed points of a cut surface that sends a convex dense part of its domain
off the cuts lifts smoothly to one piece, up to the cuts.

## Main results

* `Canon.SurfaceGluing.exists_framed_lift`: the lift.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.SurfaceGluing

open Skein

variable {S : MarkedSurface} (G : SurfaceGluing S)

/-- Framed points over a convex domain whose dense convex part lies off the cuts lift smoothly to
one piece. -/
theorem exists_framed_lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K O : Set E}
    (hK : UniqueDiffOn ℝ K) (hOK : O ⊆ K) (hdense : K ⊆ closure O) (hO : Convex ℝ O)
    (hne : O.Nonempty) {w : E → FramedPoint S.punctured}
    (hw : ContMDiffOn 𝓘(ℝ, E) thickeningModel.tangent ∞ w K)
    (hoff : ∀ p ∈ O, (w p).proj.1 ∈ G.offCut) :
    ∃ k, ∃ a : E → FramedPoint (G.piece k).punctured,
      ContMDiffOn 𝓘(ℝ, E) thickeningModel.tangent ∞ a K ∧
      ∀ p ∈ K, G.framedProj k (a p) = w p := by
  classical
  have hwp : ContMDiffOn 𝓘(ℝ, E) thickeningModel ∞ (fun p => (w p).proj) K :=
    (Bundle.contMDiff_proj (IB := thickeningModel)
      (TangentSpace thickeningModel : S.punctured × ℝ → Type _)).comp_contMDiffOn hw
  have hf : ContMDiffOn 𝓘(ℝ, E) (𝓡∂ 2) ∞ (fun p => (w p).proj.1) K :=
    contMDiff_fst.comp_contMDiffOn hwp
  obtain ⟨k, g, hgc, hg⟩ := G.exists_lift_extend hOK hdense hO.isPreconnected hne
    (fun x _ U hU => by
      obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
      exact ⟨_, Metric.ball_mem_nhds x hr, hrU, ((convex_ball x r).inter hO).isPreconnected⟩)
    hf.continuousOn hoff
  have hgs : ContMDiffOn 𝓘(ℝ, E) (𝓡∂ 2) ∞ g K := G.contMDiffOn_lift hK hf hgc hg
  have hlift : ∀ p, ∃ q : FramedPoint (G.piece k).punctured, q.proj = (g p, (w p).proj.2) ∧
      (p ∈ K → G.framedProj k q = w p) := fun p => by
    by_cases hp : p ∈ K
    · obtain ⟨q, hq, hq'⟩ := exists_framedProj_eq_over (w p) k (g p) (hg p hp)
      exact ⟨q, hq, fun _ => hq'⟩
    · exact ⟨⟨(g p, (w p).proj.2), 0⟩, rfl, fun h => absurd h hp⟩
  choose a hap haf using hlift
  refine ⟨k, a, contMDiffOn_tangent_of_tangentMap (f := G.thickProj k)
    ((G.proj_contMDiff k).prodMap contMDiff_id) (fun x => ?_) ?_ (hw.congr fun p hp => haf p hp),
    haf⟩
  · rw [G.mfderiv_thickProj k x, mfderiv_id]
    exact (G.proj_orientation k x.1).bijective.prodMap bijective_id
  · exact (hgs.prodMk (contMDiff_snd.comp_contMDiffOn hwp)).congr fun p _ => hap p

end Canon.SurfaceGluing

end
