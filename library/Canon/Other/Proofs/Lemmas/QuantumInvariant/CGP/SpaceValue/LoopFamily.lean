import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Basic
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.UnionIsotopy

/-!
# Loops moved through framed links off a graph

A smooth family of framed links that never meets a graph in space gives an isotopy of the graph
with these loops added.

## Main results

* `Canon.SpaceRibbonGraph.withLoops_isIsotopic_of_family`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.SpaceRibbonGraph

variable {r : ℕ} [r.AtLeastTwo]

/-- A smooth family of framed links off the graph joins the graphs with the first and the last
link added. -/
theorem withLoops_isIsotopic_of_family (G : SpaceRibbonGraph r)
    {L L' : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (β : Fin L.numComponents → ℝ × ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (e : Fin L.numComponents ≃ Fin L'.numComponents)
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3).tangent ∞ (β i))
    (hband : ∀ s, IsFramedLinkBand fun i t => β i (s, t))
    (h0 : ∀ i t, β i (0, t) = L.band i t) (h1 : ∀ i t, β i (1, t) = L'.band (e i) t)
    (hoff : ∀ s i t, (β i (s, t)).proj ∉ G.1.image)
    (c : Fin L.numComponents → UnrolledWeightModule r) (hd : Disjoint L.image G.1.image)
    (hd' : Disjoint L'.image G.1.image) :
    (G.withLoops L c hd).IsIsotopic (G.withLoops L' (c ∘ e.symm) hd') := by
  let Ls : ℝ → FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) := fun s =>
    ⟨L.numComponents, fun i t => β i (s, t), hband s⟩
  have hds : ∀ s, Disjoint (Ls s).image G.1.image := fun s => by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
    exact hoff s i t
  have hG := EmbeddedRibbonGraph.hasPieces_self G.1
  have hL : ∀ (M : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (f : Fin L.numComponents ≃ Fin M.numComponents)
      (l : Fin L.numComponents → ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))),
        (∀ i t, M.band (f i) t = l i t) →
      ((M.toRibbonGraph (c ∘ f.symm) : ClosedEmbeddedRibbonGraph _
          (CouponColour (UnrolledWeightModule r)) (𝓡 3) (EuclideanSpace ℝ (Fin 3))).1).HasPieces
        (L.toRibbonGraph c).1 l (fun i => i.elim0) (fun i => i.elim0) := fun M f l h =>
    ⟨f, Equiv.refl _, Equiv.refl _, fun i => congrArg c (f.symm_apply_apply i), fun i => i.elim0,
      fun i => i.elim0, h, fun i => i.elim0, fun i => i.elim0⟩
  have hd₀ : Disjoint (L.toRibbonGraph (Coupon := CouponColour (UnrolledWeightModule r)) c).1.image
      G.1.image := hd.mono_left (FramedLink.image_toRibbonGraph L c).le
  refine .rel _ _ ⟨fun i => Sum.elim β (fun j p => G.1.loop j p.2) (finSumFinEquiv.symm i),
    fun i => Sum.elim (fun j : Fin 0 => j.elim0) (fun j p => G.1.edge j p.2)
      (finSumFinEquiv.symm i),
    fun i => Sum.elim (fun j : Fin 0 => j.elim0) (fun j p => G.1.coupon j p.2)
      (finSumFinEquiv.symm i),
    fun i => ?_, fun i => ?_, fun i => ?_, fun s => ?_, fun i t => ?_, fun i t ht => ?_,
    fun i p hp => ?_, ?_⟩
  · show ContMDiff _ _ _ (Sum.elim _ _ (finSumFinEquiv.symm i))
    rcases finSumFinEquiv.symm i with j | j
    exacts [hs j, (G.1.isFramedLinkBand.smooth j).comp contDiff_snd.contMDiff]
  · show ContMDiffOn _ _ _ (Sum.elim _ _ (finSumFinEquiv.symm i)) _
    rcases finSumFinEquiv.symm i with j | j
    exacts [j.elim0, (G.1.smooth_edge j).comp contDiff_snd.contMDiff.contMDiffOn fun _ hp => hp.2]
  · show ContMDiff _ _ _ (Sum.elim _ _ (finSumFinEquiv.symm i))
    rcases finSumFinEquiv.symm i with j | j
    exacts [j.elim0, (G.1.smooth_coupon j).comp contDiff_snd.contMDiff]
  · refine ⟨G.withLoops (Ls s) c (hds s), ?_⟩
    exact ((hL (Ls s) (Equiv.refl _) _ fun _ _ => rfl).union hG
      ((hds s).mono_left (FramedLink.image_toRibbonGraph (Ls s) c).le) hd₀).congr
      (fun i t => (EmbeddedRibbonGraph.sumElim_apply_eq_append (fun _ => by rfl) (fun _ => by rfl)
        i).symm)
      (fun i t _ => EmbeddedRibbonGraph.sumElim_apply_congr (fun j => j.elim0) (fun _ => by rfl) i)
      (fun i p _ => EmbeddedRibbonGraph.sumElim_apply_congr (fun j => j.elim0) (fun _ => by rfl) i)
  · exact EmbeddedRibbonGraph.sumElim_apply_eq_append (fun j => by exact h0 j t) (fun _ => by rfl) i
  · exact EmbeddedRibbonGraph.sumElim_apply_congr (fun j => j.elim0) (fun _ => by rfl) i
  · exact EmbeddedRibbonGraph.sumElim_apply_congr (fun j => j.elim0) (fun _ => by rfl) i
  · exact ((hL L' e _ fun i t => (h1 i t).symm).union hG
      (hd'.mono_left (FramedLink.image_toRibbonGraph L' _).le) hd₀).congr
      (fun i t => (EmbeddedRibbonGraph.sumElim_apply_eq_append (fun _ => by rfl) (fun _ => by rfl)
        i).symm)
      (fun i t _ => EmbeddedRibbonGraph.sumElim_apply_congr (fun j => j.elim0) (fun _ => by rfl) i)
      (fun i p _ => EmbeddedRibbonGraph.sumElim_apply_congr (fun j => j.elim0) (fun _ => by rfl) i)

end Canon.SpaceRibbonGraph

end
