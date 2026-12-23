import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.Picture

/-!
# Pictures of ribbon graphs with the same pieces

The picture of a ribbon graph does not see the numbering of its pieces.

## Main statements

* `Canon.EmbeddedRibbonGraph.HasPieces.ofGraph_eq`: graphs with the same pieces have one picture.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.EmbeddedRibbonGraph

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- Strands that agree on their parameters give the same part of a picture. -/
lemma strandRibbon_congr {b b' : ℝ → TangentBundle I M} {D : Set ℝ}
    (h : ∀ t ∈ D, b' t = b t) (k : κ) :
    Skein.RibbonPicture.strandRibbon b' D k = Skein.RibbonPicture.strandRibbon b D k := by
  have hp : ∀ t ∈ D, (b' t).proj = (b t).proj := fun t ht =>
    congrArg (fun q : TangentBundle I M => q.proj) (h t ht)
  have hv : ∀ t ∈ D, (mfderivWithin 𝓘(ℝ) I (fun u => (b' u).proj) D t (1 : ℝ) : E) =
      mfderivWithin 𝓘(ℝ) I (fun u => (b u).proj) D t (1 : ℝ) := fun t ht =>
    congrArg (fun L : ℝ →L[ℝ] E => L 1) (mfderivWithin_congr (fun u hu => hp u hu) (hp t ht))
  have key : ∀ t ∈ D, ∀ r : ℝ, ((b' t, ⟨(b' t).proj,
      r • (mfderivWithin 𝓘(ℝ) I (fun u => (b' u).proj) D t (1 : ℝ) : E)⟩, k) :
        Skein.RibbonPoint κ I M) = (b t, ⟨(b t).proj,
      r • (mfderivWithin 𝓘(ℝ) I (fun u => (b u).proj) D t (1 : ℝ) : E)⟩, k) := fun t ht r =>
    Prod.ext (h t ht) (Prod.ext (Bundle.TotalSpace.ext (hp t ht)
      (heq_of_eq (congrArg (r • ·) (hv t ht)))) rfl)
  exact Set.ext fun d => exists_congr fun t => and_congr_right fun ht => exists_congr fun r =>
    and_congr_right fun _ => Eq.congr_right (key t ht r)

/-- Graphs with the same pieces have the same picture. -/
lemma HasPieces.ofGraph_eq {S T : EmbeddedRibbonGraph κ Coupon I M}
    (h : S.HasPieces T T.loop T.edge T.coupon) :
    Skein.RibbonPicture.ofGraph S = Skein.RibbonPicture.ofGraph T := by
  obtain ⟨eL, eE, eC, hl, he, hc, hL, hE, hC⟩ := h
  refine Prod.ext ?_ ?_
  · refine ((Skein.RibbonPicture.ribbons_ofGraph S).trans ?_).trans
      (Skein.RibbonPicture.ribbons_ofGraph T).symm
    refine ((eL.sumCongr eE).surjective.iUnion_comp _).symm.trans (iUnion_congr fun e => ?_)
    rcases e with i | i
    · show Skein.RibbonPicture.strandRibbon (S.loop (eL i)) univ (S.loopColour (eL i)) = _
      rw [hl i]
      exact strandRibbon_congr (fun t _ => hL i t) _
    · show Skein.RibbonPicture.strandRibbon (S.edge (eE i)) (Icc 0 1) (S.edgeColour (eE i)) = _
      rw [he i]
      exact strandRibbon_congr (hE i) _
  · refine (eC.surjective.range_comp _).symm.trans (congrArg range (funext fun c => ?_))
    exact Prod.ext (funext fun p => hC c p p.2) (hc c)

end Canon.EmbeddedRibbonGraph

end
