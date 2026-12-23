import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.UnionIsotopy
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.AdaptedCollar
import Canon.Other.Proofs.Manifold.RibbonGraphCover

/-!
# Moving adapted ends

A collar with adapted ends stays one when it is shortened. The ends of a graph that covers an
adapted one along a map which carries collar to collar are adapted, and pieces that miss the
collar can be added to the graph.

## Main results

* `Canon.Bordism.HasAdaptedEnds.shrink`
* `Canon.Bordism.HasAdaptedEnds.of_strandsAlong_eq`
* `Canon.Bordism.HasAdaptedEnds.union_left`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Bordism

open Canon.Manifold

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {X X' Y : ClosedOrientedManifold 2} {B : Bordism X Y} {B' : Bordism X' Y}
  {G : EmbeddedRibbonGraph κ Coupon (collarModel 2) B.carrier}
  {G' : EmbeddedRibbonGraph κ Coupon (collarModel 2) B'.carrier} {P : EndPoints κ Y}

/-- A shortened collar has adapted ends if the collar has. -/
theorem HasAdaptedEnds.shrink (hB : B.HasAdaptedEnds G P) {δ : ℝ} (hδ : 0 < δ) :
    (hB.toHasStraightEnds.shrink hδ).recollar.HasAdaptedEnds G P := by
  have hs := hB.toHasStraightEnds.shrink hδ
  refine ⟨⟨hs.isOpenEmbedding, hs.isLocalDiffeomorph, hs.isOrientationReversing, fun _ => rfl,
    subset_rfl, hs.line_mem, hs.coupon_notMem, hs.loop_notMem, hs.strand⟩, fun e t ht j z h => ?_⟩
  refine (hB.framing e t ht j _ h).trans ?_
  show _ = mfderiv (collarModel 2) (collarModel 2) (B.outCollar ∘ Prod.map id (shrinkCoord δ))
    (P.point j, z) (P.vector j, (0 : EuclideanSpace ℝ (Fin 1)))
  rw [mfderiv_comp _ (B.isLocalDiffeomorph_outCollar.mdifferentiable (by simp) _)
    ((hasMFDerivAt_prodShrink hδ _ _).mdifferentiableAt),
    (hasMFDerivAt_prodShrink hδ _ _).mfderiv]
  show differential (collarModel 2) (collarModel 2) B.outCollar _ (P.vector j, 0) =
    differential (collarModel 2) (collarModel 2) B.outCollar _
      (P.vector j, mfderiv (𝓡∂ 1) (𝓡∂ 1) (shrinkCoord δ) z 0)
  rw [map_zero]
  rfl

/-- A graph covering an adapted one along a map, injective where it matters, that takes the
outgoing collar to the collar has adapted ends. -/
theorem HasAdaptedEnds.of_strandsAlong_eq (hB : B'.HasAdaptedEnds G' P) {f : B.carrier → B'.carrier}
    (hc : ∀ q, f (B.outCollar q) = B'.outCollar q) {V : Set B.carrier}
    (hV : range B.outCollar ⊆ V) (hGV : G.image ⊆ V) (hinj : InjOn f V)
    (hf : ∀ p ∈ V, MDifferentiableAt (collarModel 2) (collarModel 2) f p ∧
      Injective (differential (collarModel 2) (collarModel 2) f p))
    (hG : EmbeddedRibbonGraph.IsCarriedBy f G G')
    (hs : G.strandsAlong (collarModel 2) f univ = G'.strandsAlong (collarModel 2) id univ)
    (hcp : G.couponsAlong f = G'.couponsAlong id) : B.HasAdaptedEnds G P := by
  have hd : ∀ q w, (differential (collarModel 2) (collarModel 2) B'.outCollar q w :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
      differential (collarModel 2) (collarModel 2) f (B.outCollar q)
        (differential (collarModel 2) (collarModel 2) B.outCollar q w) := fun q w => by
    have e := mfderiv_comp q (hf _ (hV (mem_range_self q))).1
      (B.isLocalDiffeomorph_outCollar.mdifferentiable (by simp) q)
    rw [show f ∘ B.outCollar = B'.outCollar from funext hc] at e
    exact DFunLike.congr_fun e w
  have hr : ∀ p, p ∈ range B.outCollar → f p ∈ range B'.outCollar := by
    rintro _ ⟨q, rfl⟩
    exact ⟨q, (hc q).symm⟩
  have hpt : ∀ {p}, p ∈ V → ∀ q, f p = B'.outCollar q → p = B.outCollar q := fun hp q h =>
    hinj hp (hV (mem_range_self q)) (h.trans (hc q).symm)
  have hmem : ∀ e, ∀ t ∈ G.domain e, G.curve e t ∈ V := fun e t ht =>
    hGV (.inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩))
  -- what a point of a strand in the collar covers
  have key : ∀ e, ∀ t ∈ G.domain e, ∃ e', ∃ t' ∈ G'.domain e',
      f (G.curve e t) = G'.curve e' t' ∧ G.strandColour e = G'.strandColour e' ∧
      (differential (collarModel 2) (collarModel 2) f (G.curve e t) (G.band e t).2 :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = (G'.band e' t').2 ∧
      ∃ a : ℝ, 0 < a ∧ (differential (collarModel 2) (collarModel 2) f (G.curve e t)
        (G.velocity e t) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
          a • G'.velocity e' t' := by
    intro e t ht
    obtain ⟨e', t', ht', -, he⟩ := hs.subset ⟨e, t, ht, mem_univ _, rfl⟩
    simp only [differential, mfderiv_id, Prod.mk.injEq] at he
    obtain ⟨hcol, hband, hray⟩ := he
    obtain ⟨hproj, hvec⟩ := Bundle.TotalSpace.mk.injEq .. ▸ hband
    refine ⟨e', t', ht', hproj, hcol, eq_of_heq hvec, ?_⟩
    obtain ⟨a, ha, hv⟩ := hray.subset ⟨1, mem_Ioi.2 one_pos, rfl⟩
    exact ⟨a, ha, ((one_smul ℝ _).symm.trans hv.symm :)⟩
  refine ⟨⟨B.isOpenEmbedding_outCollar, B.isLocalDiffeomorph_outCollar,
    B.isOrientationReversing_outCollar, fun _ => rfl, subset_rfl, fun j z => ?_,
    fun k p hp h => ?_, fun l t h => ?_, fun e t ht h => ?_⟩, fun e t ht j z h => ?_⟩
  · obtain ⟨p, hp, hpe⟩ := hG.image_eq.ge (hB.line_mem j z)
    exact hpt (hGV hp) _ hpe ▸ hp
  · obtain ⟨k', hk'⟩ := hcp.subset ⟨k, rfl⟩
    refine hB.coupon_notMem k' p hp ?_
    rw [show G'.coupon k' p = f (G.coupon k p) from congrFun (congrArg Prod.snd hk') ⟨p, hp⟩]
    exact hr _ h
  · obtain ⟨eL, -, -, -, -, -, -, hL, -⟩ := hG
    obtain ⟨ρ, F, hF, -⟩ := hL l
    exact hB.loop_notMem (eL l) (ρ.toFun t) ((hF.1 t (mem_univ t)).symm ▸ hr _ h :)
  · obtain ⟨e', t', ht', hproj, hcol, -, a, ha, hv⟩ := key e t ht
    obtain ⟨j, z, w, hline, hcol', hvel, hw⟩ := hB.strand e' t' ht' (hproj ▸ hr _ h)
    have hp : G.curve e t = B.outCollar (P.point j, z) :=
      hpt (hmem e t ht) _ (hproj.trans hline)
    refine ⟨j, z, a • w, hp, hcol.trans hcol', ?_, ?_⟩
    · refine (hf _ (hmem e t ht)).2 (hv.trans ?_)
      rw [hp, ← hd, hvel]
      exact (map_smul (differential (collarModel 2) (collarModel 2) B'.outCollar _) a _).symm.trans
        (congrArg _ (Prod.ext (smul_zero a) rfl))
    · show 0 < _ * (a * w 0)
      rw [mul_left_comm]
      exact mul_pos ha hw
  · obtain ⟨e', t', ht', hproj, -, hband, -⟩ := key e t ht
    refine (hf _ (hmem e t ht)).2 (hband.trans ?_)
    rw [hB.framing e' t' ht' j z (hproj.symm.trans ((congrArg f h).trans (hc _))), hd, h]

/-- Pieces missing the collar can be added to a graph with adapted ends. -/
theorem HasAdaptedEnds.union_left (hB : B.HasAdaptedEnds G P)
    (T : EmbeddedRibbonGraph κ Coupon (collarModel 2) B.carrier) (h : Disjoint T.image G.image)
    (hT : Disjoint T.image (range B.outCollar)) : B.HasAdaptedEnds (T.union G h) P := by
  have hTo : ∀ e, ∀ t ∈ T.domain e, T.curve e t ∉ range B.outCollar := fun e t ht hm =>
    disjoint_left.1 hT (.inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩)) hm
  -- the strands of the union that reach the collar are those of `G`
  have key : ∀ e, ∀ t ∈ (T.union G h).domain e, (T.union G h).curve e t ∈ range B.outCollar →
      ∃ e', t ∈ G.domain e' ∧ (T.union G h).curve e = G.curve e' ∧
        (T.union G h).band e = G.band e' ∧ (T.union G h).strandColour e = G.strandColour e' ∧
        (T.union G h).velocity e = G.velocity e' := by
    intro e t ht hm
    rcases e with i | i
    · induction i using Fin.addCases with
      | left i =>
        refine absurd ?_ (hTo (Sum.inl i) t (mem_univ t))
        show (T.loop i t).proj ∈ range B.outCollar
        rw [← Fin.append_left T.loop G.loop i]
        exact hm
      | right i =>
        have hb : (T.union G h).band (Sum.inl (Fin.natAdd _ i)) = G.band (Sum.inl i) :=
          Fin.append_right T.loop G.loop i
        have hc : (T.union G h).curve (Sum.inl (Fin.natAdd _ i)) = G.curve (Sum.inl i) :=
          congrArg (fun g : ℝ → TangentBundle (collarModel 2) B.carrier => fun u => (g u).proj) hb
        refine ⟨Sum.inl i, mem_univ t, hc, hb, Fin.append_right T.loopColour G.loopColour i, ?_⟩
        funext u
        exact congrArg (fun g : ℝ → B.carrier => (mfderivWithin 𝓘(ℝ) (collarModel 2) g univ u
          (1 : ℝ) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))) hc
    · obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i
      · refine absurd ?_ (hTo (Sum.inr i) t ht)
        show (T.edge i t).proj ∈ range B.outCollar
        have he : (T.union G h).edge (finSumFinEquiv (Sum.inl i)) = T.edge i :=
          congrArg (Sum.elim T.edge G.edge) (finSumFinEquiv.symm_apply_apply _)
        rw [← he]
        exact hm
      · have hb : (T.union G h).band (Sum.inr (finSumFinEquiv (Sum.inr i))) = G.band (Sum.inr i) :=
          congrArg (Sum.elim T.edge G.edge) (finSumFinEquiv.symm_apply_apply _)
        have hc : (T.union G h).curve (Sum.inr (finSumFinEquiv (Sum.inr i))) =
            G.curve (Sum.inr i) :=
          congrArg (fun g : ℝ → TangentBundle (collarModel 2) B.carrier => fun u => (g u).proj) hb
        refine ⟨Sum.inr i, ht, hc, hb,
          congrArg (Sum.elim T.edgeColour G.edgeColour) (finSumFinEquiv.symm_apply_apply _), ?_⟩
        funext u
        exact congrArg (fun g : ℝ → B.carrier => (mfderivWithin 𝓘(ℝ) (collarModel 2) g
          (Icc (0 : ℝ) 1) u (1 : ℝ) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))) hc
  refine ⟨⟨hB.isOpenEmbedding, hB.isLocalDiffeomorph, hB.isOrientationReversing, hB.face,
    hB.range_subset, fun j z => (EmbeddedRibbonGraph.image_union _ _ h).ge (.inr (hB.line_mem j z)),
    fun k p hp hm => ?_, fun l t hm => ?_, fun e t ht hm => ?_⟩, fun e t ht j z hz => ?_⟩
  · obtain ⟨k | k, rfl⟩ := finSumFinEquiv.surjective k
    · refine disjoint_left.1 hT (T.coupon_mem_image k hp) ?_
      rw [← show (T.union G h).coupon (finSumFinEquiv (Sum.inl k)) = T.coupon k from
        congrArg (Sum.elim T.coupon G.coupon) (finSumFinEquiv.symm_apply_apply _)]
      exact hm
    · refine hB.coupon_notMem k p hp ?_
      rw [← show (T.union G h).coupon (finSumFinEquiv (Sum.inr k)) = G.coupon k from
        congrArg (Sum.elim T.coupon G.coupon) (finSumFinEquiv.symm_apply_apply _)]
      exact hm
  · obtain ⟨e', ht', hc, -⟩ := key (Sum.inl l) t (mem_univ t) hm
    rcases e' with i | i
    · exact hB.loop_notMem i t (hc ▸ hm)
    · obtain ⟨j, z, -, hline, -⟩ := hB.strand _ t ht' (hc ▸ hm)
      refine (T.union G h).loop_ne_edge l (finSumFinEquiv (Sum.inr i)) t t ht' ?_
      show (T.union G h).curve (Sum.inl l) t = ((T.union G h).edge _ t).proj
      rw [hc, show (T.union G h).edge (finSumFinEquiv (Sum.inr i)) = G.edge i from
        congrArg (Sum.elim T.edge G.edge) (finSumFinEquiv.symm_apply_apply _)]
      rfl
  · obtain ⟨e', ht', hc, -, hcol, hv⟩ := key e t ht hm
    obtain ⟨j, z, w, hline, hcol', hvel, hw⟩ := hB.strand e' t ht' (hc ▸ hm)
    exact ⟨j, z, w, (congrFun hc t).trans hline, hcol.trans hcol', (congrFun hv t).trans hvel, hw⟩
  · obtain ⟨e', ht', hc, hb, -⟩ := key e t ht ⟨_, hz.symm⟩
    rw [congrFun hb t]
    exact hB.framing e' t ht' j z ((congrFun hc t).symm.trans hz)

end Canon.Bordism

end
