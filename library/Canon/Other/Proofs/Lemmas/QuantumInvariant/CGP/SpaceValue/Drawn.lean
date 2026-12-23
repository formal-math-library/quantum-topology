import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Invariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Motion
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.UnionIsotopy
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Substitution
import Canon.Other.Proofs.QuantumInvariant.CGP.Presentation

/-!
# The value of a depicted link and graph

A diagram of a framed link and a graph in its complement has the value of the graph with
the link as loops: a renormalised value of the diagram with colours given to the components is the
value of the graph with these colours on the loops.

## Main results

* `Canon.SurgeryRibbonDiagram.Depicts.disjoint`
* `Canon.SurgeryRibbonDiagram.Depicts.hasValue_withLoops`
* `Canon.valueWithLoops_eq_of_depicts`
-/

noncomputable section

open CategoryTheory Set
open scoped Manifold ContDiff

namespace Canon

open UnrolledWeightModule Skein

variable {r : ℕ} [r.AtLeastTwo]

/-- A box between ends, read between equal ends, gives the same label. -/
private lemma couponLabel_eqToHom {s s' t t' : List (TangleEnd (UnrolledWeightModule r))}
    (hs : s' = s) (ht : t' = t) (box : CouponColour (UnrolledWeightModule r) s t) :
    (⟨s', t', eqToHom (congrArg (endsObject id) hs) ≫ box ≫
        eqToHom (congrArg (endsObject id) ht.symm)⟩ :
      CouponLabel (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))) =
      ⟨s, t, box⟩ := by
  subst hs ht
  simp

namespace SurgeryRibbonDiagram.Depicts

variable {D : SurgeryRibbonDiagram r} {L : SpatialFramedLink}
  {num : Fin L.numComponents ≃ Fin D.numSurgery}
  {T : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
    (𝓡 3) (EuclideanSpace ℝ (Fin 3))}

/-- The link avoids the graph. -/
theorem disjoint (h : D.Depicts L num T) : Disjoint L.toLink.image T.image := by
  obtain ⟨-, G, -, ⟨eL, eE, eC, -, -, -, hl, he, hc⟩, -⟩ := h
  refine disjoint_left.2 fun p hL hT => ?_
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hL
  have hi : (G.1.loop (eL (.inl i)) t).proj = L.curve i t := by rw [hl]; rfl
  rcases hT with hT | hT
  · obtain ⟨e, s, hse, hp⟩ := mem_iUnion.1 hT
    rcases e with j | j
    · have hj : (G.1.loop (eL (.inr j)) s).proj = (T.loop j s).proj := by rw [hl]; rfl
      cases eL.injective
        (G.1.isFramedLinkBand.injective _ _ s t (hj.trans (hp.trans hi.symm))).1
    · have hj : (G.1.edge (eE j) s).proj = (T.edge j s).proj := by rw [he j s hse]
      exact G.1.loop_ne_edge _ _ t s hse (hi.trans (hp.symm.trans hj.symm))
  · obtain ⟨c, u, hu, hp⟩ := mem_iUnion.1 hT
    exact G.1.loop_notMem_coupon _ t (eC c) ⟨u, hu, by rw [hc c u hu, hp, hi]⟩

/-- A renormalised value of the diagram with colours on the components is a value of the graph
with the link as loops of these colours. -/
theorem hasValue_withLoops (h : D.Depicts L num T)
    (c : Fin L.numComponents → UnrolledWeightModule r) {x : ℂ}
    (hx : IsProjectiveRenormalizedValue r (D.colour (c ∘ num.symm)) x)
    (hd : Disjoint L.toFramedLink.image T.image) :
    (SpaceRibbonGraph.withLoops ⟨T, h.1⟩ L.toFramedLink c hd).HasValue x := by
  obtain ⟨h0, G, G', ⟨eL, eE, eC, hlc, hec, hcc, hl, he, hc⟩, hiso, hdr⟩ := h
  let f : Fin D.numSurgery ⊕ UnrolledWeightModule r → UnrolledWeightModule r :=
    Sum.elim (c ∘ num.symm) id
  refine ⟨G'.substitute f (D.colourCoupon (c ∘ num.symm)), D.colour (c ∘ num.symm), ?_, ?_, hx⟩
  · refine .trans _ _ _ (.rel _ _ (ClosedEmbeddedRibbonGraph.IsotopyStep.of_hasPieces ?_))
      hiso.substitute
    let eE' : Fin (0 + T.numEdges) ≃ Fin G.1.numEdges := (finCongr (zero_add _)).trans eE
    let eC' : Fin (0 + T.numCoupons) ≃ Fin G.1.numCoupons := (finCongr (zero_add _)).trans eC
    have hn : ∀ {n : ℕ} (j : Fin n), finCongr (zero_add n) (Fin.natAdd 0 j) = j := fun j =>
      Fin.ext (by simp)
    refine ⟨finSumFinEquiv.symm.trans eL, eE', eC', Fin.addCases (fun i => ?_) fun i => ?_,
      Fin.addCases (fun i => i.elim0) fun i => ?_, Fin.addCases (fun i => i.elim0) fun i => ?_,
      Fin.addCases (fun i t => ?_) fun i t => ?_, Fin.addCases (fun i => i.elim0) fun i t ht => ?_,
      Fin.addCases (fun i => i.elim0) fun i q hq => ?_⟩
    · show f (G.1.loopColour (eL (finSumFinEquiv.symm (Fin.castAdd _ i)))) =
        Fin.append c T.loopColour (Fin.castAdd _ i)
      erw [finSumFinEquiv_symm_apply_castAdd, hlc, Fin.append_left]
      exact congrArg c (num.symm_apply_apply i)
    · show f (G.1.loopColour (eL (finSumFinEquiv.symm (Fin.natAdd _ i)))) =
        Fin.append c T.loopColour (Fin.natAdd _ i)
      rw [finSumFinEquiv_symm_apply_natAdd, hlc]
      simp [f]
    · show f (G.1.edgeColour (eE (finCongr _ (Fin.natAdd 0 i)))) =
        Sum.elim Fin.elim0 T.edgeColour (finSumFinEquiv.symm (Fin.natAdd 0 i))
      rw [hn, hec, finSumFinEquiv_symm_apply_natAdd]
      rfl
    · show CouponLabel.mapColours f (D.colourCoupon _) (G.1.label
      (eC (finCongr _ (Fin.natAdd 0 i))))
        = Sum.elim (fun k : Fin 0 => k.elim0) T.label (finSumFinEquiv.symm (Fin.natAdd 0 i))
      rw [hn, hcc, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr]
      exact couponLabel_eqToHom (D.map_elim_map_inr _ _) (D.map_elim_map_inr _ _) _
    · show G.1.loop (eL (finSumFinEquiv.symm (Fin.castAdd _ i))) t =
        Fin.append L.toFramedLink.band T.loop (Fin.castAdd _ i) t
      erw [finSumFinEquiv_symm_apply_castAdd, hl, Fin.append_left]
      rfl
    · show G.1.loop (eL (finSumFinEquiv.symm (Fin.natAdd _ i))) t =
        Fin.append L.toFramedLink.band T.loop (Fin.natAdd _ i) t
      rw [finSumFinEquiv_symm_apply_natAdd, hl, Fin.append_right]
      rfl
    · show G.1.edge (eE (finCongr _ (Fin.natAdd 0 i))) t =
        Sum.elim Fin.elim0 T.edge (finSumFinEquiv.symm (Fin.natAdd 0 i)) t
      rw [hn, he i t ht, finSumFinEquiv_symm_apply_natAdd]
      rfl
    · show G.1.coupon (eC (finCongr _ (Fin.natAdd 0 i))) q =
        Sum.elim Fin.elim0 T.coupon (finSumFinEquiv.symm (Fin.natAdd 0 i)) q
      rw [hn, hc i q hq, finSumFinEquiv_symm_apply_natAdd]
      rfl
  · rw [RibbonPicture.ofGraph_substitute]
    exact hdr.mapColours

end SurgeryRibbonDiagram.Depicts

/-- An extended renormalised value of a diagram of a link and a graph is the value of the
graph with the link coloured by the same combinations. -/
theorem valueWithLoops_eq_of_depicts (D : SurgeryRibbonDiagram r) (L : SpatialFramedLink)
    (num : Fin L.numComponents ≃ Fin D.numSurgery)
    (T : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hD : D.Depicts L num T) (Ω : Fin D.numSurgery → UnrolledWeightModule r →₀ ℂ) (y : ℂ)
    (hy : IsExtendedRenormalizedValue D.colour Ω y) :
    Disjoint L.toLink.image T.image ∧
      SpaceRibbonGraph.valueWithLoops ⟨T, hD.1⟩ L.toFramedLink (fun i => Ω (num i)) = y := by
  refine ⟨hD.disjoint, ?_⟩
  have hd : Disjoint L.toFramedLink.image T.image :=
    L.toFramedLink_image_eq.symm ▸ hD.disjoint
  obtain ⟨value, hvalue, rfl⟩ := hy
  rw [SpaceRibbonGraph.valueWithLoops, dif_pos hd]
  classical
  refine Finset.sum_bij' (fun c _ => c ∘ num.symm) (fun c _ => c ∘ num) (fun c hc => ?_)
    (fun c hc => ?_) (fun c _ => funext fun i => congrArg c (num.symm_apply_apply i))
    (fun c _ => funext fun i => congrArg c (num.apply_symm_apply i)) fun c hc => ?_
  · refine Fintype.mem_piFinset.2 fun i => ?_
    have := Fintype.mem_piFinset.1 hc (num.symm i)
    rwa [num.apply_symm_apply] at this
  · exact Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.1 hc (num i)
  · have hc' : c ∘ num.symm ∈ Fintype.piFinset fun i => (Ω i).support :=
      Fintype.mem_piFinset.2 fun i => by
        have := Fintype.mem_piFinset.1 hc (num.symm i)
        rwa [num.apply_symm_apply] at this
    rw [(hD.hasValue_withLoops c (hvalue _ hc') hd).value_eq]
    refine congrArg (· * _) (Fintype.prod_equiv num _ _ fun i => ?_)
    exact congrArg (fun v => Ω (num i) v) (congrArg c (num.symm_apply_apply i)).symm

end Canon

end
