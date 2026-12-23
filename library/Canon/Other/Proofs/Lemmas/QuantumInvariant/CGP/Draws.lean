import Canon.Other.Proofs.Lemmas.Knot.Tangle.DrawnGraphUnion
import Canon.Other.Proofs.Lemmas.Knot.Tangle.FlatteningIsotopy
import Canon.Other.Proofs.Lemmas.Knot.Tangle.RealisationColours
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.NumberedUnion
import Canon.Other.Proofs.QuantumInvariant.CGP.Presentation

/-!
# Exactly drawn links and graphs

A framed link and a graph in its complement that together cover exactly what a diagram draws in
space, framed parallel to its plane, are depicted by it: a linear motion takes them to a drawing.

## Main definitions

* `Canon.SurgeryRibbonDiagram.Draws`

## Main results

* `Canon.SurgeryRibbonDiagram.Draws.disjoint`
* `Canon.SurgeryRibbonDiagram.Draws.depicts`
-/

noncomputable section

open CategoryTheory Set
open scoped Manifold ContDiff

namespace Canon.SurgeryRibbonDiagram

variable {r : ℕ} [r.AtLeastTwo]

/-- The diagram draws the framed link `L`, its components numbered by `num`, and the graph `T`
in its complement, both framed parallel to the plane. -/
def Draws (D : SurgeryRibbonDiagram r) (L : SpatialFramedLink)
    (num : Fin L.numComponents ≃ Fin D.numSurgery)
    (T : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (𝓡 3) (EuclideanSpace ℝ (Fin 3))) : Prop :=
  T.numEnds = 0 ∧ T.IsPlaneFramed ∧
    (∀ i t, L.framing i t = planeFraming (deriv (L.curve i) t)) ∧
    {q | ∃ i t, q = (Sum.inl (num i), L.curve i t, directionOf (deriv (L.curve i) t))} ∪
        Prod.map Sum.inr id '' T.drawnStrands = D.diagram.drawnStrands ∧
    Prod.map (GraphCoupon.label D.numSurgery) id '' T.drawnCoupons = D.diagram.drawnCoupons

namespace Draws

variable {D : SurgeryRibbonDiagram r} {L : SpatialFramedLink}
  {num : Fin L.numComponents ≃ Fin D.numSurgery}
  {T : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
    (𝓡 3) (EuclideanSpace ℝ (Fin 3))}

/-- The link that a diagram draws avoids the drawn graph. -/
theorem disjoint (h : D.Draws L num T) : Disjoint L.toLink.image T.image := by
  obtain ⟨-, -, -, hs, hc⟩ := h
  refine disjoint_left.2 fun p hL hT => ?_
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hL
  have hq : ((Sum.inl (num i) : Fin D.numSurgery ⊕ UnrolledWeightModule r), L.curve i t,
      directionOf (deriv (L.curve i) t)) ∈ D.diagram.drawnStrands :=
    hs ▸ .inl ⟨i, t, rfl⟩
  rcases hT with hT | hT
  · obtain ⟨e, s, hse, hp⟩ := mem_iUnion.1 hT
    have hq' : ((Sum.inr (T.strandColour e) : Fin D.numSurgery ⊕ UnrolledWeightModule r),
        T.curve e s, directionOf (T.velocity e s)) ∈ D.diagram.drawnStrands :=
      hs ▸ .inr ⟨_, ⟨e, s, hse, rfl⟩, rfl⟩
    cases SlicedTangle.colour_eq_of_point_eq hq hq' hp.symm
  · obtain ⟨e, u, hu, hp⟩ := mem_iUnion.1 hT
    have hd : (GraphCoupon.label D.numSurgery (T.label e),
        fun v : Icc (0 : ℝ × ℝ) 1 => T.coupon e v) ∈ D.diagram.drawnCoupons :=
      hc ▸ ⟨(T.label e, fun v : Icc (0 : ℝ × ℝ) 1 => T.coupon e v), ⟨e, rfl⟩, rfl⟩
    obtain ⟨k, x, hx, hg, hb⟩ := hd
    obtain ⟨a, ha, he⟩ := SlicedTangle.colour_mem_of_point_eq_couponBox hq hx hg hu
      (hp.symm.trans (hb ⟨u, hu⟩))
    rcases List.mem_append.1 ha with ha | ha <;>
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha <;>
      cases he

/-- What a diagram draws exactly it depicts. -/
theorem depicts (h : D.Draws L num T) : D.Depicts L num T := by
  have hdis := h.disjoint
  obtain ⟨h0, hT, hL, hs, hc⟩ := h
  let T₀ : ClosedEmbeddedRibbonGraph (UnrolledWeightModule r)
    (CouponColour (UnrolledWeightModule r)) (𝓡 3) (EuclideanSpace ℝ (Fin 3)) := ⟨T, h0⟩
  set T' := ClosedEmbeddedRibbonGraph.substitute
    (Sum.inr : UnrolledWeightModule r → Fin D.numSurgery ⊕ UnrolledWeightModule r)
    (fun {_ _} b => GraphCoupon.mk (n := D.numSurgery) b) T₀ with hT'
  set A := L.toFramedLink.toRibbonGraph
    (Coupon := GraphCoupon D.numSurgery (CouponColour (UnrolledWeightModule r)))
    (fun i => (Sum.inl (num i) : Fin D.numSurgery ⊕ UnrolledWeightModule r)) with hA
  have hd : Disjoint A.1.image T'.1.image := by
    refine disjoint_left.2 fun p hp => disjoint_left.1 hdis ?_
    rw [hA, FramedLink.image_toRibbonGraph] at hp
    obtain ⟨_, hq, rfl⟩ := hp
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq
    exact mem_iUnion.2 ⟨i, t, rfl⟩
  set G := L.numberedUnion num T₀ hdis with hG
  have hpf : G.1.IsPlaneFramed :=
    (L.isPlaneFramed_toRibbonGraph (fun i => Sum.inl (num i)) hL).union (S := T'.1)
      (fun e t ht => by rcases e with e | e
                        exacts [hT (.inl e) t ht, hT (.inr e) t ht]) hd
  have hstrands : G.1.drawnStrands = D.diagram.drawnStrands := by
    refine (EmbeddedRibbonGraph.drawnStrands_union _ _ hd).trans ?_
    erw [hA, L.drawnStrands_toRibbonGraph, ← hs]
    refine congrArg₂ (· ∪ ·) rfl (Set.ext fun q => ⟨?_, ?_⟩)
    · rintro ⟨e, t, ht, rfl⟩
      refine ⟨_, ⟨e, t, ht, rfl⟩, ?_⟩
      rcases e with e | e <;> rfl
    · rintro ⟨_, ⟨e, t, ht, rfl⟩, rfl⟩
      refine ⟨e, t, ht, ?_⟩
      rcases e with e | e <;> rfl
  have hcoupons : G.1.drawnCoupons = D.diagram.drawnCoupons := by
    refine (EmbeddedRibbonGraph.drawnCoupons_union _ _ hd).trans ?_
    erw [hA, L.drawnCoupons_toRibbonGraph, empty_union, ← hc]
    exact range_comp (Prod.map (GraphCoupon.label D.numSurgery) id)
      fun c => (T.label c, fun p : Icc (0 : ℝ × ℝ) 1 => T.coupon c p)
  obtain ⟨W, N, hF⟩ := SlicedTangle.exists_flattens hpf hstrands hcoupons
  obtain ⟨G', hiso, hpic⟩ :=
    SlicedTangle.exists_isIsotopic_flatPicture G hF.width_pos hF.height_pos
  exact ⟨h0, G, G', L.isUnionGraph_numberedUnion D num T₀ hdis, hiso,
    by rw [hpic]; exact hF.isDrawing⟩

end Draws

end Canon.SurgeryRibbonDiagram

end
