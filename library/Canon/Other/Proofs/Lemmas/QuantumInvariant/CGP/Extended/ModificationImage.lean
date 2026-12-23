import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.BrokenStrand
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.DoubleModification

/-!
# The points of a strand broken in a box

A graph that covers outside the box what the triple covers and inside what the diagram of two
coupons draws, with the coupons of both, covers the old points outside and the legs and squares
inside.

## Main results

* `Canon.ColouredTriple.image_diff_of_eq`
* `Canon.ColouredTriple.IsModificationBox.mem_image_iff_of_eq`
-/

noncomputable section

open CategoryTheory Set Function
open scoped Manifold ContDiff

namespace Canon.ColouredTriple

open ModifiedStrand

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] {X : ColouredTriple r}
  {φ : E3 → X.manifold.carrier} {P V W : UnrolledWeightModule r}
  {f : CouponColour (UnrolledWeightModule r) [(P, true)] [(V, true), (W, true)]}
  {g : CouponColour (UnrolledWeightModule r) [(V, true), (W, true)] [(P, true)]}
  {G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
    (𝓡 3) X.manifold.carrier}

variable (h : X.IsModificationBox P φ)
  (hs : G.strandsAlong (𝓡 3) id (φ '' modificationBox) =
    placeStrand φ '' (modificationDiagram f g).drawnStrands)
  (hc : G.strandsAlong (𝓡 3) id (φ '' modificationBox)ᶜ =
    X.graph.strandsAlong (𝓡 3) id (φ '' modificationBox)ᶜ)
  (hk : G.couponsAlong id = X.graph.couponsAlong id ∪
    (fun q ↦ (q.1, φ ∘ q.2)) '' (modificationDiagram f g).drawnCoupons)

include hc hk in
/-- Outside the box the new graph covers the points that the old one covers. -/
theorem image_diff_of_eq :
    G.image \ φ '' modificationBox = X.graph.image \ φ '' modificationBox := by
  have hstr : ∀ {T T' : EmbeddedRibbonGraph (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r)) (𝓡 3) X.manifold.carrier},
      T.strandsAlong (𝓡 3) id (φ '' modificationBox)ᶜ ⊆
        T'.strandsAlong (𝓡 3) id (φ '' modificationBox)ᶜ →
      ∀ e, ∀ t ∈ T.domain e, T.curve e t ∉ φ '' modificationBox → T.curve e t ∈ T'.image := by
    intro T T' hTT e t ht hb
    obtain ⟨e', t', ht', -, hq⟩ := hTT ⟨e, t, ht, hb, rfl⟩
    exact .inl (mem_iUnion.2 ⟨e', t', ht', (congrArg (fun q => q.2.1.proj) hq).symm⟩)
  ext y
  constructor <;> rintro ⟨hy, hb⟩ <;> refine ⟨?_, hb⟩ <;> rcases hy with hy | hy
  · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hy
    exact hstr hc.subset e t ht hb
  · obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 hy
    rcases hk.subset ⟨k, rfl⟩ with ⟨k', hk⟩ | ⟨q, hq, hk⟩
    · exact .inr (mem_iUnion.2 ⟨k', p, hp, congrFun (congrArg Prod.snd hk) ⟨p, hp⟩⟩)
    · exact absurd ⟨q.2 ⟨p, hp⟩, drawnCoupons_mem_modificationBox f g hq _,
        congrFun (congrArg Prod.snd hk) ⟨p, hp⟩⟩ hb
  · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hy
    exact hstr hc.superset e t ht hb
  · obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨k', hk⟩ := hk.superset (.inl ⟨k, rfl⟩)
    exact .inr (mem_iUnion.2 ⟨k', p, hp, congrFun (congrArg Prod.snd hk) ⟨p, hp⟩⟩)

include h hs hk in
/-- In the box the new graph covers the legs and the squares of the two coupons. -/
theorem IsModificationBox.mem_image_iff_of_eq {x : E3} (hx : x ∈ boxNear 0) :
    boxCoordinates φ x ∈ G.image ↔
      (∃ q ∈ legs P (V) W 1, q.2.1 = x) ∨
        ∃ k, ∃ p ∈ Icc (0 : ℝ × ℝ) 1, ModifiedStrand.box k p = x := by
  have hmem : boxCoordinates φ x ∈ φ '' modificationBox :=
    ⟨_, sub_mem_modificationBox_iff.2 hx, rfl⟩
  have hdraw : (modificationDiagram f g).drawnStrands = legs P (V) W 0 :=
    drawnStrands_inserted f g
  have hinj := h.injective
  constructor
  · rintro (hy | hy)
    · obtain ⟨e, t, ht, he⟩ := mem_iUnion.1 hy
      obtain ⟨q, hq, hqe⟩ := hs.subset ⟨e, t, ht, he ▸ hmem, rfl⟩
      rw [hdraw] at hq
      refine .inl ⟨raise q, raise_legs P _ W ▸ mem_image_of_mem raise hq, ?_⟩
      have hp : φ q.2.1 = boxCoordinates φ x :=
        (congrArg (fun q => q.2.1.proj) hqe :).trans he
      rw [raise, hinj hp, sub_add_cancel]
    · obtain ⟨c, p, hp, he⟩ := mem_iUnion.1 hy
      rcases hk.subset ⟨c, rfl⟩ with ⟨c', hk⟩ | ⟨q, hq, hk⟩
      · refine absurd hmem (disjoint_left.1 (h.disjoint_coupon c') ?_)
        exact ⟨p, hp, (congrFun (congrArg Prod.snd hk) ⟨p, hp⟩).trans he⟩
      · obtain ⟨k, s, hs, -, hC⟩ := hq
        have hp' : x - !₂[0, 0, 1] = q.2 ⟨p, hp⟩ :=
          (hinj ((congrFun (congrArg Prod.snd hk) ⟨p, hp⟩ :).trans he)).symm
        rw [sub_eq_iff_eq_add, hC] at hp'
        rcases k with _ | _ | k
        · cases hs
          refine .inr ⟨0, p, hp, ?_⟩
          rw [hp']
          ext i; fin_cases i <;> simp [ModifiedStrand.box, SlicedTangle.couponBox]; ring
        · cases hs
          refine .inr ⟨1, p, hp, ?_⟩
          rw [hp']
          ext i; fin_cases i <;> simp [ModifiedStrand.box, SlicedTangle.couponBox]; ring
        · cases hs
  · rintro (⟨q, hq, rfl⟩ | ⟨k, p, hp, rfl⟩)
    · rw [raise_legs] at hq
      obtain ⟨q, hq, rfl⟩ := hq
      obtain ⟨e, t, ht, -, hqe⟩ := hs.superset (mem_image_of_mem _ (hdraw ▸ hq))
      refine .inl (mem_iUnion.2 ⟨e, t, ht, ?_⟩)
      rw [show boxCoordinates φ (raise q).2.1 = φ q.2.1 by simp [raise, boxCoordinates]]
      exact (congrArg (fun q => q.2.1.proj) hqe).symm
    · have hdrawn : ∃ q ∈ (modificationDiagram f g).drawnCoupons,
          φ (q.2 ⟨p, hp⟩) = boxCoordinates φ (ModifiedStrand.box k p) := by
        fin_cases k
        · refine ⟨(⟨_, _, f⟩, fun p => SlicedTangle.couponBox 0 0 p),
            ⟨0, _, rfl, rfl, fun p => by simp⟩, congrArg φ ?_⟩
          ext i; fin_cases i <;> simp [ModifiedStrand.box, SlicedTangle.couponBox]; ring
        · refine ⟨(⟨_, _, g⟩, fun p => SlicedTangle.couponBox 1 0 p),
            ⟨1, _, rfl, rfl, fun p => by simp⟩, congrArg φ ?_⟩
          ext i; fin_cases i <;> simp [ModifiedStrand.box, SlicedTangle.couponBox]; ring
      obtain ⟨q, hq, hqe⟩ := hdrawn
      obtain ⟨c, hc⟩ := hk.superset (.inr ⟨q, hq, rfl⟩)
      exact .inr (mem_iUnion.2 ⟨c, p, hp,
        (congrFun (congrArg Prod.snd hc) ⟨p, hp⟩).trans hqe⟩)

end Canon.ColouredTriple

end
