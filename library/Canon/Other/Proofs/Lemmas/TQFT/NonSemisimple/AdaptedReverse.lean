import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.AdaptedCollar
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.ReverseCobordism

/-!
# Adapted collars of reversed cobordisms

Read backwards, with the arcs running the other way, a cobordism with an adapted collar at one end
has an adapted collar at the other.

## Main results

* `Canon.DecoratedCobordism.HasAdaptedInCollar.reverseWith`,
  `Canon.DecoratedCobordism.HasAdaptedCollar.reverseWith`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism

open EmbeddedRibbonGraph (mapsTo_one_sub image_turnOver)

variable {r : ℕ} [r.AtLeastTwo] {S T : DecoratedSurface r} {M : DecoratedCobordism S T}

theorem HasAdaptedInCollar.reverseWith (hM : M.HasAdaptedInCollar)
    {rev : Fin M.graph.numCoupons → CouponLabel (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r))}
    (hb : ∀ c, (rev c).bottom = (M.graph.label c).top)
    (ht : ∀ c, (rev c).top = (M.graph.label c).bottom)
    (h : ∀ x : M.Carrier, Disjoint (connectedComponent x) M.bordism.outBoundary →
      ∃ i, CategoryTheory.Projective (M.graph.edgeColour i) ∧
        (M.graph.edge i 0).proj ∈ connectedComponent x) :
    (M.reverseWith rev hb ht h).HasAdaptedCollar where
  isOpenEmbedding := hM.isOpenEmbedding
  isLocalDiffeomorph := hM.isLocalDiffeomorph
  isOrientationReversing := hM.isOrientationReversing
  face := hM.face
  range_subset := hM.range_subset
  line_mem j z := (EmbeddedRibbonGraph.image_reverseWith rev hb ht).symm.subset (hM.line_mem j z)
  coupon_notMem c p hp hq :=
    hM.coupon_notMem c _ (EmbeddedRibbonGraph.mapsTo_turnOver hp) hq
  loop_notMem l t := hM.loop_notMem l (-t)
  strand e t ht' hr := by
    rcases e with i | i
    · exact (hM.loop_notMem i (-t) hr).elim
    obtain ⟨j, z, w, hline, hcol, hvel, hw⟩ :=
      hM.strand (Sum.inr i) (1 - t) (mapsTo_one_sub ht') hr
    refine ⟨j, z, -w, hline, hcol, ?_, ?_⟩
    · refine (M.graph.mfderivWithin_edge_one_sub i ht').trans ((congrArg Neg.neg hvel).trans ?_)
      refine (map_neg (differential (collarModel 2) (collarModel 2)
        M.bordism.reverse.outCollar (S.startPoints.point j, z))
        ((0 : EuclideanSpace ℝ (Fin 2)), w)).symm.trans ?_
      exact congrArg _ (Prod.ext neg_zero rfl)
    · show 0 < (if S.sign j then (1 : ℝ) else -1) * (-w) 0
      revert hw
      show 0 < (if (!S.sign j) then (1 : ℝ) else -1) * w 0 → _
      cases S.sign j <;> simp
  framing e t ht' j z he := by
    rcases e with i | i
    · exact (hM.loop_notMem i (-t) ⟨(_, z), he.symm⟩).elim
    exact hM.framing (Sum.inr i) (1 - t) (mapsTo_one_sub ht') j z he

theorem HasAdaptedCollar.reverseWith (hM : M.HasAdaptedCollar)
    {rev : Fin M.graph.numCoupons → CouponLabel (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r))}
    (hb : ∀ c, (rev c).bottom = (M.graph.label c).top)
    (ht : ∀ c, (rev c).top = (M.graph.label c).bottom)
    (h : ∀ x : M.Carrier, Disjoint (connectedComponent x) M.bordism.outBoundary →
      ∃ i, CategoryTheory.Projective (M.graph.edgeColour i) ∧
        (M.graph.edge i 0).proj ∈ connectedComponent x) :
    (M.reverseWith rev hb ht h).HasAdaptedInCollar where
  isOpenEmbedding := hM.isOpenEmbedding
  isLocalDiffeomorph := hM.isLocalDiffeomorph
  isOrientationReversing :=
    (M.reverseWith rev hb ht h).bordism.reverse.isOrientationReversing_outCollar
  face _ := rfl
  range_subset := subset_rfl
  line_mem j z := (EmbeddedRibbonGraph.image_reverseWith rev hb ht).symm.subset (hM.line_mem j z)
  coupon_notMem c p hp hq :=
    hM.coupon_notMem c _ (EmbeddedRibbonGraph.mapsTo_turnOver hp) hq
  loop_notMem l t := hM.loop_notMem l (-t)
  strand e t ht' hr := by
    rcases e with i | i
    · exact (hM.loop_notMem i (-t) hr).elim
    obtain ⟨j, z, w, hline, hcol, hvel, hw⟩ :=
      hM.strand (Sum.inr i) (1 - t) (mapsTo_one_sub ht') hr
    refine ⟨j, z, -w, hline, hcol, ?_, ?_⟩
    · refine (M.graph.mfderivWithin_edge_one_sub i ht').trans ((congrArg Neg.neg hvel).trans ?_)
      refine (map_neg (differential (collarModel 2) (collarModel 2)
        M.bordism.outCollar (T.endPoints.point j, z))
        ((0 : EuclideanSpace ℝ (Fin 2)), w)).symm.trans ?_
      exact congrArg _ (Prod.ext neg_zero rfl)
    · show 0 < (if (!T.sign j) then (1 : ℝ) else -1) * (-w) 0
      revert hw
      show 0 < (if T.sign j then (1 : ℝ) else -1) * w 0 → _
      cases T.sign j <;> simp
  framing e t ht' j z he := by
    rcases e with i | i
    · exact (hM.loop_notMem i (-t) ⟨(_, z), he.symm⟩).elim
    exact hM.framing (Sum.inr i) (1 - t) (mapsTo_one_sub ht') j z he

end Canon.DecoratedCobordism

end
