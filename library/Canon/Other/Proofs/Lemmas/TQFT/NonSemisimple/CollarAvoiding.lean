import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgeryExistence
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.ShrinkOut
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.AdaptedTransfer
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Recollar

/-!
# Collars that miss a closed set of the interior

A decorated cobordism has, on the same manifold and with the same boundary, shorter collars that
miss a given closed set of the interior. They are adapted where the old ones were.

## Main results

* `Canon.DecoratedCobordism.exists_collars_avoiding`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism

open Canon.Manifold (shrinkCoord shrinkCoord_zero)

variable {r : ℕ} [r.AtLeastTwo] {S T : DecoratedSurface r}

/-- Shortened collars are collars of the same boundary. -/
theorem areCollars_shrink (W : DecoratedCobordism S T) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    W.bordism.AreCollars (W.bordism.inCollar ∘ Prod.map id (shrinkCoord a))
      (W.bordism.outCollar ∘ Prod.map id (shrinkCoord b)) :=
  let Bi := W.bordism.shrinkIn ha
  let Bo := W.bordism.shrinkOut hb
  { isOpenEmbedding_left := Bi.isOpenEmbedding_inCollar
    isOpenEmbedding_right := Bo.isOpenEmbedding_outCollar
    isLocalDiffeomorph_left := Bi.isLocalDiffeomorph_inCollar
    isLocalDiffeomorph_right := Bo.isLocalDiffeomorph_outCollar
    isOrientationPreserving := Bi.isOrientationPreserving_inCollar
    isOrientationReversing := Bo.isOrientationReversing_outCollar
    disjoint := W.bordism.disjoint_collars.mono
      (range_comp_subset_range (Prod.map id (shrinkCoord a)) W.bordism.inCollar)
      (range_comp_subset_range (Prod.map id (shrinkCoord b)) W.bordism.outCollar)
    inFace_eq := fun x => congrArg (fun u => W.bordism.inCollar (x, u)) (shrinkCoord_zero ha)
    outFace_eq := fun y => congrArg (fun u => W.bordism.outCollar (y, u)) (shrinkCoord_zero hb) }

/-- A shortened outgoing collar stays adapted. -/
theorem HasAdaptedCollar.withCollars_shrink {W : DecoratedCobordism S T} (hW : W.HasAdaptedCollar)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (W.withCollars (W.areCollars_shrink ha hb)).HasAdaptedCollar := by
  have hs := hW.shrink hb
  exact { toHasStraightEnds := ⟨hs.isOpenEmbedding, hs.isLocalDiffeomorph,
            hs.isOrientationReversing, fun _ => rfl, subset_rfl, hs.line_mem, hs.coupon_notMem,
            hs.loop_notMem, hs.strand⟩
          framing := hs.framing }

/-- A shortened incoming collar stays adapted. -/
theorem HasAdaptedInCollar.withCollars_shrink {W : DecoratedCobordism S T}
    (hW : W.HasAdaptedInCollar) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (W.withCollars (W.areCollars_shrink ha hb)).HasAdaptedInCollar := by
  have hs := hW.shrink ha
  exact { toHasStraightEnds := ⟨hs.isOpenEmbedding, hs.isLocalDiffeomorph,
            hs.isOrientationReversing, fun _ => rfl, subset_rfl, hs.line_mem, hs.coupon_notMem,
            hs.loop_notMem, hs.strand⟩
          framing := hs.framing }

/-- **Collars can be shortened to miss a closed set of the interior**, adapted ones staying
adapted. -/
theorem exists_collars_avoiding (W : DecoratedCobordism S T) {A : Set W.Carrier} (hA : IsClosed A)
    (hAb : Disjoint A ((collarModel 2).boundary W.Carrier)) :
    ∃ (cI : S.surface.Collar → W.Carrier) (cO : T.surface.Collar → W.Carrier)
      (h : W.bordism.AreCollars cI cO),
      Disjoint A (range cI) ∧ Disjoint A (range cO) ∧
      (W.HasAdaptedCollar → (W.withCollars h).HasAdaptedCollar) ∧
      (W.HasAdaptedInCollar → (W.withCollars h).HasAdaptedInCollar) := by
  obtain ⟨a, ha, hI⟩ := W.bordism.exists_shrink_mapsTo
    W.bordism.isOpenEmbedding_inCollar.continuous hA
    fun z hz => disjoint_left.1 hAb hz (W.bordism.inFace_mem_boundary z)
  obtain ⟨b, hb, hO⟩ := W.bordism.exists_shrink_mapsTo
    W.bordism.isOpenEmbedding_outCollar.continuous hA
    fun z hz => disjoint_left.1 hAb hz (W.bordism.outFace_mem_boundary z)
  exact ⟨_, _, W.areCollars_shrink ha hb,
    disjoint_right.2 fun _ ⟨p, hp⟩ => hp ▸ hI a ⟨ha, le_rfl⟩ p,
    disjoint_right.2 fun _ ⟨p, hp⟩ => hp ▸ hO b ⟨hb, le_rfl⟩ p,
    fun hW => hW.withCollars_shrink ha hb, fun hW => hW.withCollars_shrink ha hb⟩

end Canon.DecoratedCobordism

end
