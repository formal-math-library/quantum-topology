import Canon.Other.Proofs.Lemmas.Manifold.Glue.Congr
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.Basic
import Canon.Other.Proofs.TQFT.BordismReversal

/-!
# The reverse of a composite of bordisms

Exchanging the two pieces of a glued bordism identifies the reverse of a composite with the
composite of the reverses in the other order.
-/

open scoped Manifold ContDiff Topology
open Function Set Canon.Manifold Canon.Manifold.CollarGluing

noncomputable section

namespace Canon.Bordism

variable {d : ℕ} {X Y Z : ClosedOrientedManifold d} (W : Bordism X Y) (W' : Bordism Y Z)

/-- The glued space read with its two pieces exchanged. -/
def reverseGluingMap : (W.gluing W').Space → (W'.reverse.gluing W.reverse).Space :=
  (W.gluing W').desc (W'.reverse.gluing W.reverse).inr (W'.reverse.gluing W.reverse).inl
    fun y ↦ ((W'.reverse.gluing W.reverse).inl_collar_zero y).symm

/-- The glued space read with its two pieces exchanged, the other way. -/
def reverseGluingInv : (W'.reverse.gluing W.reverse).Space → (W.gluing W').Space :=
  (W'.reverse.gluing W.reverse).desc (W.gluing W').inr (W.gluing W').inl
    fun y ↦ ((W.gluing W').inl_collar_zero y).symm

/-- The exchange turns the seam over. -/
theorem reverseGluingMap_seam (q : Y.carrier × ℝ) :
    reverseGluingMap W W' ((W.gluing W').seam q) = (W'.reverse.gluing W.reverse).seam
        (q.1, -q.2) := by
  rcases le_total q.2 0 with h | h
  · rw [seam_of_nonpos _ h, seam_of_nonneg _ (neg_nonneg.2 h)]; rfl
  · rw [seam_of_nonneg _ h, seam_of_nonpos _ (neg_nonpos.2 h)]
    show _ = (W'.reverse.gluing W.reverse).inl (W'.inCollar (q.1, halfLineMk (- -q.2)))
    rw [neg_neg]; rfl

/-- The inverse exchange turns the seam over. -/
theorem reverseGluingInv_seam (q : Y.carrier × ℝ) :
    reverseGluingInv W W' ((W'.reverse.gluing W.reverse).seam q) =
      (W.gluing W').seam (q.1, -q.2) := by
  rcases le_total q.2 0 with h | h
  · rw [seam_of_nonpos _ h, seam_of_nonneg _ (neg_nonneg.2 h)]; rfl
  · rw [seam_of_nonneg _ h, seam_of_nonpos _ (neg_nonpos.2 h)]
    show _ = (W.gluing W').inl (W.outCollar (q.1, halfLineMk (- -q.2)))
    rw [neg_neg]; rfl

/-- The exchange of the pieces is a diffeomorphism. -/
def reverseGluing : (W.gluing W').Space ≃ₘ^∞⟮collarModel d, collarModel d⟯
    (W'.reverse.gluing W.reverse).Space where
  toFun := reverseGluingMap W W'
  invFun := reverseGluingInv W W'
  left_inv p := by
    rcases (W.gluing W').exists_inl_or_inr p with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> rfl
  right_inv p := by
    rcases (W'.reverse.gluing W.reverse).exists_inl_or_inr p with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> rfl
  contMDiff_toFun := (CollarGluing.contMDiff_iff _).2
    ⟨fun _ hw ↦ ((W'.reverse.gluing W.reverse).isLocalDiffeomorphAt_inr hw).contMDiffAt,
      fun _ hw ↦ ((W'.reverse.gluing W.reverse).isLocalDiffeomorphAt_inl hw).contMDiffAt,
      (((W'.reverse.gluing W.reverse).isLocalDiffeomorph_seam.contMDiff).comp
        (contMDiff_fst.prodMk ((ContinuousLinearEquiv.neg ℝ).contDiff.contMDiff.comp
          contMDiff_snd))).congr (reverseGluingMap_seam W W')⟩
  contMDiff_invFun := (CollarGluing.contMDiff_iff _).2
    ⟨fun _ hw ↦ ((W.gluing W').isLocalDiffeomorphAt_inr hw).contMDiffAt,
      fun _ hw ↦ ((W.gluing W').isLocalDiffeomorphAt_inl hw).contMDiffAt,
      (((W.gluing W').isLocalDiffeomorph_seam.contMDiff).comp
        (contMDiff_fst.prodMk ((ContinuousLinearEquiv.neg ℝ).contDiff.contMDiff.comp
          contMDiff_snd))).congr (reverseGluingInv_seam W W')⟩

/-- The exchange of the pieces preserves orientation. -/
theorem isOrientationPreserving_reverseGluing :
    IsOrientationPreserving (W.comp W').reverse.orientation
      (W'.reverse.comp W.reverse).orientation (reverseGluing W W') := by
  refine isOrientationPreserving_neg_neg_iff.1 ?_
  show IsOrientationPreserving (- -(W.compOrientation W'))
    (-(W'.reverse.compOrientation W.reverse)) (reverseGluing W W')
  rw [neg_neg]
  refine (W.gluing W').isOrientationPreserving_of_away (reverseGluing W W').isLocalDiffeomorph
    (fun w hw ↦ ?_) fun w hw ↦ ?_
  · have h := (W'.reverse.gluing W.reverse).preservesOrientationAt_inr
      (hc₁ := W'.reverse.isOrientationPreserving_gluing₁ W.reverse)
      (hc₂ := W'.reverse.isOrientationReversing_gluing₂ W.reverse) (w := w) hw
    exact preservesOrientationAt_neg_neg_iff.1 (by rw [neg_neg]; exact h)
  · have h := (W'.reverse.gluing W.reverse).preservesOrientationAt_inl
      (hc₁ := W'.reverse.isOrientationPreserving_gluing₁ W.reverse)
      (hc₂ := W'.reverse.isOrientationReversing_gluing₂ W.reverse) (w := w) hw
    exact preservesOrientationAt_neg_neg_iff.1 (by rw [neg_neg]; exact h)

/-- The reverse of a composite is the composite of the reverses, in the other order. -/
theorem reverse_comp : (W.comp W').reverse.IsEquivalent (W'.reverse.comp W.reverse) :=
  ⟨reverseGluing W W', isOrientationPreserving_reverseGluing W W', fun _ ↦ .rfl, fun _ ↦ .rfl⟩

end Canon.Bordism

end
