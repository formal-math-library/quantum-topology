import Canon.Other.Proofs.Skein.Stated.Simple
import Canon.Other.Proofs.Lemmas.Skein.DiscTangle.Sides

/-!
# An arc between the two sides of a diameter with marked ends

Such an arc is not trivial: a path in the punctured circle cannot pass from one side to the other.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.DiscTangle

open SmoothDisc

variable {P : Finset SmoothDisc} {T : Tangle (discSurface P).punctured}

lemma continuousOn_coord {f : ℝ → (discSurface P).punctured} {s : Set ℝ} (hf : ContinuousOn f s)
    (j : Fin 2) : ContinuousOn (fun t => SmoothDisc.val (f t).1 j) s :=
  (((PiLp.continuous_apply 2 _ j).comp continuous_val_coe).comp_continuousOn hf)

/-- An arc from the left of the vertical diameter to its right is not trivial when the two ends
of that diameter are marked. -/
lemma not_isTrivialArc_of_opposite (htop : point 0 1 ∈ P) (hbot : point 0 (-1) ∈ P)
    (i : Fin T.numArcs) (h0 : SmoothDisc.val (T.arc i 0).proj.1.1 0 < 0)
    (h1 : 0 < SmoothDisc.val (T.arc i 1).proj.1.1 0) : ¬T.IsTrivialArc i := by
  rintro ⟨H, hc, -, hb, he, -⟩
  have hg : ContinuousOn (fun t : ℝ => H (1, t)) (Icc 0 1) :=
    hc.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht => ⟨right_mem_Icc.2 zero_le_one, ht⟩
  obtain ⟨ha, hb'⟩ := he 1 (right_mem_Icc.2 zero_le_one)
  obtain ⟨t, ht, h⟩ := intermediate_value_Icc zero_le_one (continuousOn_coord hg 0)
    (show (0 : ℝ) ∈ Icc _ _ from ⟨by rw [ha]; exact h0.le, by rw [hb']; exact h1.le⟩)
  exact val_zero_ne htop hbot (isBoundaryPoint_iff.1 (hb t ht)) h

end Canon.Skein.DiscTangle

end
