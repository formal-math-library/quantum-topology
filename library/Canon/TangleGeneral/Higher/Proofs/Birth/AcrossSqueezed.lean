import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossCuts
import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossRoom

/-!
# The squeezed intervals of the last time and of the axis

The contraction across the axis into squeezed boxes keeps the cuts of the axis and of the last
time: the squeezed intervals of the last time lie in the old ones, and the fold in the squeezed
boxes avoids the squeezed intervals of the axis.

## Main results

* `TangleGeneral.Higher.FoldStar.exists_level_squeezed`: the intervals of the last time.
* `TangleGeneral.Higher.FoldStar.notMem_axis_of_window`, `notMem_axis_squeezed`: those of the axis.
* `TangleGeneral.Higher.FoldStar.exists_interval_squeezed`: both.
-/

open Set HigherBord HigherTangle CobordismLow
open CobordismGeneral.Generation (StarProfile)

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ} {K : Fin (k + (n + 1)) → ℕ} {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}
  (C : FoldStar σ) (hn : 0 < n) (w : Fin (l + 1) → ℝ)

include hn in
/-- **The squeezed intervals of the last time lie in the old ones.** -/
theorem FoldStar.exists_level_squeezed (j : Fin (K (Fin.last (k + n)) + 1)) (s : ExtSimplex l) :
    ∃ c, (σ.I (Fin.last (k + n))).a c s ≤
        (foldIntervals C.toProfile C.isSmooth w (Fin.last (k + n))).a j s ∧
      (foldIntervals C.toProfile C.isSmooth w (Fin.last (k + n))).b j s ≤
        (σ.I (Fin.last (k + n))).b c s := by
  refine ⟨j, ?_⟩
  change (σ.I (lastTwoDir k n 1)).a j s ≤
      (foldIntervals C.toProfile C.isSmooth w (lastTwoDir k n 1)).a j s ∧
    (foldIntervals C.toProfile C.isSmooth w (lastTwoDir k n 1)).b j s ≤
      (σ.I (lastTwoDir k n 1)).b j s
  rw [foldIntervals_lastTwoDir _ _ _ hn]
  exact StarProfile.squeezeGrid_levels (C := C.toProfile) (z := (s, squeezeInstant w s)) j

include hn in
/-- **The fold with values in the squeezed window avoids the squeezed intervals of the axis.** -/
theorem FoldStar.notMem_axis_of_window (s : ExtSimplex l) (X : ℝ) :
    ∀ a ∈ foldPoints σ (X, s), a (Fin.last (k + n)) ∈
        Ioo ((foldIntervals C.toProfile C.isSmooth w (Fin.last (k + n))).a 0 s)
          ((foldIntervals C.toProfile C.isSmooth w (Fin.last (k + n))).b (Fin.last _) s) →
      ∀ j, X ∉ Icc ((foldIntervals C.toProfile C.isSmooth w (axisDir k n)).a j s)
        ((foldIntervals C.toProfile C.isSmooth w (axisDir k n)).b j s) := by
  rintro a ⟨ha, hfold, rfl⟩ hwin j hj
  obtain ⟨hX, hμ⟩ := C.isFold _ ha hfold
  change a (axisDir k n) ∈ C.toProfile.foldSet s at hX
  change a (Fin.last (k + n)) = C.toProfile.profile (a (axisDir k n), s) at hμ
  change a (lastTwoDir k n 1) ∈
    Ioo ((foldIntervals C.toProfile C.isSmooth w (lastTwoDir k n 1)).a 0 s)
      ((foldIntervals C.toProfile C.isSmooth w (lastTwoDir k n 1)).b (Fin.last _) s) at hwin
  rw [foldIntervals_lastTwoDir _ _ _ hn] at hwin
  change _ ∈ Icc ((foldIntervals C.toProfile C.isSmooth w (lastTwoDir k n 0)).a j s)
    ((foldIntervals C.toProfile C.isSmooth w (lastTwoDir k n 0)).b j s) at hj
  rw [foldIntervals_lastTwoDir _ _ _ hn] at hj
  exact StarProfile.notMem_Icc_squeezeGrid (C := C.toProfile)
    (z := (s, squeezeInstant w s)) hX (hμ ▸ hwin) j hj

include hn in
/-- **So does the fold in the squeezed boxes.** -/
theorem FoldStar.notMem_axis_squeezed (s : ExtSimplex l) (X : ℝ) :
    ∀ a ∈ foldPoints σ (X, s), (a, s) ∈ boxFamily (foldIntervals C.toProfile C.isSmooth w) →
      ∀ j, X ∉ Icc ((foldIntervals C.toProfile C.isSmooth w (axisDir k n)).a j s)
        ((foldIntervals C.toProfile C.isSmooth w (axisDir k n)).b j s) :=
  fun a ha hbox ↦ C.notMem_axis_of_window hn w s X a ha (mem_Ioo.2 (hbox (Fin.last (k + n))))

include hn in
/-- **Where the fold over the squeezed window meets squeezed intervals of the two directions it
meets old ones.** -/
theorem FoldStar.exists_interval_squeezed {i : Fin (k + (n + 1))} (hi : axisDir k n ≤ i)
    (j : Fin (K i + 1)) (s : ExtSimplex l) (X : ℝ) :
    ∀ a ∈ foldPoints σ (X, s), a (Fin.last (k + n)) ∈
        Ioo ((foldIntervals C.toProfile C.isSmooth w (Fin.last (k + n))).a 0 s)
          ((foldIntervals C.toProfile C.isSmooth w (Fin.last (k + n))).b (Fin.last _) s) →
      a i ∈ Icc ((foldIntervals C.toProfile C.isSmooth w i).a j s)
        ((foldIntervals C.toProfile C.isSmooth w i).b j s) →
      ∃ c, a i ∈ Icc ((σ.I i).a c s) ((σ.I i).b c s) := fun a ha hwin hj ↦ by
  rcases eq_or_ne i (Fin.last (k + n)) with rfl | hil
  · obtain ⟨c, h₀, h₁⟩ := C.exists_level_squeezed hn w j s
    exact ⟨c, h₀.trans hj.1, hj.2.trans h₁⟩
  · obtain rfl : i = axisDir k n := le_antisymm (le_axisDir hil) hi
    rw [ha.2.2] at hj
    exact absurd hj (C.notMem_axis_of_window hn w s X a ha hwin j)

end TangleGeneral.Higher
