import Canon.TangleGeneral.Higher.Proofs.Pairs.MirroredSeam
import Canon.TangleGeneral.Higher.Proofs.Pairs.TopMarks

/-!
# The signs of the top marks over the turns of the graphs

At the plane of a graph and at the flipped one the line where the rows vanish is the axis of
space, with opposite signs.  So the top marks of one sign read the negative squares at the one and
read them after mirroring at the other, and those of the other sign the other way round.

## Main results

* `TangleGeneral.Higher.lineVector_graphDir`, `lineVector_axisFlip_graphDir`: **the lines.**
* `TangleGeneral.Higher.readsSquares_of_lineVector`,
  `readsSquares_mirrored_of_lineVector`: **the squares read by the marks.**
-/

open CobordismGeneral HigherBord Matrix
open TangleGeneral.Generation (chirality)
open TangleGeneral.Values (graphDir planeTurned axisFlip axisFlip_apply horizontalAxis)

noncomputable section

namespace TangleGeneral.Higher

variable {j m : ℕ}

/-- **The line at the plane of a graph.** -/
theorem lineVector_graphDir :
    lineVector (graphDir j (m + 1)) =
      (Pi.single ⟨j, by omega⟩ ((-1) ^ m) : Fin (j + 1 + (m + 1)) → ℝ) := by
  have hread : ∀ (v : Fin (m + 2) → ℝ) (a : Fin (m + 1)),
      readRows (Fin.last (m + 1)) (graphDir j (m + 1) v) a.succ = v a.castSucc := fun v a ↦ by
    rw [readRows_apply (hasRow_last_succ a) _ ⟨j + 1 + a, by omega⟩ (by simp; omega)]
    simp only [graphDir, ContinuousLinearMap.coe_pi', dif_pos (show j ≤ j + 1 + (a : ℕ) by omega),
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
    rw [show (⟨j + 1 + (a : ℕ) - j, by omega⟩ : Fin (m + 2)) = a.succ from
      Fin.ext (by simp; omega)]
    simp [planeTurned]
  have hrows : rowMatrix (graphDir j (m + 1)) =
      Matrix.of fun a i ↦ (Pi.single i 1 : Fin (m + 2) → ℝ) a.castSucc :=
    Matrix.ext fun a i ↦ hread _ a
  have hcof : rowCofactors (graphDir j (m + 1)) =
      (Pi.single (Fin.last (m + 1)) ((-1) ^ (m + 1)) : Fin (m + 2) → ℝ) := funext fun i ↦ by
    rw [rowCofactors, hrows]
    induction i using Fin.lastCases with
    | last =>
      rw [Pi.single_eq_same, Fin.val_last, show (Matrix.of fun (a : Fin (m + 1)) (i : Fin (m + 2)) ↦
          (Pi.single i 1 : Fin (m + 2) → ℝ) a.castSucc).submatrix id (Fin.last (m + 1)).succAbove =
        1 from Matrix.ext fun a b ↦ by
          simp [Fin.succAbove_last, Matrix.one_apply, Pi.single_apply], Matrix.det_one, mul_one]
    | cast i =>
      rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last i), Matrix.det_eq_zero_of_row_eq_zero i,
        mul_zero]
      intro b
      simp [Pi.single_apply, (Fin.succAbove_ne i.castSucc b).symm]
  rw [lineVector, hcof]
  funext r
  by_cases hr : j ≤ (r : ℕ)
  · simp only [graphDir, ContinuousLinearMap.coe_pi', dif_pos hr, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply]
    rcases eq_or_lt_of_le hr with e | e
    · obtain ⟨r, hr'⟩ := r
      obtain rfl : j = r := e
      simp [planeTurned, pow_succ]
    · obtain ⟨a, ha⟩ : ∃ a : Fin (m + 1), (a.succ : ℕ) = r - j :=
        ⟨⟨r - j - 1, by omega⟩, by simp; omega⟩
      rw [show (⟨(r : ℕ) - j, by omega⟩ : Fin (m + 2)) = a.succ from Fin.ext ha.symm,
        Pi.single_eq_of_ne (fun h ↦ by rw [h] at e; simp at e)]
      simp [planeTurned, Fin.castSucc_ne_last]
  · rw [Pi.single_eq_of_ne (fun h ↦ by rw [h] at hr; simp at hr)]
    simp [graphDir, hr]

/-- **The line at the flipped plane** has the other sign. -/
theorem lineVector_axisFlip_graphDir :
    lineVector ((axisFlip j).comp (graphDir j (m + 1))) =
      (Pi.single ⟨j, by omega⟩ (-(-1) ^ m) : Fin (j + 1 + (m + 1)) → ℝ) := by
  have h : rowMatrix ((axisFlip j).comp (graphDir j (m + 1))) = rowMatrix (graphDir j (m + 1)) :=
    Matrix.ext fun a i ↦ by
      simp only [rowMatrix, Matrix.of_apply, ContinuousLinearMap.comp_apply,
        readRows_apply (hasRow_last_succ a) _ (⟨j + 1 + a, by omega⟩ : Fin (j + 1 + (m + 1)))
          (by simp; omega), axisFlip_apply, show j + 1 + (a : ℕ) ≠ j by omega, if_false]
  have hc : rowCofactors ((axisFlip j).comp (graphDir j (m + 1))) =
      rowCofactors (graphDir j (m + 1)) := funext fun i ↦ by rw [rowCofactors, rowCofactors, h]
  funext r
  show axisFlip j (graphDir j (m + 1) (rowCofactors _)) r = _
  rw [hc, show graphDir j (m + 1) (rowCofactors (graphDir j (m + 1))) = _ from lineVector_graphDir,
    axisFlip_apply]
  simp only [Pi.single_apply, Fin.ext_iff]
  split_ifs <;> simp

variable {b : Bool} {D : (Fin (m + 2) → ℝ) →L[ℝ] (Fin (j + 1 + (m + 1)) → ℝ)} {σ : ℝ}
  (hD : lineVector D = Pi.single ⟨j, by omega⟩ σ) {v : Mark (j + 1) (m + 1)}
  (hv : v.1 = topCovectors b D)

include hD hv

/-- With the line along the axis of space the covectors are supported on single axes. -/
theorem exists_topCovectors_horizontalAxis (hσ : σ ≠ 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ a : Fin (m + 2), (a : ℕ) ≤ m → ∀ i : Fin (m + 2),
      v.1 a (horizontalAxis j i) =
        if (i : ℕ) = a then (if (a : ℕ) = 0 then chirality b * σ * K else 1) else 0 := by
  refine ⟨lineScale D, ?_, fun a ha i ↦ ?_⟩
  · rw [lineScale, hD]
    refine div_pos (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 ?_)
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨⟨j, by omega⟩, Finset.mem_univ _, by simpa using sq_pos_of_ne_zero hσ⟩
  · rw [hv, topCovectors]
    by_cases h0 : a = 0
    · subst h0
      let r : Fin (j + 1 + (m + 1)) := ⟨j + i, by omega⟩
      have hincl : ∀ x : Fin (j + 1 + (m + 1)) → ℝ,
          horizontalIncl (j + 1) (m + 1) x (horizontalAxis j i) = x r := fun x ↦ by
        rw [show horizontalAxis j i = r.castSucc from Fin.ext rfl]
        exact congrFun (horizontal_horizontalIncl (k := j + 1) (n := m + 1) x) r
      rw [if_pos rfl, hincl, Pi.smul_apply, hD, smul_eq_mul, Pi.single_apply]
      simp only [Fin.ext_iff, r, Fin.val_zero, Nat.add_eq_left, if_true]
      split_ifs <;> ring
    · have : (a : ℕ) ≠ 0 := fun e ↦ h0 (Fin.ext e)
      simp only [if_neg h0, if_neg this, rowCovectors]
      congr 1
      simp [horizontalAxis]
      omega

/-- **The marks read the negative squares** when the sign is that of the line. -/
theorem readsSquares_of_lineVector (h : 0 < chirality b * σ) : ReadsSquares m v := fun a ha ↦ by
  obtain ⟨K, hK, e⟩ := exists_topCovectors_horizontalAxis hD hv (fun e ↦ by simp [e] at h)
  refine ⟨if (a : ℕ) = 0 then chirality b * σ * K else 1, by split_ifs <;> positivity, fun i ↦ ?_⟩
  simp [e a ha i]

/-- **They read them after mirroring** when it is the other one. -/
theorem readsSquares_mirrored_of_lineVector (h : chirality b * σ < 0) :
    ReadsSquares m v.mirrored := fun a ha ↦ by
  obtain ⟨K, hK, e⟩ := exists_topCovectors_horizontalAxis hD hv (fun e ↦ by simp [e] at h)
  refine ⟨if (a : ℕ) = 0 then -(chirality b * σ) * K else 1, ?_, fun i ↦ ?_⟩
  · split_ifs
    · exact mul_pos (neg_pos.2 h) hK
    · exact one_pos
  · simp only [Mark.mirrored, axisFlip_apply, e a ha i, Nat.sub_self, Nat.zero_add]
    simp only [horizontalAxis]
    by_cases hi : (i : ℕ) = a
    · rcases Nat.eq_zero_or_pos (a : ℕ) with h0 | h0
      · simp [hi, h0]
      · simp [hi, h0.ne']
    · simp [hi]

end TangleGeneral.Higher

end
