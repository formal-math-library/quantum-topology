import Canon.CobordismGeneral.Generation.Proofs.Pairs.CellRead
import Canon.TangleGeneral.Higher.Proofs.Pairs.LongBox

/-!
# The critical points along the long box

A critical point of the cubic at a time in the unit interval lies in the long box.  So on a flat
aligned birth member over the long box the zeros of the slope are exactly the axis points over the
critical points of the profile: a concave one at the start, an inflection at the middle time and
none at the end.

## Main results

* `TangleGeneral.Higher.graphInBox_longIntervals`: critical points are in the long box.
* `TangleGeneral.Higher.Member.axis_mem_longBox`: **the axis points over them are in the box.**
* `TangleGeneral.Higher.pairAxisProfile_start`, `pairAxisProfile_middle`,
  `pairAxisProfile_finish`: the critical points at the start, the middle and the end.
-/

open CategoryTheory Simplicial Set HigherBord
open CobordismLow.Sites (pairProfile iteratedDeriv_pairProfile)
open CobordismLow.Local (longVertices)
open CobordismGeneral.Generation (prefixGrid_cubeBox_last zero_mem_prefixGrid_cubeBox)
open TangleGeneral.Generation (chirality GraphInBox)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {l : ℕ} {c : Bool} {T : (Fin (l + 1) → ℝ) → ℝ}

/-- The three derivatives of the profile along the axis. -/
theorem deriv_pairAxisProfile (c : Bool) (T : (Fin (l + 1) → ℝ) → ℝ) (σ : Fin (l + 1) → ℝ)
    (X : ℝ) :
    deriv (fun x ↦ pairAxisProfile c T (x, σ)) X =
        chirality c * (3 / 2 * X ^ 2 - 3 * (1 - 2 * T σ) / 2) ∧
      deriv (deriv fun x ↦ pairAxisProfile c T (x, σ)) X = 3 * chirality c * X ∧
      iteratedDeriv 3 (fun x ↦ pairAxisProfile c T (x, σ)) X = 3 * chirality c := by
  have h₁ : (deriv fun x ↦ pairAxisProfile c T (x, σ)) =
      fun X ↦ chirality c * (3 / 2 * X ^ 2 - 3 * (1 - 2 * T σ) / 2) := funext fun X ↦ by
    simp only [pairAxisProfile]
    rw [deriv_comp_mul_left, (iteratedDeriv_pairProfile _ _).1, smul_eq_mul]
    cases c <;> simp [chirality] <;> ring
  have h₂ : deriv (deriv fun x ↦ pairAxisProfile c T (x, σ)) =
      fun X ↦ 3 * chirality c * X := by
    rw [h₁]
    funext X
    have h : HasDerivAt (fun X ↦ chirality c * (3 / 2 * X ^ 2 - 3 * (1 - 2 * T σ) / 2))
        (chirality c * (3 / 2 * (2 * X))) X := by
      simpa using (((hasDerivAt_pow 2 X).const_mul (3 / 2 : ℝ)).sub_const
        (3 * (1 - 2 * T σ) / 2)).const_mul (chirality c)
    rw [h.deriv]
    ring
  refine ⟨congrFun h₁ X, congrFun h₂ X, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, h₂]
  exact (((hasDerivAt_id X).const_mul (3 * chirality c)).congr_deriv (mul_one _)).deriv

/-- **At the start the profile has a concave critical point.** -/
theorem pairAxisProfile_start {σ : Fin (l + 1) → ℝ} (h : T σ = 0) :
    deriv (fun x ↦ pairAxisProfile c T (x, σ)) (-chirality c) = 0 ∧
      deriv (deriv fun x ↦ pairAxisProfile c T (x, σ)) (-chirality c) < 0 := by
  obtain ⟨h₁, h₂, -⟩ := deriv_pairAxisProfile c T σ (-chirality c)
  rw [h₁, h₂, h]
  cases c <;> simp [chirality]

/-- **At the middle time the profile has an inflection.** -/
theorem pairAxisProfile_middle {σ : Fin (l + 1) → ℝ} (h : T σ = 1 / 2) :
    deriv (fun x ↦ pairAxisProfile c T (x, σ)) 0 = 0 ∧
      deriv (deriv fun x ↦ pairAxisProfile c T (x, σ)) 0 = 0 ∧
      iteratedDeriv 3 (fun x ↦ pairAxisProfile c T (x, σ)) 0 = 3 * chirality c := by
  obtain ⟨h₁, h₂, h₃⟩ := deriv_pairAxisProfile c T σ 0
  rw [h₁, h₂, h₃, h]
  norm_num

/-- **At the end the profile has no critical point.** -/
theorem pairAxisProfile_finish {σ : Fin (l + 1) → ℝ} (h : T σ = 1) (X : ℝ) :
    deriv (fun x ↦ pairAxisProfile c T (x, σ)) X ≠ 0 := by
  rw [(deriv_pairAxisProfile c T σ X).1, h]
  cases c <;> simp [chirality] <;> nlinarith [sq_nonneg X]

/-- **The critical points of the profile are in the long box.** -/
theorem graphInBox_longIntervals {j : ℕ} (hT : ∀ σ, T σ ∈ Icc (0 : ℝ) 1) (s : ExtSimplex l) {X : ℝ}
    (hd : deriv (fun x ↦ pairAxisProfile c T (x, s.1)) X = 0) :
    GraphInBox (m := j) (longIntervals j l) s X (pairAxisProfile c T (X, s.1)) := by
  obtain ⟨h₁, h₂⟩ := abs_le_of_deriv_pairAxisProfile hT hd
  rw [abs_le] at h₁ h₂
  let D := CobordismLow.Sites.pairGrid PUnit.{1}
  refine ⟨fun i hi ↦ zero_mem_prefixGrid_cubeBox D longVertices j i hi PUnit.unit, ?_, ?_⟩
  · have h₀ := prefixGrid_cubeBox_last D longVertices j (Fin.last j).castSucc 0 rfl
    exact ⟨((DFunLike.congr_fun (h₀ 0).1 PUnit.unit).trans
        (show D.lo 0 (longVertices 0 0) PUnit.unit = -4 from rfl)).trans_lt (by linarith),
      lt_of_lt_of_eq (show X < 4 by linarith) ((DFunLike.congr_fun (h₀ 1).2 PUnit.unit).trans
        (show D.hi 0 (longVertices 0 1) PUnit.unit = 4 from rfl)).symm⟩
  · have h₀ := prefixGrid_cubeBox_last D longVertices j (Fin.last (j + 1)) 1 rfl
    exact ⟨((DFunLike.congr_fun (h₀ 0).1 PUnit.unit).trans
        (show D.lo 1 (longVertices 1 0) PUnit.unit = -3 from rfl)).trans_lt (by linarith),
      lt_of_lt_of_eq (show pairAxisProfile c T (X, s.1) < 3 by linarith)
        ((DFunLike.congr_fun (h₀ 1).2 PUnit.unit).trans
          (show D.hi 1 (longVertices 1 1) PUnit.unit = 3 from rfl)).symm⟩

variable {k m : ℕ} {M : Member k (m + 1) l} {p : Fin (m + 1 + 1)}

/-- Off the last horizontal time the axis of a flat aligned plane has no coordinate. -/
theorem Member.IsFlat.dir_single (hf : M.IsFlat p) (hp : M.IsAligned p) (s : ExtSimplex l) (X : ℝ)
    {r : Fin (k + (m + 1))} (hr : (r : ℕ) < k + m) :
    M.dir s.1 (Pi.single p X) r = 0 := by
  by_cases hu : (r : ℕ) < k ∨ (r : ℕ) + p + 1 < k + (m + 1)
  · have h := hf s (Pi.single p X) r hu
    rw [Finset.sum_eq_zero fun i _ ↦ (by
      split_ifs with e
      · rfl
      · simp [Pi.single_eq_of_ne e])] at h
    refine pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _))
    exact le_of_mul_le_mul_left (h.trans (mul_zero _).ge) (by positivity)
  · rw [not_or, not_lt, not_lt] at hu
    have := p.isLt
    rw [hp s _ ⟨(r : ℕ) + p + 1 - (k + (m + 1)), by omega⟩ (Fin.le_def.2 (by simp; omega)) r hu.1
      (by simp; omega), Pi.single_eq_of_ne]
    intro e
    have := congrArg Fin.val e
    simp at this
    omega

/-- **The axis points over the critical points are in the long box.** -/
theorem Member.axis_mem_longBox (hp : M.IsAligned p) (hf : M.IsFlat p)
    (hheight : M.height = birthHeight p (pairAxisProfile c T))
    (hT : ∀ σ, T σ ∈ Icc (0 : ℝ) 1) (s : ExtSimplex l) {X : ℝ}
    (hd : deriv (fun x ↦ pairAxisProfile c T (x, s.1)) X = 0) :
    (M.sheet.path (Pi.single p X, s.1), s) ∈ boxFamily (longIntervals (k + m) l) := by
  obtain ⟨h₀, hX, hv⟩ := graphInBox_longIntervals (j := k + m) hT s hd
  intro i
  induction i using Fin.lastCases with
  | last =>
    exact ⟨hv.1.trans_eq (Member.sheet_path_axis_last hheight X s.1).symm,
      (Member.sheet_path_axis_last hheight X s.1).trans_lt hv.2⟩
  | cast r =>
    simp only [M.sheet_path_castSucc]
    rcases lt_or_eq_of_le (show (r : ℕ) ≤ k + m by omega) with h | h
    · rw [hf.dir_single hp s X h]
      exact h₀ r.castSucc h
    · obtain rfl : r = Fin.last (k + m) := Fin.ext h
      rw [hp.dir_axis, Pi.single_eq_same]
      exact hX

end TangleGeneral.Higher
