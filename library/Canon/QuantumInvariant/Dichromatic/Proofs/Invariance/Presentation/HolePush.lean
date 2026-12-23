/-
Pushing the plane radially into holes.
-/
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Presentation.HoleRadial
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The push into holes

Disjoint holes of one radius in a disc; a change of the squared radius that fixes the outside of
the holes moves the plane radially about each centre.  The push of the inverse change undoes it.

## Main definitions and results

* `HandleCalculus.IsHoleSystem`: the holes.
* `HandleCalculus.holePush`: the push.
* `HandleCalculus.IsHoleSystem.holePush_holePush`, `HandleCalculus.contDiffAt_holePush`.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace HandleCalculus

variable {n : ℕ}

/-- Disjoint closed discs of squared radius `ν` about the points `c i` in the open disc of radius
`ρ`. -/
structure IsHoleSystem (c : Fin n → ℂ) (ν ρ : ℝ) : Prop where
  /-- The radius is positive. -/
  pos : 0 < ν
  /-- The holes lie in the disc. -/
  norm_add_lt : ∀ i, ‖c i‖ + √ν < ρ
  /-- The holes are disjoint. -/
  sep : ∀ i j, i ≠ j → 2 * √ν < ‖c i - c j‖

/-- The plane with the squared distance from each centre changed by `A`, the direction being
kept. -/
def holePush (A : ℝ → ℝ) (c : Fin n → ℂ) (w : ℂ) : ℂ :=
  w + ∑ i, (√(A (‖w - c i‖ ^ 2) / ‖w - c i‖ ^ 2) - 1) • (w - c i)

namespace IsHoleSystem

variable {c : Fin n → ℂ} {ν ρ : ℝ} (hc : IsHoleSystem c ν ρ)

include hc

/-- A point in one closed hole is outside the others. -/
theorem lt_of_le {w : ℂ} {i j : Fin n} (h : ‖w - c i‖ ^ 2 ≤ ν) (hji : j ≠ i) :
    ν < ‖w - c j‖ ^ 2 := by
  have h1 : ‖w - c i‖ ≤ √ν := Real.le_sqrt_of_sq_le h
  have h2 := hc.sep j i hji
  have h3 := norm_sub_le_norm_sub_add_norm_sub (c j) w (c i)
  rw [norm_sub_rev (c j) w] at h3
  exact (Real.lt_sq_of_sqrt_lt (by linarith))

/-- A point in a closed hole is in the disc. -/
theorem norm_lt {w : ℂ} {i : Fin n} (h : ‖w - c i‖ ^ 2 ≤ ν) : ‖w‖ < ρ := by
  have h1 : ‖w - c i‖ ≤ √ν := Real.le_sqrt_of_sq_le h
  linarith [hc.norm_add_lt i, norm_le_norm_add_norm_sub' w (c i)]

omit hc in
/-- Outside the holes the push changes nothing. -/
theorem _root_.HandleCalculus.holePush_eq_self {A : ℝ → ℝ} (hA : ∀ x, ν ≤ x → A x = x) {w : ℂ}
    (h : ∀ j, ν ≤ ‖w - c j‖ ^ 2) (hν : 0 < ν) : holePush A c w = w := by
  rw [holePush, Finset.sum_eq_zero fun j _ => ?_, add_zero]
  rw [hA _ (h j), div_self (hν.trans_le (h j)).ne', Real.sqrt_one, sub_self, zero_smul]

/-- About one hole the push is radial. -/
theorem holePush_eq {A : ℝ → ℝ} (hA : ∀ x, ν ≤ x → A x = x) {w : ℂ} {i : Fin n}
    (h : ∀ j, j ≠ i → ν ≤ ‖w - c j‖ ^ 2) :
    holePush A c w = c i + √(A (‖w - c i‖ ^ 2) / ‖w - c i‖ ^ 2) • (w - c i) := by
  rw [holePush, Finset.sum_eq_single i (fun j _ hj => ?_) (by simp), sub_smul, one_smul]
  · abel
  · rw [hA _ (h j hj), div_self (hc.pos.trans_le (h j hj)).ne', Real.sqrt_one, sub_self, zero_smul]

/-- A point of a hole is pushed to the squared distance `A` of its own. -/
theorem norm_sq_holePush {A : ℝ → ℝ} (hA : ∀ x, ν ≤ x → A x = x) {w : ℂ} {i : Fin n}
    (h : ‖w - c i‖ ^ 2 ≤ ν) (h0 : 0 < ‖w - c i‖ ^ 2) (hA0 : 0 ≤ A (‖w - c i‖ ^ 2)) :
    ‖holePush A c w - c i‖ ^ 2 = A (‖w - c i‖ ^ 2) := by
  rw [hc.holePush_eq hA fun j hj => (hc.lt_of_le h hj).le, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (div_nonneg hA0 h0.le),
    div_mul_cancel₀ _ h0.ne']

/-- An increasing change that fixes the outside keeps a closed hole. -/
theorem norm_sq_holePush_le {A : ℝ → ℝ} (hA : ∀ x, ν ≤ x → A x = x) (hm : StrictMono A) {w : ℂ}
    {i : Fin n} (h : ‖w - c i‖ ^ 2 ≤ ν) (h0 : 0 < ‖w - c i‖ ^ 2)
    (hA0 : 0 ≤ A (‖w - c i‖ ^ 2)) : ‖holePush A c w - c i‖ ^ 2 ≤ ν := by
  rw [hc.norm_sq_holePush hA h h0 hA0]
  exact (hm.monotone h).trans_eq (hA ν le_rfl)

/-- The push keeps the points beyond the squared radius `lo` beyond its image. -/
theorem holePush_mapsTo {A : ℝ → ℝ} (hA : ∀ x, ν ≤ x → A x = x) (hm : StrictMono A) {lo : ℝ}
    (hlo : 0 ≤ lo) (hloν : lo < ν) (hAlo : 0 ≤ A lo) {w : ℂ} (h : ∀ i, lo < ‖w - c i‖ ^ 2)
    (j : Fin n) : A lo < ‖holePush A c w - c j‖ ^ 2 := by
  have hlt : A lo < ν := (hm hloν).trans_eq (hA ν le_rfl)
  rcases em (∀ i, ν ≤ ‖w - c i‖ ^ 2) with hw | hw
  · rw [holePush_eq_self hA hw hc.pos]
    exact hlt.trans_le (hw j)
  · push Not at hw
    obtain ⟨i, hi⟩ := hw
    have h0 : 0 < ‖w - c i‖ ^ 2 := hlo.trans_lt (h i)
    have hA0 : 0 ≤ A (‖w - c i‖ ^ 2) := hAlo.trans (hm (h i)).le
    rcases eq_or_ne j i with rfl | hj
    · rw [hc.norm_sq_holePush hA hi.le h0 hA0]
      exact hm (h j)
    · exact hlt.trans (hc.lt_of_le (hc.norm_sq_holePush_le hA hm hi.le h0 hA0) hj)

/-- The push of the inverse change undoes the push. -/
theorem holePush_holePush {A B : ℝ → ℝ} (hA : ∀ x, ν ≤ x → A x = x)
    (hB : ∀ x, ν ≤ x → B x = x) (hm : StrictMono A) (hBA : LeftInverse B A) {lo : ℝ}
    (hlo : 0 ≤ lo) (hAlo : 0 ≤ A lo) {w : ℂ} (h : ∀ i, lo < ‖w - c i‖ ^ 2) :
    holePush B c (holePush A c w) = w := by
  rcases em (∀ i, ν ≤ ‖w - c i‖ ^ 2) with hw | hw
  · rw [holePush_eq_self hA hw hc.pos, holePush_eq_self hB hw hc.pos]
  · push Not at hw
    obtain ⟨i, hi⟩ := hw
    have h0 : 0 < ‖w - c i‖ ^ 2 := hlo.trans_lt (h i)
    have hA0 : 0 < A (‖w - c i‖ ^ 2) := hAlo.trans_lt (hm (h i))
    have hle := hc.norm_sq_holePush_le hA hm hi.le h0 hA0.le
    rw [hc.holePush_eq hB fun j hj => (hc.lt_of_le hle hj).le,
      hc.norm_sq_holePush hA hi.le h0 hA0.le, hBA,
      hc.holePush_eq hA fun j hj => (hc.lt_of_le hi.le hj).le, add_sub_cancel_left, smul_smul,
      ← Real.sqrt_mul (div_nonneg h0.le hA0.le), div_mul_div_cancel₀ hA0.ne', div_self h0.ne',
      Real.sqrt_one, one_smul, add_sub_cancel]

/-- Near every point either all holes are far or all but one, and then the point is in the disc. -/
theorem eventually_cases (w : ℂ) :
    (∀ᶠ v in 𝓝 w, ∀ j, ν < ‖v - c j‖ ^ 2) ∨
      ∃ i, ∀ᶠ v in 𝓝 w, (∀ j, j ≠ i → ν < ‖v - c j‖ ^ 2) ∧ ‖v‖ < ρ := by
  have hco : ∀ j, Continuous fun v : ℂ => ‖v - c j‖ ^ 2 := fun j =>
    (continuous_id.sub continuous_const).norm.pow 2
  rcases em (∀ j, ν < ‖w - c j‖ ^ 2) with h | h
  · exact Or.inl (eventually_all.2 fun j => (hco j).continuousAt.eventually_const_lt (h j))
  · push Not at h
    obtain ⟨i, hi⟩ := h
    refine Or.inr ⟨i, (eventually_all.2 fun j => ?_).and
      (continuous_norm.continuousAt.eventually_lt_const (hc.norm_lt hi))⟩
    by_cases hj : j = i
    · exact .of_forall fun _ hne => absurd hj hne
    · exact ((hco j).continuousAt.eventually_const_lt (hc.lt_of_le hi hj)).mono fun _ h' _ => h'

end IsHoleSystem

/-- The push is smooth where no squared distance or changed squared distance vanishes. -/
theorem contDiffAt_holePush {A : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) {c : Fin n → ℂ} {w : ℂ}
    (h : ∀ i, 0 < ‖w - c i‖ ^ 2 ∧ 0 < A (‖w - c i‖ ^ 2)) :
    ContDiffAt ℝ ∞ (holePush A c) w := by
  refine contDiffAt_id.add (ContDiffAt.sum fun i _ => ?_)
  have hq : ContDiffAt ℝ ∞ (fun v : ℂ => ‖v - c i‖ ^ 2) w :=
    (contDiffAt_id.sub contDiffAt_const).norm_sq ℝ
  exact ((((hA.contDiffAt.comp w hq).div hq (h i).1.ne').sqrt
    (div_pos (h i).2 (h i).1).ne').sub contDiffAt_const).smul (contDiffAt_id.sub contDiffAt_const)

/-- The plane without finitely many points is preconnected. -/
theorem isPreconnected_setOf_forall_pos (c : Fin n → ℂ) :
    IsPreconnected {w : ℂ | ∀ i, 0 < ‖w - c i‖ ^ 2} := by
  have h : {w : ℂ | ∀ i, 0 < ‖w - c i‖ ^ 2} = (range c)ᶜ := Set.ext fun w => by
    simp only [sq_pos_iff, ne_eq, norm_eq_zero, sub_eq_zero, mem_ofPred_eq, mem_compl_iff,
      mem_range, not_exists, eq_comm]
  rw [h]
  exact ((finite_range c).countable.isConnected_compl_of_one_lt_rank
    (Complex.rank_real_complex ▸ Nat.one_lt_ofNat)).isPreconnected

end HandleCalculus

end
