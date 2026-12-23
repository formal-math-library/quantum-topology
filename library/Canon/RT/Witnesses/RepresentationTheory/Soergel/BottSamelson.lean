import Canon.RepresentationTheory.Soergel.BottSamelson

open Module

noncomputable section

namespace RT.Witnesses.RepresentationTheory.Soergel.BottSamelson

open CoxeterMatrix CoxeterMatrix.Realization

/-- The Coxeter system of `A₁`. -/
abbrev cs₁ : CoxeterSystem (CoxeterMatrix.A 1) (CoxeterMatrix.A 1).Group :=
  (CoxeterMatrix.A 1).toCoxeterSystem

theorem preReflection_mul_self {x : ℚ} {f : Dual ℚ ℚ} (hf : f x = 2) :
    preReflection x f * preReflection x f = 1 :=
  LinearMap.ext fun v ↦ involutive_preReflection hf v

/-- The realization `𝔥 = ℚ`, `α_s^∨ = 1`, `α_s = 2 · id` of `A₁`. -/
def realA1 : (CoxeterMatrix.A 1).Realization ℚ ℚ where
  coroot _ := 1
  root _ := 2 • LinearMap.id
  root_coroot _ := by norm_num
  isLiftable i i' := by
    rw [Subsingleton.elim i' i, (CoxeterMatrix.A 1).diagonal i, pow_one]
    exact preReflection_mul_self (by norm_num)
  twoColorQuantum_eq_zero s t hst := (hst (Subsingleton.elim s t)).elim

/-- The object `B_s(1) ⊕ B_s(-1)` of `SC²` for `A₁` over `ℚ`: two summands indexed by `Bool`,
each the Bott–Samelson bimodule of the one-letter expression `s`, shifted by `1` (`true`) and
`-1` (`false`); it is the decomposition of `B_s B_s` (Elias–Khovanov, *Diagrammatics for Soergel
categories*, §2.3). -/
def bsShiftSumA1 : realA1.BottSamelsonSum cs₁ where
  ι := Bool
  word _ := [0]
  shift b := if b then 1 else -1

/-- The object has two summands. -/
theorem card_ι_bsShiftSumA1 : Fintype.card bsShiftSumA1.ι = 2 := rfl

/-- Each summand is `B_s`. -/
theorem word_bsShiftSumA1 (b : Bool) : bsShiftSumA1.word b = [0] := rfl

/-- The two shifts are `1` and `-1`, so the summands are not the same graded bimodule. -/
theorem shift_bsShiftSumA1 : bsShiftSumA1.shift true = 1 ∧ bsShiftSumA1.shift false = -1 :=
  ⟨rfl, rfl⟩

end RT.Witnesses.RepresentationTheory.Soergel.BottSamelson
