import Canon.RingTheory.WeylAlgebra.QTorusRatM
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Ring.Prod
import Mathlib.Tactic.NormNum.Basic

open Polynomial

noncomputable section

example : ¬ IsDomain (ℚ × ℚ) := by
  intro h
  have h0 : ((1, 0) : ℚ × ℚ) * (0, 1) = 0 := by ext <;> simp
  rcases mul_eq_zero.mp h0 with h1 | h1 <;> simp [Prod.ext_iff] at h1

example :
    QTorusRatM.shift (ℚ × ℚ)
        (Units.mk (2, 2) (1 / 2, 1 / 2) (by ext <;> norm_num) (by ext <;> norm_num))
        (Multiplicative.ofAdd 1) (algebraMap (ℚ × ℚ)[X] (FractionRing (ℚ × ℚ)[X]) X) =
      algebraMap (ℚ × ℚ)[X] (FractionRing (ℚ × ℚ)[X]) (C (((2, 2) : ℚ × ℚ) ^ 2) * X) := by
  simp [QTorusRatM.shift]
