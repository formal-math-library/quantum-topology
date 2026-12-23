import Canon.RingTheory.WeylAlgebra.QTorusRatM
import Mathlib.Algebra.Field.Rat

open Polynomial

noncomputable section

example : Ring (QTorusRatM ℚ (Units.mk0 2 two_ne_zero)) := inferInstance

example :
    QTorusRatM.shift ℚ (Units.mk0 2 two_ne_zero) (Multiplicative.ofAdd 1)
        (algebraMap ℚ[X] (FractionRing ℚ[X]) X) =
      algebraMap ℚ[X] (FractionRing ℚ[X]) (C ((2 : ℚ) ^ 2) * X) := by
  have key : ∀ u : ℚˣ, QTorusRatM.shift ℚ u (Multiplicative.ofAdd 1)
      (algebraMap ℚ[X] (FractionRing ℚ[X]) X) =
        algebraMap ℚ[X] (FractionRing ℚ[X]) (C ((u : ℚ) ^ 2) * X) := by
    intro u
    simp [QTorusRatM.shift]
  rw [key, Units.val_mk0]
