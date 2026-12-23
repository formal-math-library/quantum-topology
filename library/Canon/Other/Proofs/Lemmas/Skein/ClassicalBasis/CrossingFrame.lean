import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Crossing frames

A crossing frame of moving curves follows one crossing during an interval of times: windows that
move smoothly with the time, in which each axis is the strand of one curve read through
`p ↦ a s + ρ * arctan p`, and which the curves enter only along these two strands.

## Main definitions

* `Canon.MarkedSurface.IsCrossingFrame`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- The point at the value `p` of the axis `m` of the plane. -/
def axisPoint (m : Fin 2) (p : ℝ) : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single m p

/-- During the times in `I` the windows `φ s` show the strands of the curves `k m`, for `m = 0, 1`,
around the parameters `a m s` as their axes, and no other parameters of the curves `Φ` enter
them. -/
structure IsCrossingFrame {n : ℕ} (isArc : Fin n → Bool) (Φ : Fin n → ℝ → ℝ → S.carrier)
    (I : Set ℝ) (φ : ℝ → EuclideanSpace ℝ (Fin 2) → S.carrier) (k : Fin 2 → Fin n)
    (a : Fin 2 → ℝ → ℝ) (ρ : ℝ) : Prop where
  radius_pos : 0 < ρ
  contMDiffOn : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 2) ∞
    (fun q : ℝ × EuclideanSpace ℝ (Fin 2) => φ q.1 q.2) (I ×ˢ univ)
  contDiffOn : ∀ m, ContDiffOn ℝ ∞ (a m) I
  isPlanarWindow : ∀ s ∈ I, IsPlanarWindow S (φ s)
  mem_innerDomain : ∀ s ∈ I, ∀ m, ∀ r, |r - a m s| < 2 * ρ → r ∈ innerDomain (isArc (k m))
  axis_eq : ∀ s ∈ I, ∀ m p, φ s (axisPoint m p) = Φ (k m) s (a m s + ρ * Real.arctan p)
  exists_axis : ∀ s ∈ I, ∀ i, ∀ r ∈ paramDomain (isArc i), Φ i s r ∈ range (φ s) →
    ∃ (m : Fin 2) (p : ℝ) (z : ℤ), i = k m ∧ (isArc i = true → z = 0) ∧
      r + z = a m s + ρ * Real.arctan p

end Canon.MarkedSurface

end
