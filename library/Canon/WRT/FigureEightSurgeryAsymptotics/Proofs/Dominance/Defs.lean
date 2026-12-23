import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Defs

/-!
# The inequalities that make the saddle dominate

The double sum is cut to the indices over a box around `[0, π/2]²`, up to translations by `π`,
where the real rate is at least a threshold below the volume.  On such a set the sum equals the
integral over the set shifted by an imaginary vector, up to exponentially smaller terms, when the
pointwise strict inequalities below hold.

## Main definitions

* `WRT.FigureEightAsymptotics.shiftedBound`: the bound of the rate with two linear phases.
* `WRT.FigureEightAsymptotics.IsShiftable`: the inequalities for one shift.
* `WRT.FigureEightAsymptotics.Dominance`: all inequalities for one saddle.
-/

noncomputable section

open Set
open scoped Real

namespace WRT.FigureEightAsymptotics

/-- The real rate over a point of the box. -/
def realRate (x : ℝ × ℝ) : ℝ := envelope x.1 0 + envelope x.2 0

/-- The box around the square `[0, π/2]²`. -/
def box (ρ : ℝ) : Set (ℝ × ℝ) := Icc (-ρ) (π / 2 + ρ) ×ˢ Icc (-ρ) (π / 2 + ρ)

/-- The bound of the rate at `x + i y` with the linear phases of rates `κ`. -/
def shiftedBound (p : ℤ) (κ x y : ℝ × ℝ) : ℝ :=
  potentialBound p x.1 x.2 y.1 y.2 + κ.1 * y.1 + κ.2 * y.2

/-- Over the part of the box where the real rate is at least `θ` the cells can be shifted by
`i v`, and there the rate is below `ς` except on `X`.  The term `4 π |y|` is the decay of the
kernel that compares a sum with an integral. -/
structure IsShiftable (p : ℤ) (ρ θ ς : ℝ) (κ v : ℝ × ℝ) (X : Set (ℝ × ℝ)) : Prop where
  /-- The two short segments in the coordinate directions from the level set. -/
  side : ∀ x ∈ box ρ, realRate x = θ → ∀ y : ℝ, |y| ≤ 1 →
    shiftedBound p κ x (y, 0) - 4 * π * |y| < ς ∧ shiftedBound p κ x (0, y) - 4 * π * |y| < ς
  /-- The ends of these segments over the whole set. -/
  line : ∀ x ∈ box ρ, θ ≤ realRate x → ∀ y : ℝ, |y| = 1 →
    shiftedBound p κ x (y, 0) - 4 * π * |y| < ς ∧ shiftedBound p κ x (0, y) - 4 * π * |y| < ς
  /-- The segment of the shift from the level set. -/
  segment : ∀ x ∈ box ρ, realRate x = θ → ∀ τ ∈ Icc (0 : ℝ) 1,
    shiftedBound p κ x (τ • v) < ς
  /-- The shifted set. -/
  top : ∀ x ∈ box ρ, θ ≤ realRate x → x ∉ X → shiftedBound p κ x v < ς

/-- The inequalities by which the saddle `(α₀, β₀)` dominates the double sum. -/
structure Dominance (p : ℤ) (α₀ β₀ : ℂ) (ρ θ : ℝ) : Prop where
  /-- The width of the collar of the square. -/
  collar_mem : ρ ∈ Ioo 0 (π / 8)
  /-- The threshold is below the growth rate. -/
  threshold_lt : θ < (potential p α₀ β₀).re
  /-- The set of high real rate stays away from the boundary of the box. -/
  edge : ∀ x ∈ box ρ, θ ≤ realRate x → x ∈ interior (box ρ)
  /-- Outside the translates of the box the terms are small. -/
  outside : ∀ a ∈ Icc (π / 2 + ρ) (π - ρ),
    2 * Hyperbolic.lobachevsky a + 2 * Hyperbolic.lobachevsky (π / 6) < θ
  /-- Near a corner both factors are small. -/
  corner : 4 * Hyperbolic.lobachevsky ρ < θ
  /-- The saddle lies over the set. -/
  saddle_mem : θ < realRate (α₀.re, β₀.re)
  /-- The set over the square itself, shifted through the saddle. -/
  main : IsShiftable p ρ θ (potential p α₀ β₀).re 0 (α₀.im, β₀.im) {(α₀.re, β₀.re)}
  /-- The translates by `π` in either coordinate carry no saddle. -/
  translated : ∀ ε : ℤ, ε = 1 ∨ ε = -1 → ∃ (k l : ℤ) (v : ℝ × ℝ),
    IsShiftable p ρ θ (potential p α₀ β₀).re
      (-(ε * p * π / 2) + (1 + ε) * π + 4 * π * k, ε * p * π / 2 + (1 - ε) * π + 4 * π * l) v ∅

/-- The rates of the phases on the translate `ε` of the box are quarter turns `m`, `n` with
`m + n = ± 4`, and they are odd for an odd slope. -/
theorem exists_quarterTurns (p ε : ℤ) :
    ∃ k l m n : ℤ, (-6 ≤ m ∧ m ≤ 1) ∧ (-2 ≤ n ∧ n ≤ 5) ∧ (m + n = 4 ∨ m + n = -4) ∧
      (Odd p → ε = 1 ∨ ε = -1 → -5 ≤ m ∧ -1 ≤ n) ∧
      -(ε * p * π / 2) + (1 + ε) * π + 4 * π * k = π / 2 * (m : ℝ) ∧
      ε * p * π / 2 + (1 - ε) * π + 4 * π * l = π / 2 * (n : ℝ) := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = (-(ε * p) + 2 + 2 * ε + 6) % 8 - 6 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = (ε * p + 2 - 2 * ε + 2) % 8 - 2 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ, m = -(ε * p) + 2 + 2 * ε + 8 * k :=
    ⟨-((-(ε * p) + 2 + 2 * ε + 6) / 8), by omega⟩
  obtain ⟨l, hl⟩ : ∃ l : ℤ, n = ε * p + 2 - 2 * ε + 8 * l :=
    ⟨-((ε * p + 2 - 2 * ε + 2) / 8), by omega⟩
  refine ⟨k, l, m, n, by omega, by omega, by omega, fun ⟨j, hj⟩ hε => ?_, ?_, ?_⟩
  · subst hj
    rcases hε with rfl | rfl <;> omega
  · rw [hk]; push_cast; ring
  · rw [hl]; push_cast; ring

end WRT.FigureEightAsymptotics

end
