/-
The quantum 6j-symbols in balanced factorials, and spin networks.
-/
import Canon.RepresentationTheory.QuantumGroup.SixJ.Racah
import Mathlib.Analysis.Complex.Circle
import Mathlib.Tactic.Eqns
import Mathlib.Topology.ContinuousMap.Defs
import Mathlib.Topology.UnitInterval

noncomputable section

namespace QuantumGroup

/-- The quantum factorial has two names in the library. -/
theorem qFactorial_eq_balanced (v : ℂˣ) : (qFactorial v : ℕ → ℂ) = balancedFactorial v := rfl

/-- The triangle coefficient has two names in the library. -/
theorem triangleCoefficient_eq_spin (v : ℂˣ) (b₀ b₁ b₂ : ℚ) :
    triangleCoefficient v b₀ b₁ b₂ = spinTriangleCoefficient v b₀ b₁ b₂ := by
  have key : ∀ n : ℕ, ∏ i ∈ Finset.range n, ∑ k ∈ Finset.range (i + 1),
      (v : ℂ) ^ ((i : ℤ) - 2 * (k : ℤ)) = balancedFactorial v n := fun n => by
    refine Finset.prod_congr rfl fun i _ => ?_
    have hn : ((i : ℤ) + 1).natAbs = i + 1 := by omega
    simp only [balancedInt, Int.sign_eq_one_of_pos (show (0 : ℤ) < (i : ℤ) + 1 by omega), hn,
      Int.cast_one, one_mul, Units.val_zpow_eq_zpow_val]
    refine Finset.sum_congr rfl fun k _ => congrArg _ ?_
    push_cast
    ring
  simp only [spinTriangleCoefficient, triangleCoefficient, key]

/-- The `6j`-symbol of half-integers, written out. -/
theorem spinSixJSymbol_def (v : ℂˣ) (b₀ b₁ b₂ b₃ b₄ b₅ : ℚ) :
    spinSixJSymbol v b₀ b₁ b₂ b₃ b₄ b₅ =
      spinTriangleCoefficient v b₀ b₁ b₂ * spinTriangleCoefficient v b₀ b₄ b₅ *
        spinTriangleCoefficient v b₃ b₁ b₅ * spinTriangleCoefficient v b₃ b₄ b₂ *
          (Complex.I ^ (-⌊2 * (b₀ + b₁ + b₂ + b₃ + b₄ + b₅)⌋) *
            sixJSymbol v ⌊2 * b₀⌋₊ ⌊2 * b₁⌋₊ ⌊2 * b₂⌋₊ ⌊2 * b₃⌋₊ ⌊2 * b₄⌋₊ ⌊2 * b₅⌋₊) :=
  rfl

attribute [eqns spinSixJSymbol_def triangleCoefficient_eq_spin qFactorial_eq_balanced] spinSixJSymbol

/-- The `6j`-symbol at `e^{2πi/r}`, with its quantum factorials under their other name. -/
theorem turaevViroSixJSymbol_eq_balanced (r a₁ a₂ a₃ a₄ a₅ a₆ : ℕ) :
    turaevViroSixJSymbol r a₁ a₂ a₃ a₄ a₅ a₆ =
      (turaevViroZeta r : ℂ)⁻¹ * Complex.I ^ (a₁ + a₂ + a₃ + a₄ + a₅ + a₆) *
        (triangleCoefficient (turaevViroRoot r) (a₁ / 2) (a₂ / 2) (a₃ / 2) *
          triangleCoefficient (turaevViroRoot r) (a₂ / 2) (a₄ / 2) (a₆ / 2) *
          triangleCoefficient (turaevViroRoot r) (a₁ / 2) (a₅ / 2) (a₆ / 2) *
          triangleCoefficient (turaevViroRoot r) (a₃ / 2) (a₄ / 2) (a₅ / 2)) *
        racahSum (fun n => (turaevViroZeta r : ℂ) ^ n * balancedFactorial (turaevViroRoot r) n)
          a₁ a₂ a₃ a₄ a₅ a₆ :=
  rfl

attribute [eqns turaevViroSixJSymbol_eq_balanced qFactorial_eq_balanced] turaevViroSixJSymbol

def RibbonGlued {H : Type*} (α ρ : Equiv.Perm H)
    (x y : H × unitInterval × unitInterval) : Prop :=
  x = y ∨
    (y.1 = α x.1 ∧ (x.2.1 : ℝ) = 1 ∧ (y.2.1 : ℝ) = 1 ∧ y.2.2 = unitInterval.symm x.2.2) ∨
      ((x.2.1 : ℝ) = 0 ∧ (y.2.1 : ℝ) = 0 ∧ y.2.2 = unitInterval.symm x.2.2 ∧
        ((y.1 = ρ x.1 ∧ (x.2.2 : ℝ) ≤ 1 / 2) ∨ (x.1 = ρ y.1 ∧ (y.2.2 : ℝ) ≤ 1 / 2)))

structure SpinNetwork (X : Type*) [TopologicalSpace X] (H K : Type*) where
  [finite : Finite H]
  [finiteCircles : Finite K]
  edgeInv : Equiv.Perm H
  edgeInv_edgeInv : ∀ h, edgeInv (edgeInv h) = h
  edgeInv_ne : ∀ h, edgeInv h ≠ h
  rotation : Equiv.Perm H
  rotation_three : ∀ h, rotation (rotation (rotation h)) = h
  rotation_ne : ∀ h, rotation h ≠ h
  color : H → ℕ
  color_edgeInv : ∀ h, color (edgeInv h) = color h
  admissible : ∀ h, color h ≤ color (rotation h) + color (rotation (rotation h)) ∧
    color (rotation h) ≤ color h + color (rotation (rotation h)) ∧
    color (rotation (rotation h)) ≤ color h + color (rotation h) ∧
    Even (color h + color (rotation h) + color (rotation (rotation h)))
  band : H → C(unitInterval × unitInterval, X)
  band_eq_iff : ∀ x y : H × unitInterval × unitInterval,
    band x.1 x.2 = band y.1 y.2 ↔ RibbonGlued edgeInv rotation x y
  circleColor : K → ℕ
  annulus : K → C(Circle × unitInterval, X)
  annulus_eq_iff : ∀ x y : K × Circle × unitInterval,
    annulus x.1 x.2 = annulus y.1 y.2 ↔ x = y
  annulus_ne_band : ∀ (k : K) (p : Circle × unitInterval) (h : H)
    (x : unitInterval × unitInterval), annulus k p ≠ band h x

end QuantumGroup
