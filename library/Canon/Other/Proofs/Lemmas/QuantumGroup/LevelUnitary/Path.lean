import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylModuleOperator
import Canon.Other.Proofs.QuantumGroup.TiltingCategory.Level
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The path to the root of a level

At `s = exp (π i t / (ℓ L))` the parameter `ζ = s ^ L` runs from `1` at `t = 0` to the root of the
level `ℓ` at `t = 1`. Along this path the twist of a Weyl module has a continuous square root
which is one at the start.

## Main definitions

* `Canon.CartanDatum.levelPath`: the path.
* `Canon.CartanDatum.twistPhase`: the square root of the twist of a Weyl module along it.
-/

noncomputable section

open ComplexConjugate

namespace Canon.CartanDatum

variable {I : Type*} [Fintype I] (D : CartanDatum I)

/-- The path `t ↦ exp (π i t / (ℓ L))` from one to the root of the parameter at the level `ℓ`. -/
def levelPath (ℓ : ℕ) (t : ℝ) : ℂˣ :=
  Units.mk0 (Complex.exp (t * (Real.pi * Complex.I / (ℓ * D.weightDenominator))))
    (Complex.exp_ne_zero _)

@[simp] lemma levelPath_zero (ℓ : ℕ) : D.levelPath ℓ 0 = 1 :=
  Units.ext (by simp [levelPath])

lemma levelPath_one (ℓ : ℕ) : D.levelPath ℓ 1 = D.levelRoot ℓ :=
  Units.ext (by simp [levelPath, levelRoot])

lemma continuous_levelPath (ℓ : ℕ) : Continuous fun t => ((D.levelPath ℓ t : ℂˣ) : ℂ) := by
  simp only [levelPath, Units.val_mk0]
  fun_prop

/-- The path stays on the unit circle. -/
lemma conj_levelPath (ℓ : ℕ) (t : ℝ) :
    conj ((D.levelPath ℓ t : ℂˣ) : ℂ) = (((D.levelPath ℓ t)⁻¹ : ℂˣ) : ℂ) := by
  simp [levelPath, ← Complex.exp_conj, ← Complex.exp_neg, neg_div]

/-- The square root of the twist `s ^ e` of the Weyl module of weight `n` at `s = levelPath ℓ t`
which is one at `t = 0`. -/
def twistPhase (ℓ : ℕ) (t : ℝ) (n : I → ℕ) : ℂ :=
  Complex.exp ((t * LusztigSpecialisation.weylTwistExponent D n / 2) *
    (Real.pi * Complex.I / (ℓ * D.weightDenominator)))

/-- The square of the phase is the twist. -/
lemma twistPhase_sq (ℓ : ℕ) (t : ℝ) (n : I → ℕ) :
    D.twistPhase ℓ t n ^ 2 =
      ((D.levelPath ℓ t ^ LusztigSpecialisation.weylTwistExponent D n : ℂˣ) : ℂ) := by
  rw [twistPhase, ← Complex.exp_nat_mul, Units.val_zpow_eq_zpow_val, levelPath, Units.val_mk0,
    ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

@[simp] lemma twistPhase_zero (ℓ : ℕ) (n : I → ℕ) : D.twistPhase ℓ 0 n = 1 := by
  simp [twistPhase]

lemma continuous_twistPhase (ℓ : ℕ) (n : I → ℕ) : Continuous fun t => D.twistPhase ℓ t n := by
  simp only [twistPhase]
  fun_prop

/-- The phase lies on the unit circle. -/
@[simp] lemma conj_twistPhase_mul (ℓ : ℕ) (t : ℝ) (n : I → ℕ) :
    conj (D.twistPhase ℓ t n) * D.twistPhase ℓ t n = 1 := by
  simp [twistPhase, ← Complex.exp_conj, ← Complex.exp_add, map_div₀, map_ofNat, neg_div]

end Canon.CartanDatum

end
