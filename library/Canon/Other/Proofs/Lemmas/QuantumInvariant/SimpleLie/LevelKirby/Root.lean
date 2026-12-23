import Canon.Other.Proofs.Lemmas.QuantumGroup.ConnectionIndex
import Canon.Other.Proofs.Lemmas.QuantumGroup.Linkage
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelExistence.Structure
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColourValue
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The root of unity of an integer level

At `ζ = exp (π i / (ℓ N))`, `N` the connection index, the root of the R-matrix is `exp (π i / (ℓ
L))`,
the root of the level `ℓ`, and `ξ = ζ ^ (2 N)` has order `ℓ`. The weights of the fundamental alcove
and the values of Weyl characters at them are named for use in the colours of this level.

## Main definitions

* `Canon.CartanDatum.kirbyLevelRoot`: the root `exp (π i / (ℓ N))`.
* `Canon.CartanDatum.levelCharacter`: the value of a Weyl character at an alcove weight plus `ρ`.

## Main results

* `Canon.CartanDatum.IsFiniteType.rMatrixRoot_kirbyLevelRoot`
* `Canon.CartanDatum.orderOf_kirbyLevelRoot_pow`
-/

noncomputable section

namespace Canon.CartanDatum

variable {I : Type*} [Fintype I] (D : CartanDatum I)

/-- The root `exp (π i / (ℓ N))` of the level `ℓ`, `N` the connection index. -/
def kirbyLevelRoot (ℓ : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (Real.pi * Complex.I / (ℓ * D.connectionIndex))) (Complex.exp_ne_zero _)

/-- The value of the character of the Weyl module of weight `w` at `b + ρ`, at the level `ℓ`. -/
def levelCharacter (ℓ : ℕ) (w b : I → ℕ) : ℂ :=
  LusztigSpecialisation.weightedCharacterSum D (D.quantumParameter (D.kirbyLevelRoot ℓ))
    (LusztigSpecialisation.WeylModule D (D.quantumParameter (D.kirbyLevelRoot ℓ)) w)
    (D.rMatrixRoot (D.kirbyLevelRoot ℓ)) ((fun i => (b i : ℤ)) + D.weylVector)

variable {D}

/-- The root of the R-matrix is the root of the level. -/
lemma IsFiniteType.rMatrixRoot_kirbyLevelRoot (hD : D.IsFiniteType) (ℓ : ℕ) :
    D.rMatrixRoot (D.kirbyLevelRoot ℓ) = D.levelRoot ℓ := by
  obtain ⟨c, hc⟩ := hD.weightDenominator_dvd_connectionIndex
  have hc0 : (c : ℂ) ≠ 0 := by
    rintro e
    exact hD.connectionIndex_pos.ne' (by rw [hc, Nat.cast_eq_zero.1 e, mul_zero])
  refine Units.ext ?_
  rw [rMatrixRoot, hc, Nat.mul_div_cancel_left _ D.weightDenominator_pos, Units.val_pow_eq_pow_val,
    kirbyLevelRoot, levelRoot, Units.val_mk0, Units.val_mk0, ← Complex.exp_nat_mul]
  congr 1
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · simp
  have hL : (D.weightDenominator : ℂ) ≠ 0 := Nat.cast_ne_zero.2 D.weightDenominator_pos.ne'
  have hℓ' : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hℓ
  rw [hc]
  push_cast
  field_simp

/-- The quantum parameter is the power `L` of the root of the level. -/
lemma IsFiniteType.quantumParameter_kirbyLevelRoot (hD : D.IsFiniteType) (ℓ : ℕ) :
    D.quantumParameter (D.kirbyLevelRoot ℓ) = D.levelRoot ℓ ^ D.weightDenominator := by
  rw [← hD.rMatrixRoot_kirbyLevelRoot, hD.rMatrixRoot_pow]

omit [Fintype I] in
/-- At the level `ℓ` the root `ξ = ζ ^ (2 N)` has order `ℓ`. -/
lemma orderOf_kirbyLevelRoot_pow (hN : D.connectionIndex ≠ 0) {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    orderOf (D.kirbyLevelRoot ℓ ^ (2 * D.connectionIndex)) = ℓ := by
  have hN' : (D.connectionIndex : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  rw [← orderOf_units, Units.val_pow_eq_pow_val, kirbyLevelRoot, Units.val_mk0,
    ← Complex.exp_nat_mul,
    show ((2 * D.connectionIndex : ℕ) : ℂ) * (Real.pi * Complex.I / (ℓ * D.connectionIndex)) =
      2 * Real.pi * Complex.I / ℓ by push_cast; field_simp]
  exact (Complex.isPrimitiveRoot_exp ℓ hℓ).eq_orderOf.symm

omit [Fintype I] in
/-- The root of a level is a root of unity. -/
lemma isOfFinOrder_kirbyLevelRoot (hN : D.connectionIndex ≠ 0) {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    IsOfFinOrder (D.kirbyLevelRoot ℓ) := by
  refine IsOfFinOrder.of_pow (n := 2 * D.connectionIndex) ?_ (by positivity)
  rw [← orderOf_pos_iff, orderOf_kirbyLevelRoot_pow hN hℓ]
  omega

end Canon.CartanDatum

end
