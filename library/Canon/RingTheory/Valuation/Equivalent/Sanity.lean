import Canon.RingTheory.Valuation.Equivalent
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# Tests for `Valuation.AreEquivalent`
-/

namespace Valuation.AreEquivalent

open WithZero

variable {R Γ₀ Γ₀' Γ₀'' : Type*} [CommRing R] [LinearOrderedCommGroupWithZero Γ₀]
  [LinearOrderedCommGroupWithZero Γ₀'] [LinearOrderedCommGroupWithZero Γ₀'']

/-- The relation is Mathlib's `Valuation.IsEquiv`. -/
theorem iff_isEquiv (v : Valuation R Γ₀) (v' : Valuation R Γ₀') :
    v.AreEquivalent v' ↔ v.IsEquiv v' :=
  ⟨fun h r s => h s r, fun h a b => h b a⟩

/-- Every valuation is equivalent to itself. -/
theorem refl (v : Valuation R Γ₀) : v.AreEquivalent v :=
  fun _ _ => Iff.rfl

/-- The `2`-adic valuation of the rational numbers is equivalent to itself. -/
theorem refl_padic_two : (Rat.padicValuation 2).AreEquivalent (Rat.padicValuation 2) :=
  refl _

/-- The relation is symmetric. -/
theorem symm {v : Valuation R Γ₀} {v' : Valuation R Γ₀'} (h : v.AreEquivalent v') :
    v'.AreEquivalent v :=
  fun a b => (h a b).symm

/-- The relation is transitive. -/
theorem trans {v : Valuation R Γ₀} {v' : Valuation R Γ₀'} {v'' : Valuation R Γ₀''}
    (h : v.AreEquivalent v') (h' : v'.AreEquivalent v'') : v.AreEquivalent v'' :=
  fun a b => (h a b).trans (h' a b)

/-- A valuation is equivalent to its composite with a strictly increasing homomorphism of
value groups with zero. -/
theorem map_of_strictMono (v : Valuation R Γ₀) (f : Γ₀ →*₀ Γ₀') (hf : StrictMono f) :
    v.AreEquivalent (v.map f hf.monotone) :=
  fun _ _ => hf.le_iff_le.symm

/-- Equivalent valuations are related by an isomorphism of their ordered value groups with
zero: condition (i) of the source. -/
theorem exists_orderMonoidIso {v : Valuation R Γ₀} {v' : Valuation R Γ₀'}
    (h : v.AreEquivalent v') :
    ∃ α : MonoidWithZeroHom.ValueGroup₀ (.ofClass v) ≃*o
        MonoidWithZeroHom.ValueGroup₀ (.ofClass v'),
      ∀ a : R, α (v.restrict a) = v'.restrict a :=
  ⟨((iff_isEquiv v v').1 h).orderMonoidIso, ((iff_isEquiv v v').1 h).orderMonoidIso_spec⟩

/-- Equivalent valuations have the same support: the first half of condition (ii). -/
theorem supp_eq {v : Valuation R Γ₀} {v' : Valuation R Γ₀'} (h : v.AreEquivalent v') :
    v.supp = v'.supp := by
  ext x
  rw [mem_supp_iff, mem_supp_iff]
  exact ((iff_isEquiv v v').1 h).eq_zero

/-- On a field, two valuations are equivalent exactly when they have the same valuation ring:
condition (ii) of the source, the supports being zero. -/
theorem iff_valuationSubring {K : Type*} [Field K] (v : Valuation K Γ₀) (v' : Valuation K Γ₀') :
    v.AreEquivalent v' ↔ v.valuationSubring = v'.valuationSubring :=
  (iff_isEquiv v v').trans (isEquiv_iff_valuationSubring v v')

/-- The `2`-adic and the `3`-adic valuation of the rational numbers are not equivalent: `2` and
`1` have the same `3`-adic value, but not the same `2`-adic value. -/
theorem not_padic_two_three :
    ¬ (Rat.padicValuation 2).AreEquivalent (Rat.padicValuation 3) := by
  intro h
  have h3 : Rat.padicValuation 3 ((2 : ℤ) : ℚ) = 1 := by
    rw [Rat.padicValuation_cast, Int.padicValuation_eq_one_iff]
    decide
  have h2 : Rat.padicValuation 2 ((2 : ℕ) : ℚ) = exp (-1) := Rat.padicValuation_self 2
  have hle := (h 2 1).2 (by rw [Valuation.map_one]; exact_mod_cast h3.ge)
  rw [Valuation.map_one] at hle
  have hlt : Rat.padicValuation 2 (2 : ℚ) < 1 := by
    rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, h2, ← exp_zero, exp_lt_exp]
    norm_num
  exact absurd hle (not_le.mpr hlt)

/-- The `2`-adic valuation of the rational numbers is not equivalent to the trivial
valuation, which is `1` on every non-zero number. -/
theorem not_padic_two_one :
    ¬ (Rat.padicValuation 2).AreEquivalent (1 : Valuation ℚ ℤᵐ⁰) := by
  intro h
  have h2 : Rat.padicValuation 2 ((2 : ℕ) : ℚ) = exp (-1) := Rat.padicValuation_self 2
  have hle := (h 2 1).2 (by
    rw [Valuation.one_apply_of_ne_zero one_ne_zero, Valuation.one_apply_of_ne_zero two_ne_zero])
  rw [Valuation.map_one] at hle
  have hlt : Rat.padicValuation 2 (2 : ℚ) < 1 := by
    rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, h2, ← exp_zero, exp_lt_exp]
    norm_num
  exact absurd hle (not_le.mpr hlt)

/-- Squaring is a strictly increasing endomorphism of the value group with zero `ℤᵐ⁰`. -/
theorem strictMono_sq : StrictMono (powMonoidWithZeroHom (M₀ := ℤᵐ⁰) two_ne_zero) :=
  fun _ _ hab => pow_lt_pow_left₀ hab zero_le two_ne_zero

/-- The `2`-adic valuation of the rational numbers is equivalent to its square, which is a
different valuation: the square takes the value `exp (-2)` at `2`. -/
theorem padic_two_sq :
    (Rat.padicValuation 2).AreEquivalent
        ((Rat.padicValuation 2).map (powMonoidWithZeroHom two_ne_zero) strictMono_sq.monotone) ∧
      (Rat.padicValuation 2).map (powMonoidWithZeroHom two_ne_zero) strictMono_sq.monotone
        ((2 : ℕ) : ℚ) = exp (-2) := by
  refine ⟨map_of_strictMono _ _ strictMono_sq, ?_⟩
  rw [Valuation.map_apply, powMonoidWithZeroHom_apply, Rat.padicValuation_self, ← exp_nsmul]
  rfl

end Valuation.AreEquivalent
