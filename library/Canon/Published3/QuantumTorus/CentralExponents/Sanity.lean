/-
Tests for the central exponents of a quantum torus.
-/
import Canon.Lemmas.Links3.QuantumTorus.Center
import Canon.Published3.QuantumTorus.CentralExponents
import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Tests for `Published3.QuantumTorus.centralExponents`

An exponent is central exactly when its generator is a central element, and over a domain these
generators span the centre. For a skew-symmetric form the subgroup is the kernel of the form modulo
the order of `q ^ 2`; in rank two it consists of the pairs with both entries divisible by this
order.
-/

namespace Published3.QuantumTorus.CentralExponentsSanity

open Skein Skein.QuantumTorus

variable {R : Type*} [CommRing R] {q : Rˣ} {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ}

/-- Property of the source. The generator `e a` is central exactly when `a` is a central
exponent. -/
theorem e_mem_center_iff [Nontrivial R] (a : Λ) :
    e q ω a ∈ Subalgebra.center R (Skein.QuantumTorus R q ω) ↔ a ∈ centralExponents q ω :=
  ⟨fun h _ => e_mul_e_comm_iff.1 (Subalgebra.mem_center_iff.1 h _).symm, e_mem_center⟩

/-- Property of the source. Over a domain the centre is spanned by the generators of the central
exponents. -/
theorem center_eq_span [IsDomain R] :
    Subalgebra.toSubmodule (Subalgebra.center R (Skein.QuantumTorus R q ω)) =
      Submodule.span R (e q ω '' centralExponents q ω) := by
  refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_)
  · rw [← (basis q ω).linearCombination_repr x, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ?_, ?_⟩)
    · exact mem_center_iff.1 hx a (Finsupp.mem_support_iff.1 ha)
    · exact (basis_apply a).symm
  · rintro _ ⟨a, ha, rfl⟩
    exact e_mem_center ha

/-- The notion of the source. For a skew-symmetric form and `q ^ 2` of order `N` the central
exponents are the kernel of the form modulo `N`. -/
theorem mem_iff_dvd (hω : ∀ a b, ω a b = -ω b a) (a : Λ) :
    a ∈ centralExponents q ω ↔ ∀ b, (orderOf (q ^ 2) : ℤ) ∣ ω a b := by
  refine forall_congr' fun b => ?_
  rw [hω b a, zpow_neg, eq_inv_iff_mul_eq_one, ← zpow_add, ← two_mul, zpow_mul,
    orderOf_dvd_iff_zpow_eq_one]
  norm_cast

/-- Example. In rank two, with `q ^ 2` of order `N`, the central exponents are the pairs with both
entries divisible by `N`. -/
theorem mem_detForm_iff (a : ℤ × ℤ) :
    a ∈ centralExponents q detForm ↔
      (orderOf (q ^ 2) : ℤ) ∣ a.1 ∧ (orderOf (q ^ 2) : ℤ) ∣ a.2 := by
  have hdet : ∀ a b : ℤ × ℤ, detForm a b = a.1 * b.2 - a.2 * b.1 := fun _ _ => rfl
  rw [mem_iff_dvd fun a b => by rw [hdet, hdet]; ring]
  refine ⟨fun h => ⟨?_, ?_⟩, fun h b => ?_⟩
  · simpa [hdet] using h (0, 1)
  · simpa [hdet] using h (1, 0)
  · rw [hdet]
    exact dvd_sub (h.1.mul_right _) (h.2.mul_right _)

/-- Value. At `q = i` the vector `(2, 4)` is a central exponent, and `(1, 0)` is not. -/
theorem mem_I :
    (2, 4) ∈ centralExponents (Units.mk0 Complex.I Complex.I_ne_zero) detForm ∧
      (1, 0) ∉ centralExponents (Units.mk0 Complex.I Complex.I_ne_zero) detForm := by
  have h : orderOf (Units.mk0 Complex.I Complex.I_ne_zero ^ 2) = 2 := by
    have h1 : Units.mk0 Complex.I Complex.I_ne_zero ^ 2 = -1 := Units.ext (by simp)
    rw [h1, ← orderOf_units, Units.val_neg, Units.val_one, orderOf_neg_one, ringChar.eq_zero]
    norm_num
  rw [mem_detForm_iff, mem_detForm_iff, h]
  decide

/-- Value. At `q = 2` over the rational numbers the only central exponent is `0`. -/
theorem eq_bot_two : centralExponents (Units.mk0 (2 : ℚ) two_ne_zero) detForm = ⊥ := by
  have h : orderOf (Units.mk0 (2 : ℚ) two_ne_zero ^ 2) = 0 := by
    rw [orderOf_eq_zero_iff']
    intro n hn h
    have h' := congrArg (Units.val : ℚˣ → ℚ) h
    rw [← pow_mul, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] at h'
    exact absurd h' (one_lt_pow₀ one_lt_two (by omega)).ne'
  ext a
  rw [mem_detForm_iff, h, AddSubgroup.mem_bot, Prod.ext_iff]
  simp

end Published3.QuantumTorus.CentralExponentsSanity
