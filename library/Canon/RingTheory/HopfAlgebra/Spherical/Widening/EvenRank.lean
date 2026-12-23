import Canon.RingTheory.HopfAlgebra.Spherical
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime


namespace QuantumSl2.EvenRank

open QuantumSl2 Restricted

theorem restricted_nontrivial (k : Type) [Field k] (q : kˣ) (r : ℕ) (hr0 : r ≠ 0) :
    Nontrivial (Restricted k q r) := by
  let χ : Restricted k q r →ₐ[k] k :=
    RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun
      | .E => 0
      | .F => 0
      | .K => 1
      | .Kinv => 1
      | .H => 0, fun a b h => by
      cases h <;>
        simp only [map_mul, map_sub, map_smul, map_neg, map_pow, map_one, map_zero,
          FreeAlgebra.lift_ι_apply, mul_zero, mul_one, sub_self, smul_zero, neg_zero,
          zero_pow hr0]⟩
  refine nontrivial_of_ne (1 : Restricted k q r) 0 fun h => ?_
  have h1 := congrArg χ h
  rw [map_one, map_zero] at h1
  exact one_ne_zero h1

noncomputable def qRoot (n : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / n)) (Complex.exp_ne_zero _)

theorem isPrimitiveRoot_qRoot (n : ℕ) (hn : n ≠ 0) : IsPrimitiveRoot (qRoot n : ℂ) n :=
  Complex.isPrimitiveRoot_exp n hn

theorem restrictedAt_four_nontrivial_not_odd :
    Nontrivial (RestrictedAt ℂ (qRoot (2 * 4)) 4 (by norm_num)
        (isPrimitiveRoot_qRoot (2 * 4) (by norm_num))) ∧
      ¬ (Odd 4 ∨ ∃ m : ℕ, Odd m ∧ 4 = 2 * m) := by
  refine ⟨restricted_nontrivial ℂ _ 4 (by norm_num), ?_⟩
  rintro (⟨j, hj⟩ | ⟨m, ⟨j, hj⟩, hm⟩) <;> omega

theorem fact_prime_seventeen : Fact (Nat.Prime 17) := ⟨by norm_num⟩

section Seventeen

attribute [local instance] fact_prime_seventeen

def qSeventeen : (ZMod 17)ˣ := ⟨4, 13, by decide, by decide⟩

theorem isPrimitiveRoot_qSeventeen :
    IsPrimitiveRoot ((qSeventeen : (ZMod 17)ˣ) : ZMod 17) (2 * 2) := by
  refine ⟨by decide, fun l hl => ?_⟩
  have h4 : ((qSeventeen : (ZMod 17)ˣ) : ZMod 17) ^ (l % 4) = 1 := by
    rw [← Nat.mod_add_div l 4, pow_add, pow_mul] at hl
    rwa [show ((qSeventeen : (ZMod 17)ˣ) : ZMod 17) ^ 4 = 1 by decide, one_pow, mul_one] at hl
  have hlt : l % 4 < 4 := Nat.mod_lt l (by norm_num)
  have h0 : l % 4 = 0 := by
    interval_cases h : l % 4
    · rfl
    all_goals exact absurd h4 (by decide)
  omega

theorem restrictedAt_seventeen_nontrivial_not_charZero :
    Nontrivial (RestrictedAt (ZMod 17) qSeventeen 2 le_rfl isPrimitiveRoot_qSeventeen) ∧
      ¬ CharZero (ZMod 17) := by
  refine ⟨restricted_nontrivial (ZMod 17) _ 2 (by norm_num), fun h => ?_⟩
  have h17 : ((17 : ℕ) : ZMod 17) = ((0 : ℕ) : ZMod 17) := by
    rw [ZMod.natCast_self, Nat.cast_zero]
  exact absurd (Nat.cast_injective h17) (by norm_num)

end Seventeen

theorem restrictedAt_three_nontrivial_odd :
    Nontrivial (RestrictedAt ℂ (qRoot (2 * 3)) 3 (by norm_num)
        (isPrimitiveRoot_qRoot (2 * 3) (by norm_num))) ∧ Odd 3 :=
  ⟨restricted_nontrivial ℂ _ 3 (by norm_num), ⟨1, rfl⟩⟩

end QuantumSl2.EvenRank
