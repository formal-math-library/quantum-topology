import Canon.RingTheory.WeylAlgebra.QHolonomic
import Canon.RingTheory.WeylAlgebra.QHolonomic.Sanity

open QWeylAlgebra Polynomial

noncomputable section

namespace QT.Witnesses.RingTheory.WeylAlgebra.QHolonomic

def qUnit : (LaurentPolynomial ℤ)ˣ := (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit

def qGaussOperator : QDifferenceOperator (LaurentPolynomial ℤ) :=
  ⟨C (LaurentPolynomial.T 1) * X + C (-1)⟩

theorem qGaussOperator_apply :
    qGaussOperator.apply qUnit (fun n => (((qUnit ^ n.choose 2)⁻¹ : _ˣ) : LaurentPolynomial ℤ)) =
      0 :=
  QDifferenceOperator.apply_QE_sub_one qUnit

theorem qGaussOperator_principalSymbol :
    qGaussOperator.principalSymbol = LaurentPolynomial.T 1 :=
  QDifferenceOperator.principalSymbol_QE_sub_one

def binomialSummand (y : Option Unit → ℕ) : ℤ := ((y none).choose (y (some ())) : ℤ)

private theorem actNat_E_apply {ι : Type*} [DecidableEq ι] (i : ι) (f : (ι → ℕ) → ℤ)
    (n : ι → ℕ) : actNat ℤ (E i : QWeylAlgebra ℤ 1 ι) f n = f (n + Pi.single i 1) := by
  simp [actNat, actOn, E, ops]

/-- The Wilf-Zeilberger data for the binomial sum, stated directly: the telescoper `E none - 2` is
nonzero, it annihilates the summand up to a difference in the summation variable, and the summand
has finite support in that variable. -/
theorem binomialWZCertificate :
    (E none - 1 - 1 : QWeylAlgebra ℤ 1 (Option Unit)) ≠ 0 ∧
    actNat ℤ (E none - 1 - 1 + (E (some ()) - 1) * (E none - 1) :
      QWeylAlgebra ℤ 1 (Option Unit)) binomialSummand = 0 ∧
    ∀ n : ℕ, {k : Unit → ℕ | binomialSummand (fun o => o.elim n k) ≠ 0}.Finite := by
  refine ⟨?P_ne_zero, ?annihilates, ?finite_support⟩
  case P_ne_zero =>
    intro h
    have := congrFun (LinearMap.congr_fun (congrArg (actNat ℤ) h)
      (fun _ : Option Unit → ℕ => (1 : ℤ))) 0
    simp [actNat_E_apply] at this
  case annihilates =>
    funext y
    simp only [map_add, map_sub, map_mul, map_one,
      LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply,
      Pi.add_apply, Pi.sub_apply, Pi.zero_apply, actNat_E_apply]
    simp only [binomialSummand, Pi.add_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (Option.some_ne_none _), Pi.single_eq_of_ne (Option.some_ne_none _).symm,
      add_zero, Nat.choose_succ_succ', Nat.cast_add]
    ring
  case finite_support =>
    intro n
    refine ((Set.finite_Iic n).image (fun (m : ℕ) (_ : Unit) => m)).subset ?_
    intro k hk
    rw [Set.mem_setOf_eq] at hk
    refine (Set.mem_image _ _ _).mpr ⟨k (), Set.mem_Iic.mpr ?_, funext fun _ => rfl⟩
    refine not_lt.mp fun h => hk ?_
    have h0 : n.choose (k ()) = 0 := Nat.choose_eq_zero_of_lt h
    show ((n.choose (k ()) : ℕ) : ℤ) = 0
    rw [h0, Nat.cast_zero]

end QT.Witnesses.RingTheory.WeylAlgebra.QHolonomic
