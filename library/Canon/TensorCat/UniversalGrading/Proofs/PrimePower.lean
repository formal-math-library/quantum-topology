import Canon.Lemmas.TensorCat.NilpotentExtension
import Canon.Lemmas.TensorCat.PrimePowerNilpotent
import Canon.TensorCat.UniversalGrading.Statements
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Fusion categories of prime power dimension are nilpotent: the proof

The proof of the statement
`TensorCat.isUpperCentralNilpotent_of_FPdimCat_eq_primePow`, from
`TensorCat.isUpperCentralNilpotent_of_FPdimCat_eq_prime_pow`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace TensorCat

/-- A fusion category of prime power Frobenius–Perron dimension is nilpotent (Etingof, Nikshych
and Ostrik; EGNO, Corollary 9.14.3).

Route: Proposition 9.14.1 of EGNO (a faithful grading by a group of order `p`) is
`TensorCat.exists_grading_prime_card_of_FPdimCat_eq_prime_pow`.  Of the results that its proof
cites, the divisibility of dimensions in the centre (Theorem 9.3.7) is
`TensorCat.exists_natDim_sq_dvd_of_hasTrivialMugerCenter`, which stands in also for the use of
pseudo-unitarity (Proposition 9.6.5); the class equation (9.9) is proved from
`CenterInduction.sum_forgetMult_mul_forgetMult'` inside
`TensorCat.DrinfeldCenter.exists_isInvertible_forget_iso_unit_of_FPdimCat_eq_prime_pow`; the
grading from an invertible object over the unit (Exercise 9.2.5, Proposition 4.14.3) is
`TensorCat.exists_grading_of_forget_iso_unit`.  Departures: a category that is not integral is
graded by a group of order two (`TensorCat.exists_grading_card_two_of_not_isIntegral`) in place
of passing to the adjoint subcategory; and Corollary 9.14.3 is proved by iterating the gradings
(`TensorCat.exists_descending_thickMonoidal_of_FPdimCat_eq_prime_pow`), the series of adjoint
subcategories lying below the trivial components
(`TensorCat.isUpperCentralNilpotent_of_FPdimCat_eq_prime_pow`). -/
theorem isUpperCentralNilpotent_of_FPdimCat_eq_primePow_proved (k : Type w) [Field k]
    [IsAlgClosed k] [CharZero k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [IsFusion k C] [RightRigidCategory C] [LeftRigidCategory C] {p n : ℕ}
    (hp : p.Prime) (hn : 1 ≤ n) (h : FPdimCat k C = (p : ℝ) ^ n) :
    (∃ γ : Grading (Multiplicative (ZMod p)) C, γ.IsFaithful) ∧ IsUpperCentralNilpotent C := by
  refine ⟨?_, isUpperCentralNilpotent_of_FPdimCat_eq_prime_pow k hp h⟩
  obtain ⟨G, _, _, γ, hγ, hG, -⟩ :=
    exists_grading_prime_card_of_FPdimCat_eq_prime_pow k hp (Nat.one_le_iff_ne_zero.1 hn) h
  have : Fact p.Prime := ⟨hp⟩
  let e : G ≃* Multiplicative (ZMod p) :=
    mulEquivOfPrimeCardEq hG ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod p))
  exact ⟨γ.relabel e, γ.relabel_isFaithful e hγ⟩

end TensorCat
