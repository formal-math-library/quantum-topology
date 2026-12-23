import Canon.Cluster.QuantumXMutation
import Canon.Published3.QuantumCluster.MutationFactor
import Canon.Skein.Cluster.FockGoncharov.Dilogarithm.Sanity
import Mathlib.Tactic

/-!
# Tests for the factors of the quantum mutation

The finite product: its first values, the two recursions, the classical limit, the relation with
the quantum dilogarithm `Ψ_q(q ^ (2 a) x) = G_a(q; x) Ψ_q(x)`, which defines the product in the
source, and a numerical value.

The factor: its values for small entries of the exchange matrix, the classical limit, the effect of
inverting the variable, the second form of the factor for a positive entry, in which only positive
powers of the variable occur, and the fact that the quantum mutation `Cluster.IsQuantumXMutation`
multiplies the coordinates by these factors.
-/

namespace Published3.QuantumCluster.MutationFactorSanity

section Product

variable {R : Type*} [CommSemiring R] {A : Type*} [Semiring A] [Algebra R A] (q : R) (X : A)

/-- The product of no factors is `1`. -/
theorem mutationProduct_zero : mutationProduct q X 0 = 1 := rfl

/-- One more factor on the right: `G_(a+1)(q; X) = G_a(q; X) (1 + q ^ (2 a + 1) X)`. -/
theorem mutationProduct_succ (a : ℕ) :
    mutationProduct q X (a + 1) = mutationProduct q X a * (1 + q ^ (2 * a + 1) • X) := by
  simp [mutationProduct, List.range_succ]

/-- The first factor taken out: `G_(a+1)(q; X) = (1 + q X) G_a(q; q ^ 2 X)`. -/
theorem mutationProduct_succ' (a : ℕ) :
    mutationProduct q X (a + 1) = (1 + q • X) * mutationProduct q (q ^ 2 • X) a := by
  induction a with
  | zero => simp [mutationProduct]
  | succ a ih =>
    rw [mutationProduct_succ, ih, mutationProduct_succ q (q ^ 2 • X), mul_assoc, smul_smul,
      ← pow_add]
    ring_nf

/-- The product of one factor is `1 + q X`. -/
theorem mutationProduct_one : mutationProduct q X 1 = 1 + q • X := by
  simp [mutationProduct]

/-- The product of two factors is `1 + (q + q ^ 3) X + q ^ 4 X ^ 2`. -/
theorem mutationProduct_two :
    mutationProduct q X 2 = 1 + (q + q ^ 3) • X + q ^ 4 • X ^ 2 := by
  rw [mutationProduct_succ, mutationProduct_one, mul_add, mul_one, add_mul, one_mul,
    smul_mul_smul_comm, ← pow_succ', add_smul, pow_two]
  abel_nf
  simp

/-- For `q = 1` the product is the power `(1 + X) ^ a`. -/
theorem mutationProduct_classical (a : ℕ) : mutationProduct (1 : R) X a = (1 + X) ^ a := by
  simp [mutationProduct]

/-- A numerical value: `(1 + 2 · 1) (1 + 8 · 1) = 27`. -/
theorem mutationProduct_nat : mutationProduct (2 : ℕ) (1 : ℕ) 2 = 27 := by decide

/-- The product commutes with its variable. -/
theorem commute_mutationProduct (a : ℕ) : Commute X (mutationProduct q X a) := by
  induction a with
  | zero => exact Commute.one_right X
  | succ a ih =>
    rw [mutationProduct_succ]
    exact ih.mul_right ((Commute.one_right X).add_right ((Commute.refl X).smul_right _))

/-- The product is the quotient of two quantum dilogarithms, `Ψ_q(q ^ (2 a) x) = G_a(q; x) Ψ_q(x)`:
in the source this is its definition.  Here `q` is the variable of the coefficients. -/
theorem mutationProduct_mul_quantumDilogarithm (R : Type*) [CommRing R] (a : ℕ) :
    PowerSeries.rescale ((PowerSeries.X : PowerSeries R) ^ (2 * a))
        (PowerSeries.quantumDilogarithm R) =
      mutationProduct (PowerSeries.C (PowerSeries.X : PowerSeries R)) PowerSeries.X a *
        PowerSeries.quantumDilogarithm R := by
  rw [PowerSeries.quantumDilogarithm.Sanity.rescale_pow]
  congr 1
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Finset.prod_range_succ, ih, mutationProduct_succ, smul_eq_mul, map_pow]

end Product

section Factor

variable {R : Type*} [CommSemiring R] {F : Type*} [DivisionRing F] [Algebra R F] (q : R) (X : F)

/-- The factor for the entry `0` is `1`. -/
theorem mutationFactor_zero : mutationFactor q X 0 = 1 := rfl

/-- The factor for a non-positive entry. -/
theorem mutationFactor_neg (a : ℕ) : mutationFactor q X (-a) = mutationProduct q X a := by
  simp [mutationFactor]

/-- The factor for a non-negative entry; for `0` both cases give `1`. -/
theorem mutationFactor_natCast (a : ℕ) :
    mutationFactor q X a = (mutationProduct q X⁻¹ a)⁻¹ := by
  rcases a.eq_zero_or_pos with rfl | ha
  · simp [mutationFactor, mutationProduct]
  · rw [mutationFactor, if_neg (by omega), Int.natAbs_natCast]

/-- The factor for the entry `-1` is `1 + q X`. -/
theorem mutationFactor_neg_one : mutationFactor q X (-1) = 1 + q • X := by
  simp [mutationFactor, mutationProduct]

/-- The factor for the entry `1` is `(1 + q X⁻¹)⁻¹`. -/
theorem mutationFactor_one : mutationFactor q X 1 = (1 + q • X⁻¹)⁻¹ := by
  simp [mutationFactor, mutationProduct]

/-- Inverting the variable and changing the sign of the entry inverts the factor. -/
theorem mutationFactor_inv (n : ℤ) :
    mutationFactor q X⁻¹ (-n) = (mutationFactor q X n)⁻¹ := by
  obtain ⟨a, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [mutationFactor_neg, mutationFactor_natCast, inv_inv]
  · rw [neg_neg, mutationFactor_natCast, mutationFactor_neg, inv_inv]

/-- For `q = 1` the factor is `(1 + X ^ (-sgn n)) ^ (-n)`, as in the classical mutation. -/
theorem mutationFactor_classical (n : ℤ) :
    mutationFactor (1 : R) X n = (1 + X ^ (-n.sign)) ^ (-n) := by
  obtain ⟨a, rfl | rfl⟩ := n.eq_nat_or_neg
  · rcases a.eq_zero_or_pos with rfl | ha
    · simp [mutationFactor_zero]
    · rw [mutationFactor_natCast, mutationProduct_classical, Int.sign_natCast_of_ne_zero ha.ne',
        zpow_neg_one, zpow_neg, zpow_natCast]
  · rcases a.eq_zero_or_pos with rfl | ha
    · simp [mutationFactor_zero]
    · rw [mutationFactor_neg, mutationProduct_classical, Int.sign_neg,
        Int.sign_natCast_of_ne_zero ha.ne', neg_neg, neg_neg, zpow_one, zpow_natCast]

end Factor

section Mutation

open Skein.QuantumTorus

variable {R : Type*} [CommRing R] [IsDomain R] {ι : Type*} [DecidableEq ι]
  {Λ : Type*} [AddCommGroup Λ] [UniqueSums Λ] {ω : Λ →+ Λ →+ ℤ}
  {Λ' : Type*} [AddCommGroup Λ'] [UniqueSums Λ'] {ω' : Λ' →+ Λ' →+ ℤ}

/-- The quantum mutation in the direction `k` multiplies the coordinate `X i`, for `i ≠ k`, by the
factor for the entry `ε i k`, with the parameter of the direction. -/
theorem isQuantumXMutation_apply {N : ℕ} {t : Rˣ} {d : ι → ℕ} {ε : Matrix ι ι ℤ} {k : ι} {qk : Rˣ}
    {X : ι → FractionField R t ω} {X' : ι → FractionField R t ω'}
    {μ : FractionField R t ω' ≃ₐ[R] FractionField R t ω}
    (h : Cluster.IsQuantumXMutation N t d ε k qk X X' μ) {i : ι} (hi : i ≠ k) :
    μ (X' i) = X i * mutationFactor (qk : R) (X k) (ε i k) := by
  obtain ⟨h₁, h₂⟩ := h.2.2.2.2.2.2.2 i hi
  rcases le_or_gt (ε i k) 0 with h0 | h0
  · rw [h₁ h0, mutationFactor, if_pos h0, mutationProduct]
  · rw [h₂ h0.le, mutationFactor, if_neg h0.not_ge, mutationProduct]

end Mutation

end Published3.QuantumCluster.MutationFactorSanity
