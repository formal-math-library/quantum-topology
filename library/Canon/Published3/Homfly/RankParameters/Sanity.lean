/-
Tests for the parameters of the framed Homfly skein for the quantum invariants of SU(N).
-/
import Canon.Homfly.Specialisation
import Canon.Lemmas.Links3.QuantumGroup.WordCoordinates
import Canon.Published3.Homfly.RankParameters
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the parameters of the framed Homfly skein for `SU(N)`

* `iff_powers`: the equations `x = s^(-1/N)` and `v = s^(-N)`.
* `skein_relation`, `curl`, `circle`: the braiding `x Ř` of the fundamental representation, for
  Jimbo's R-matrix `Ř` with the parameter `s`, satisfies the three relations of the framed Homfly
  skein with these parameters; the quantum dimensions are taken with the weights `s^(N-1-2b)`.
* `rankSubstitution_eq`: these are the values of the specialisation of the framed Homfly polynomial.
* `rank_two`: the values for `SU(2)`.
-/

namespace Published3.HomflyRankParametersSanity

open scoped TensorProduct

variable {R : Type*} [CommRing R]

/-- The parameters for `SU(N)` are the triples with `x^N = s⁻¹` and `v = s^(-N)`. -/
theorem iff_powers (N : ℕ) (x v s : Rˣ) :
    (x, v, s) = homflyRankParameters x⁻¹ N ↔ x ^ N = s⁻¹ ∧ v = (s ^ N)⁻¹ := by
  simp only [homflyRankParameters, Prod.mk.injEq, inv_inv, true_and]
  constructor
  · rintro ⟨rfl, rfl⟩
    simp [pow_mul]
  · rintro ⟨h, rfl⟩
    have hs : s = x⁻¹ ^ N := by rw [inv_pow, h, inv_inv]
    exact ⟨by rw [pow_mul, ← hs], hs⟩

/-- For `SU(2)` the parameters are `t⁻¹`, `t⁻⁴` and `t²`. -/
theorem rank_two (t : Rˣ) : homflyRankParameters t 2 = (t⁻¹, (t ^ 4)⁻¹, t ^ 2) := rfl

/-- A part of the quantum dimension. -/
theorem mul_sum_range (s : Rˣ) (N m : ℕ) :
    ((s : R) - ((s⁻¹ : Rˣ) : R)) *
        ∑ b ∈ Finset.range m, ((s ^ ((N : ℤ) - 1 - 2 * b) : Rˣ) : R) =
      ((s ^ N : Rˣ) : R) - ((s ^ ((N : ℤ) - 2 * m) : Rˣ) : R) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul, ← Units.val_mul, ← Units.val_mul,
      ← zpow_one_add, ← zpow_neg_one, ← zpow_add,
      show (1 : ℤ) + (N - 1 - 2 * m) = N - 2 * m by ring,
      show (-1 : ℤ) + (N - 1 - 2 * m) = N - 2 * (m + 1 : ℕ) by push_cast; ring]
    ring

/-- The value of the trivial circle is the quantum dimension of the fundamental representation. -/
theorem circle (t : Rˣ) (N : ℕ) :
    let (_, v, s) := homflyRankParameters t N
    ((s : R) - ((s⁻¹ : Rˣ) : R)) * ∑ b : Fin N, ((s ^ ((N : ℤ) - 1 - 2 * b) : Rˣ) : R) =
      ((v⁻¹ : Rˣ) : R) - v := by
  show ((t ^ N : Rˣ) - ((t ^ N)⁻¹ : Rˣ) : R) *
    ∑ b : Fin N, (((t ^ N) ^ ((N : ℤ) - 1 - 2 * b) : Rˣ) : R) =
      (((t ^ (N * N))⁻¹⁻¹ : Rˣ) : R) - ((t ^ (N * N))⁻¹ : Rˣ)
  rw [Fin.sum_univ_eq_sum_range fun b => (((t ^ N) ^ ((N : ℤ) - 1 - 2 * b) : Rˣ) : R),
    mul_sum_range, inv_inv, pow_mul, show (N : ℤ) - 2 * N = -N by ring, zpow_neg, zpow_natCast]

/-- An operator with `J² = w J + 1` is invertible, and its multiples satisfy a skein relation. -/
theorem exists_equiv {M : Type*} [AddCommGroup M] [Module R M] (t : Rˣ) (w : R)
    (J : Module.End R M) (hJ : J * J = w • J + 1) :
    ∃ c : M ≃ₗ[R] M, c.toLinearMap = ((t⁻¹ : Rˣ) : R) • J ∧
      (t : R) • c.toLinearMap - ((t⁻¹ : Rˣ) : R) • c.symm.toLinearMap = w • LinearMap.id := by
  have h1 : (((t⁻¹ : Rˣ) : R) • J) * ((t : R) • (J - w • 1)) = 1 := by
    rw [smul_mul_smul_comm, Units.inv_mul, one_smul, mul_sub, hJ, mul_smul_comm, mul_one,
      add_sub_cancel_left]
  have h2 : ((t : R) • (J - w • 1)) * (((t⁻¹ : Rˣ) : R) • J) = 1 := by
    rw [smul_mul_smul_comm, Units.mul_inv, one_smul, sub_mul, hJ, smul_mul_assoc, one_mul,
      add_sub_cancel_left]
  refine ⟨LinearEquiv.ofLinearMap _ _ h1 h2, rfl, ?_⟩
  show (t : R) • ((t⁻¹ : Rˣ) : R) • J - ((t⁻¹ : Rˣ) : R) • (t : R) • (J - w • 1) = w • 1
  rw [smul_smul, smul_smul, Units.mul_inv, Units.inv_mul, one_smul, one_smul, sub_sub_cancel]

/-- The crossing relation, for the braiding `x Ř` of the fundamental representation. -/
theorem skein_relation (t : Rˣ) (N : ℕ) :
    let (x, _, s) := homflyRankParameters t N
    ∃ c : (Fin N → R) ⊗[R] (Fin N → R) ≃ₗ[R] (Fin N → R) ⊗[R] (Fin N → R),
      c.toLinearMap = (x : R) • QuantumGroup.jimboRMatrix s N ∧
      ((x⁻¹ : Rˣ) : R) • c.toLinearMap - (x : R) • c.symm.toLinearMap =
        ((s : R) - ((s⁻¹ : Rˣ) : R)) • LinearMap.id := by
  show ∃ c : (Fin N → R) ⊗[R] (Fin N → R) ≃ₗ[R] (Fin N → R) ⊗[R] (Fin N → R),
    c.toLinearMap = ((t⁻¹ : Rˣ) : R) • QuantumGroup.jimboRMatrix (t ^ N) N ∧
      ((t⁻¹⁻¹ : Rˣ) : R) • c.toLinearMap - ((t⁻¹ : Rˣ) : R) • c.symm.toLinearMap =
        (((t ^ N : Rˣ) : R) - (((t ^ N)⁻¹ : Rˣ) : R)) • LinearMap.id
  generalize t ^ N = s
  have hs := s.mul_inv
  have hJ : QuantumGroup.jimboRMatrix s N * QuantumGroup.jimboRMatrix s N =
      ((s : R) - ((s⁻¹ : Rˣ) : R)) • QuantumGroup.jimboRMatrix s N + 1 := by
    refine ((Pi.basisFun R (Fin N)).tensorProduct (Pi.basisFun R (Fin N))).ext fun p => ?_
    obtain ⟨a, b⟩ := p
    simp only [Module.Basis.tensorProduct_apply, Module.End.mul_apply, LinearMap.add_apply,
      LinearMap.smul_apply, Module.End.one_apply]
    rcases lt_trichotomy a b with h | rfl | h
    · simp only [WordCoordinates.jimboRMatrix_basis, h.ne, h.ne', h, h.not_gt, if_true, if_false,
        add_zero]
      module
    · simp only [WordCoordinates.jimboRMatrix_basis, if_true, map_smul]
      match_scalars
      linear_combination hs
    · simp only [WordCoordinates.jimboRMatrix_basis, h.ne, h.ne', h, h.not_gt, if_true, if_false,
        map_add, map_smul, add_zero]
      module
  simpa only [inv_inv] using exists_equiv t _ _ hJ

/-- The curl relation: the trace of the braiding `x Ř` over the second factor, with the weights
`s^(N-1-2b)`, is `x v⁻¹`. -/
theorem curl (t : Rˣ) (N : ℕ) (a : Fin N) :
    let (x, v, s) := homflyRankParameters t N
    ∑ b : Fin N, ((s ^ ((N : ℤ) - 1 - 2 * b) : Rˣ) : R) *
        ((Pi.basisFun R (Fin N)).tensorProduct (Pi.basisFun R (Fin N))).repr
          ((x : R) • QuantumGroup.jimboRMatrix s N (Pi.single a 1 ⊗ₜ[R] Pi.single b 1)) (a, b) =
      ((x * v⁻¹ : Rˣ) : R) := by
  show ∑ b : Fin N, (((t ^ N) ^ ((N : ℤ) - 1 - 2 * b) : Rˣ) : R) *
        ((Pi.basisFun R (Fin N)).tensorProduct (Pi.basisFun R (Fin N))).repr
          (((t⁻¹ : Rˣ) : R) • QuantumGroup.jimboRMatrix (t ^ N) N
            (Pi.single a 1 ⊗ₜ[R] Pi.single b 1)) (a, b) =
      ((t⁻¹ * (t ^ (N * N))⁻¹⁻¹ : Rˣ) : R)
  rw [inv_inv, pow_mul]
  generalize t ^ N = s
  have hc : ∀ b, ((Pi.basisFun R (Fin N)).tensorProduct (Pi.basisFun R (Fin N))).repr
      (((t⁻¹ : Rˣ) : R) • QuantumGroup.jimboRMatrix s N (Pi.single a 1 ⊗ₜ[R] Pi.single b 1)) (a, b) =
        ((t⁻¹ : Rˣ) : R) * ((if b = a then (s : R) else 0) +
          if b < a then (s : R) - ((s⁻¹ : Rˣ) : R) else 0) := by
    intro b
    have h := WordCoordinates.jimboRMatrix_basis s a b
    rw [← Module.Basis.tensorProduct_apply, ← Module.Basis.tensorProduct_apply,
      Module.Basis.tensorProduct_apply, Pi.basisFun_apply, Pi.basisFun_apply] at h
    rw [map_smul, Finsupp.smul_apply, h, smul_eq_mul]
    rcases lt_trichotomy a b with hab | rfl | hab
    · simp [hab.ne, hab.ne', hab.not_gt]
    · simp
    · simp [hab.ne, hab.ne', hab]
  have hsum : ∑ b : Fin N, ((s ^ ((N : ℤ) - 1 - 2 * b) : Rˣ) : R) *
      (if b < a then (s : R) - ((s⁻¹ : Rˣ) : R) else 0) =
        ((s ^ N : Rˣ) : R) - ((s ^ ((N : ℤ) - 2 * a) : Rˣ) : R) := by
    rw [← mul_sum_range, mul_comm, Finset.sum_mul]
    refine (Fin.sum_univ_eq_sum_range (fun b : ℕ => ((s ^ ((N : ℤ) - 1 - 2 * b) : Rˣ) : R) *
      if b < (a : ℕ) then (s : R) - ((s⁻¹ : Rˣ) : R) else 0) N).trans ?_
    refine ((Finset.sum_congr rfl fun b hb => ?_).trans
      (Finset.sum_subset (Finset.range_mono a.isLt.le) fun b _ hb => ?_)).symm
    · rw [if_pos (Finset.mem_range.1 hb)]
    · rw [if_neg fun h => hb (Finset.mem_range.2 h), mul_zero]
  have hone : ((s ^ ((N : ℤ) - 1 - 2 * a) : Rˣ) : R) * s = ((s ^ ((N : ℤ) - 2 * a) : Rˣ) : R) := by
    rw [← Units.val_mul, ← zpow_add_one, show (N : ℤ) - 1 - 2 * a + 1 = N - 2 * a by ring]
  simp only [hc, mul_left_comm _ ((t⁻¹ : Rˣ) : R)]
  rw [← Finset.mul_sum]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [hsum]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, hone, Units.val_mul]
  ring

/-- The specialisation of the framed Homfly polynomial takes the indeterminates `x`, `v`, `s` to
these values. -/
theorem rankSubstitution_eq (N : ℕ) :
    let (x, v, s) := homflyRankParameters (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) N
    Homfly.rankSubstitution N = MvPolynomial.aeval ![(x : RatFunc ℚ), v, s] := by
  simp [homflyRankParameters, Homfly.rankSubstitution]

end Published3.HomflyRankParametersSanity
