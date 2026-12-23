import Canon.RingTheory.Polynomial.QuotientAlgebra
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases

noncomputable section

open Polynomial

namespace AdjoinRoot

variable {R : Type*} [CommRing R]

/-- The standard basis vector of index `i` is `ξ ^ i` (Shoup's `ξ^{i-1}` for index `i-1`). -/
theorem standardBasis_apply {f : R[X]} (hf : IsUnit f.leadingCoeff) (i : Fin f.natDegree) :
    standardBasis hf i = root f ^ (i : ℕ) := by
  rw [standardBasis, Module.Basis.reindex_apply, Module.Basis.map_apply, PowerBasis.basis_eq_pow,
    AlgEquiv.toLinearEquiv_apply, map_pow, powerBasis'_gen, algEquivOfAssociated_root]
  rfl

/-- Over a field with `f ≠ 0`, the standard basis is Mathlib's `(AdjoinRoot.powerBasis _).basis`,
the standard basis of the rung-1 algebra `F[X]/(f)`. -/
theorem standardBasis_eq_powerBasis {K : Type*} [Field K] {f : K[X]}
    (hf : IsUnit f.leadingCoeff) (h0 : f ≠ 0) (i : Fin f.natDegree) :
    standardBasis hf i = (powerBasis h0).basis (Fin.cast (powerBasis_dim h0).symm i) := by
  rw [standardBasis_apply, PowerBasis.basis_eq_pow, powerBasis_gen]
  rfl

/-- The canonical representative of `α` represents `α`: `[rep(α)]_f = α`. -/
theorem mk_rep {f : R[X]} (hf : IsUnit f.leadingCoeff) (α : AdjoinRoot f) :
    mk f (rep hf α) = α := by
  obtain ⟨p, rfl⟩ := mk_surjective α
  have hg := monic_mul_C_of_leadingCoeff_mul_eq_one hf.mul_val_inv
  change mk f (p %ₘ (f * C (↑hf.unit⁻¹ : R))) = mk f p
  rw [mk_eq_mk]
  exact (dvd_mul_right f _).trans (mk_eq_mk.mp (mk_leftInverse hg (mk _ p)))

/-- Over a nontrivial ring, `deg rep(α) < deg f`. -/
theorem degree_rep_lt [Nontrivial R] {f : R[X]} (hf : IsUnit f.leadingCoeff)
    (α : AdjoinRoot f) : (rep hf α).degree < f.degree := by
  obtain ⟨p, rfl⟩ := mk_surjective α
  change (p %ₘ (f * C (↑hf.unit⁻¹ : R))).degree < f.degree
  calc _ < (f * C (↑hf.unit⁻¹ : R)).degree :=
        degree_modByMonic_lt _ (monic_mul_C_of_leadingCoeff_mul_eq_one hf.mul_val_inv)
    _ = f.degree := by
      rw [degree_mul' (by rw [leadingCoeff_C, hf.mul_val_inv]; exact one_ne_zero),
        degree_C (Units.ne_zero _), add_zero]

/-- Degenerate case `ℓ = 0` (over any commutative ring, including the zero ring): then `E = 0`
and `rep(α) = 0` for every `α`. -/
theorem rep_eq_zero_of_natDegree_eq_zero {f : R[X]} (hf : IsUnit f.leadingCoeff)
    (h : f.natDegree = 0) (α : AdjoinRoot f) : rep hf α = 0 := by
  nontriviality R
  by_contra hne
  have hlt := degree_rep_lt hf α
  have hf0 : f.degree ≤ 0 := degree_le_of_natDegree_le h.le
  exact absurd ((zero_le_degree_iff.mpr hne).trans_lt (hlt.trans_le hf0)) (lt_irrefl 0)

/-- Modulo `f = X² + 1` (over any nontrivial ring), the canonical representative of
`[X³ + 2]` is `2 - X`, of the form `a + bX`. -/
theorem rep_X_pow_three_add_two [Nontrivial R]
    (hf : IsUnit (X ^ 2 + 1 : R[X]).leadingCoeff) :
    rep hf (mk (X ^ 2 + 1) (X ^ 3 + C 2)) = C 2 - X := by
  have hm : (X ^ 2 + 1 : R[X]).Monic := by
    simpa only [C_1] using monic_X_pow_add_C (1 : R) two_ne_zero
  have hu : (↑hf.unit⁻¹ : R) = 1 := by
    have h1 : hf.unit = 1 := Units.ext (by rw [IsUnit.unit_spec]; exact hm.leadingCoeff)
    rw [h1, inv_one, Units.val_one]
  have h2 : (X ^ 2 + 1 : R[X]).natDegree = 2 := by compute_degree!
  change (X ^ 3 + C 2) %ₘ ((X ^ 2 + 1) * C (↑hf.unit⁻¹ : R)) = C 2 - X
  rw [hu, C_1, mul_one,
    modByMonic_eq_of_dvd_sub hm (p₂ := C 2 - X) ⟨X, by ring⟩,
    (modByMonic_eq_self_iff hm).mpr]
  refine degree_lt_degree ?_
  rw [h2]
  exact lt_of_le_of_lt (by compute_degree!) one_lt_two

end AdjoinRoot

namespace Polynomial

theorem companionMatrix_X_sq_sub_one (hf : IsUnit (X ^ 2 - C 1 : ℚ[X]).leadingCoeff) :
    (companionMatrix (X ^ 2 - C 1 : ℚ[X]) hf).submatrix
      (Fin.cast (natDegree_X_pow_sub_C (n := 2) (r := (1 : ℚ))).symm)
      (Fin.cast (natDegree_X_pow_sub_C (n := 2) (r := (1 : ℚ))).symm) = !![0, 1; 1, 0] := by
  have hu : (↑hf.unit⁻¹ : ℚ) = 1 := by
    rw [Units.val_inv_eq_inv_val, IsUnit.unit_spec, leadingCoeff_X_pow_sub_C two_pos, inv_one]
  have hd : (X ^ 2 - C 1 : ℚ[X]).natDegree = 2 := natDegree_X_pow_sub_C
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [companionMatrix, Matrix.submatrix_apply, Matrix.of_apply, Fin.val_cast, hd, hu] <;>
    norm_num [coeff_X_pow, coeff_C, coeff_one]

theorem companionMatrix_quadratic
    (hf : IsUnit (C 2 * X ^ 2 + C 4 * X + C 6 : ℚ[X]).leadingCoeff) :
    (companionMatrix (C 2 * X ^ 2 + C 4 * X + C 6 : ℚ[X]) hf).submatrix
      (Fin.cast (natDegree_quadratic (b := (4 : ℚ)) (c := 6) two_ne_zero).symm)
      (Fin.cast (natDegree_quadratic (b := (4 : ℚ)) (c := 6) two_ne_zero).symm) =
      !![0, 1; -3, -2] := by
  have hd : (C 2 * X ^ 2 + C 4 * X + C 6 : ℚ[X]).natDegree = 2 :=
    natDegree_quadratic two_ne_zero
  have hu : (↑hf.unit⁻¹ : ℚ) = 2⁻¹ := by
    rw [Units.val_inv_eq_inv_val, IsUnit.unit_spec, leadingCoeff_quadratic two_ne_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [companionMatrix, Matrix.submatrix_apply, Matrix.of_apply, Fin.val_cast, hd, hu] <;>
    norm_num [coeff_X_pow, coeff_C, coeff_X]

end Polynomial

/-- The minimal polynomial of `√2` over `ℚ` (Mathlib's `minpoly`) is `X² - 2`. -/
theorem minpoly_sqrt_two : minpoly ℚ (√2 : ℝ) = X ^ 2 - C 2 := by
  refine (minpoly.eq_of_irreducible_of_monic ?_ ?_ (monic_X_pow_sub_C _ two_ne_zero)).symm
  · refine X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb =>
      irrational_sqrt_two.ne_rat |b| ?_
    rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, ← Rat.cast_pow, hb]
    norm_num
  · rw [aeval_sub, aeval_X_pow, aeval_C, map_ofNat, Real.sq_sqrt zero_le_two, sub_self]

namespace AdjoinRoot

/-- On a concrete polynomial: for `f = X² - 1` over `ℚ`, the standard basis vector of index
`1` is `ξ = [X]_f`, not `1`. Catches a basis listed in the reverse order `ξ^{ℓ-1}, …, 1`.
Catalogue: nt-con-polynomial-quotient-algebra-f-x-f-and-its-standard-basis. -/
theorem standardBasis_X_sq_sub_one_one (hf : IsUnit (X ^ 2 - C 1 : ℚ[X]).leadingCoeff) :
    standardBasis hf (Fin.cast (natDegree_X_pow_sub_C (n := 2) (r := (1 : ℚ))).symm 1) =
      root (X ^ 2 - C 1 : ℚ[X]) := by
  rw [standardBasis_apply, Fin.val_cast, Fin.val_one, pow_one]

/-- Over `ℚ`: modulo `X² + 1`, the canonical representative of `[X³ + 2]` is `2 - X`.
Catches a sign flip (the negated remainder).
Catalogue: nt-def-canonical-representative-of-a-residue-class-in-r-x-f. -/
theorem rep_X_pow_three_add_two_rat (hf : IsUnit (X ^ 2 + 1 : ℚ[X]).leadingCoeff) :
    rep hf (mk (X ^ 2 + 1) (X ^ 3 + C 2)) = C 2 - X :=
  rep_X_pow_three_add_two hf

end AdjoinRoot
