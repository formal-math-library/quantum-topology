import Canon.Topology.Knot.Braid.Burau.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

noncomputable section

namespace BurauWideningIntNegOne

open BraidGroup Matrix

/-- The Burau matrix of `σ_1` on `2` strands, at a unit `x` of any commutative ring, is
`(1 - x, x; 1, 0)` (columns are images).

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev knot invariants, Exercise 17,
unnumbered within exercise.
Catalogue: qt-con-burau-representation. -/
theorem burauAt_two_sigma_zero {R : Type*} [CommRing R] (x : Rˣ) :
    ((burauAt R x 2 (sigma ⟨0, by omega⟩) : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      !![1 - (x : R), x; 1, 0] := by
  change LinearMap.toMatrix' ((PresentedGroup.toGroup _ (PresentedGroup.of _) :
    LinearMap.GeneralLinearGroup R (Fin 2 → R)) : (Fin 2 → R) →ₗ[R] (Fin 2 → R)) = _
  rw [PresentedGroup.toGroup.of]
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp only [burauGen, burauBlock, Fin.val_eq_zero_iff, Fin.isValue, coordOfNat, Order.lt_two_iff,
      zero_le, ↓reduceDIte, Fin.zero_eta, zero_add, Std.le_refl, Fin.mk_one, one_mul, zero_mul,
      add_zero, LinearMap.toMatrix'_apply, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte,
      Pi.single_eq_same, mul_one, ne_eq, one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne,
      mul_zero, of_apply, cons_val', cons_val_zero, cons_val_fin_one, zero_ne_one, cons_val_one,
      Fin.coe_ofNat_eq_mod, Nat.mod_succ]

/-- The widened instance, fact (1): over `R = ℤ` at the unit `x = -1`, `burauAt` sends `σ_1 ∈ B_2`
to `(2, -1; 1, 0)`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev knot invariants, Exercise 17,
unnumbered within exercise.
Catalogue: qt-con-burau-representation. -/
theorem burauAt_int_negOne_two_sigma_zero :
    ((burauAt ℤ (-1) 2 (sigma ⟨0, by omega⟩) : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![2, -1; 1, 0] := by
  rw [burauAt_two_sigma_zero, Units.val_neg, Units.val_one]
  norm_num

/-- The widened instance is not degenerate: over `ℤ` at `x = -1` the image of `σ_1 ∈ B_2` is not
the identity.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev knot invariants, Exercise 17,
unnumbered within exercise.
Catalogue: qt-con-burau-representation. -/
theorem burauAt_int_negOne_two_sigma_zero_ne_one :
    burauAt ℤ (-1) 2 (sigma ⟨0, by omega⟩) ≠ 1 := by
  intro h
  have h01 : ((burauAt ℤ (-1) 2 (sigma ⟨0, by omega⟩) : GL (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ) 0 1 = (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 1 := by
    rw [h, Units.val_one]
  rw [burauAt_int_negOne_two_sigma_zero] at h01
  simp at h01

/-- The source's standing assumption fails at the widened instance, fact (2): the ring `ℤ` is not
the source's ring `ℤ[x^{±1}]`, not even up to a ring isomorphism.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev knot invariants, Exercise 17,
unnumbered within exercise.
Catalogue: qt-con-burau-representation. -/
theorem not_nonempty_int_ringEquiv_laurent :
    ¬ Nonempty (ℤ ≃+* LaurentPolynomial ℤ) := by
  rintro ⟨e⟩
  have hk : (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) =
      ((e.symm (LaurentPolynomial.T 1) : ℤ) : LaurentPolynomial ℤ) := by
    rw [← eq_intCast e, RingEquiv.apply_symm_apply]
  have h1 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)) hk
  have h2 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)) hk
  rw [LaurentPolynomial.eval₂_T, map_intCast] at h1 h2
  simp only [zpow_one, Units.val_one, Units.val_neg, Int.cast_id] at h1 h2
  omega

/-- The source's standing assumption fails at the widened instance, on the unit: `x = -1` in `ℤ`
satisfies `x² = 1`, while the source's variable `x = T 1` of `ℤ[x^{±1}]` does not.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev knot invariants, Exercise 17,
unnumbered within exercise.
Catalogue: qt-con-burau-representation. -/
theorem negOne_sq_eq_one_and_T_one_sq_ne_one :
    ((-1 : ℤˣ) : ℤ) ^ 2 = 1 ∧ (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) ^ 2 ≠ 1 := by
  refine ⟨by norm_num, fun h => ?_⟩
  have h2 := congrArg
    (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 (2 : ℚ) two_ne_zero)) h
  rw [map_pow, LaurentPolynomial.eval₂_T, map_one, zpow_one, Units.val_mk0] at h2
  norm_num at h2

/-- The printed case given back: at `R = ℤ[x^{±1}]`, `x = T 1`, the Burau matrix of `σ_1 ∈ B_2`
is the source's `(1 - x, x; 1, 0)`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev knot invariants, Exercise 17,
unnumbered within exercise.
Catalogue: qt-con-burau-representation. -/
theorem burau_two_sigma_zero :
    ((burau 2 (sigma ⟨0, by omega⟩) : GL (Fin 2) (LaurentPolynomial ℤ)) :
      Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)) =
      !![1 - LaurentPolynomial.T 1, LaurentPolynomial.T 1; 1, 0] := by
  rw [burau, burauAt_two_sigma_zero, IsUnit.unit_spec]

end BurauWideningIntNegOne

end
