import Canon.Other.Proofs.Lemmas.QuantumGroup.TensorWeight
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPower
import Canon.Other.Proofs.QuantumGroup.LusztigForm

/-!
# Divided powers on tensor products of modules

The coproducts of the divided powers of `E` and `F` in the integral form are those of the generic
quantum group, and the divided powers of `E` act on a tensor product accordingly at `q = ζ`.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Canon.LusztigSpecialisation

universe u

variable {I : Type} {D : CartanDatum I} {k : Type u} [Field k] [CharZero k] {ζ : kˣ}

section

attribute [local instance] lusztigForm.laurentRatFuncAlgebra lusztigForm.scalarTower_generic
  lusztigForm.isFractionRing_laurent lusztigForm.isDedekindDomain_laurent

lemma comul_dividedE_form (i : I) (r : ℕ) :
    Coalgebra.comul (R := LaurentPolynomial ℚ) (lusztigForm.dividedE D i r) =
      ∑ j ∈ Finset.range (r + 1), ((LaurentPolynomial.T ((D.d i : ℤ) *
          -((j : ℤ) * ((r : ℤ) - j))) : LaurentPolynomial ℚ) • lusztigForm.dividedE D i j) ⊗ₜ
        (lusztigForm.K D (Finsupp.single i (j : ℤ)) * lusztigForm.dividedE D i (r - j)) := by
  refine HopfSubalgebra.includeTensor_injective (K := RatFunc ℚ) (lusztigForm D)
    ((lusztigForm.includeTensor_comul D _).trans ?_)
  rw [map_sum]
  refine (QuantumGroup.comul_dividedE (R := D.rootLattice) (i := i) r).trans
    (Finset.sum_congr rfl fun j _ => ?_)
  rw [HopfSubalgebra.includeTensor_tmul, MulMemClass.coe_mul, SetLike.val_smul,
    QuantumGroup.laurent_smul_def, rationalLaurentHom_T, zpow_mul, zpow_natCast,
    TensorProduct.smul_tmul']
  simp [lusztigForm.K, lusztigForm.dividedE, CartanDatum.rootLattice]
  rfl

/-- The coproduct of `F_i^(r)` in the integral form. -/
theorem _root_.Canon.lusztigForm.comul_dividedF (i : I) (r : ℕ) :
    Coalgebra.comul (R := LaurentPolynomial ℚ) (lusztigForm.dividedF D i r) =
      ∑ j ∈ Finset.range (r + 1),
        ((LaurentPolynomial.T ((D.d i : ℤ) * ((j : ℤ) * ((r : ℤ) - j))) : LaurentPolynomial ℚ) •
          (lusztigForm.dividedF D i j *
            lusztigForm.K D (Finsupp.single i (-((r - j : ℕ) : ℤ))))) ⊗ₜ
          lusztigForm.dividedF D i (r - j) := by
  refine HopfSubalgebra.includeTensor_injective (K := RatFunc ℚ) (lusztigForm D) ?_
  rw [lusztigForm.includeTensor_comul, map_sum]
  show Coalgebra.comul (R := RatFunc ℚ) (QuantumGroup.dividedF i r : GenericQuantumGroup D) = _
  rw [QuantumGroup.comul_dividedF]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [HopfSubalgebra.includeTensor_tmul, SetLike.val_smul, QuantumGroup.laurent_smul_def,
    rationalLaurentHom_T, zpow_mul qVar (D.d i : ℤ), zpow_natCast, ← TensorProduct.smul_tmul']
  simp [lusztigForm.K, lusztigForm.dividedF, CartanDatum.rootLattice]
  rfl

end

/-- A divided power of `E` on a tensor product. -/
lemma tensorAction_dividedE (i : I) (r : ℕ) (X Y : FinDimModule k (LusztigSpecialisation D ζ))
    (x : X) (y : Y) :
    FinDimModule.tensorAction X Y (ofForm D ζ (lusztigForm.dividedE D i r)) (x ⊗ₜ[k] y) =
      ∑ j ∈ Finset.range (r + 1), (((ζ ^ D.d i) ^ (-((j : ℤ) * ((r : ℤ) - j))) : kˣ) : k) •
        (X.action (ofForm D ζ (lusztigForm.dividedE D i j)) x ⊗ₜ[k]
          Y.action (ofForm D ζ (lusztigForm.K D (Finsupp.single i (j : ℤ)) *
            lusztigForm.dividedE D i (r - j))) y) := by
  refine (smul_tmul_of_comul_eq_sum (comul_ofForm_of_eq_sum (comul_dividedE_form i r)) X Y x
    y).trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ofForm_smul, map_smul, LinearMap.smul_apply, TensorProduct.smul_tmul', evalLaurent_T,
    zpow_mul, zpow_natCast]

end Canon.LusztigSpecialisation

end
