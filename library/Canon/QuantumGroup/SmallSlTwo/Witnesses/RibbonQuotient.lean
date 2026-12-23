/-
The ribbon element of the small quantum group as the image of the one of the quotient of `U_q`.
-/
import Canon.Lemmas.HenningsSmall.RootExponential
import Canon.Lemmas.Hopf.Ribbon
import Canon.Lemmas.Hopf.RibbonMap
import Canon.Lemmas.QuantumSl2.BalancedInversion
import Canon.Models.QuantumSl2.SmallGroupLike
import Canon.QuantumGroup.SmallSlTwo.Witnesses.RMatrix

/-!
# The inverse of the ribbon element of `u_ζ(sl₂)` in the quotient of `U_q(sl₂)`

For the ribbon element `v = K⁻¹ u` of the quotient of `U_q(sl₂)` one has `Δ(v) R₂₁ R = v ⊗ v`,
and the product of its image with the ribbon element of `u_ζ(sl₂)` is central and group-like,
so it is one.

## Main results

* `HenningsSmall.comul_ribbonV_mul`: the coproduct of `v`.
* `QuantumGroup.SmallSlTwo.inverse_ribbonElement_eq_ofQuotient`: `r⁻¹ = π(v)`.
-/

noncomputable section

open TensorProduct HenningsSmall

universe u

namespace HenningsSmall

open UqSl2

variable {k : Type*} [Field k] {q : kˣ} {ℓ : ℕ} [IsSmallRoot q ℓ]

/-- `Δ(v) R₂₁ R = v ⊗ v`. -/
theorem comul_ribbonV_mul :
    Coalgebra.comul (R := k) (ribbonV q ℓ) *
        (TensorProduct.comm k _ _ (rMatrix q ℓ) * rMatrix q ℓ) =
      ribbonV q ℓ ⊗ₜ[k] ribbonV q ℓ := by
  have hR := isUniversalRMatrix_rMatrix (q := q) (ℓ := ℓ)
  have hu : Hopf.drinfeldElement k (rMatrix q ℓ) = drinfeldU q ℓ := by
    rw [Hopf.drinfeldElement_eq, drinfeldU]
    induction rMatrix q ℓ using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [ribbonV, Bialgebra.comul_mul, mul_assoc, ← hu, hR.comul_drinfeldElement_mul, comul_Kinv,
    Algebra.TensorProduct.tmul_mul_tmul]

end HenningsSmall

namespace QuantumGroup.SmallSlTwo

attribute [local instance] isSmallRoot

open UqSl2 (toSmall gen SmallU ribbonV)

variable {k : Type u} [Field k] (ζ : kˣ) (ℓ : ℕ)
  [hodd : Fact (Odd ℓ)] [hζ : Fact (IsPrimitiveRoot (ζ : k) ℓ)]

/-- `R_ζ` times the flip of the R-matrix of the quotient of `U_q(sl₂)` is one, in both orders. -/
theorem rMatrix_mul_comm :
    rMatrix ζ ℓ * TensorProduct.comm k _ _ (Algebra.TensorProduct.map (ofQuotient ζ ℓ)
        (ofQuotient ζ ℓ) (UqSl2.rMatrix ζ ℓ)) = 1 ∧
      TensorProduct.comm k _ _ (Algebra.TensorProduct.map (ofQuotient ζ ℓ)
        (ofQuotient ζ ℓ) (UqSl2.rMatrix ζ ℓ)) * rMatrix ζ ℓ = 1 := by
  have hu : IsUnit (Algebra.TensorProduct.map (ofQuotient ζ ℓ) (ofQuotient ζ ℓ)
      (UqSl2.rMatrix ζ ℓ)) :=
    (UqSl2.isUniversalRMatrix_rMatrix ζ ℓ).isUnit.map _
  have h := congrArg (Algebra.TensorProduct.map (ofQuotient ζ ℓ) (ofQuotient ζ ℓ))
    (UqSl2.thetaInv_mul_cartanInv_mul_rMatrix (q := ζ) (ℓ := ℓ))
  rw [map_mul, map_one] at h
  rw [rMatrix_eq_comm, ← Hopf.comm_mul, ← Hopf.comm_mul, h]
  have h' := hu.mul_right_cancel (b := _) (c := 1) (by rw [mul_assoc, h, mul_one, one_mul])
  rw [h']
  simp [Algebra.TensorProduct.one_def]

/-- The image of the ribbon element of the quotient is the inverse of the ribbon element. -/
theorem ribbonElement_mul_ofQuotient_ribbonV :
    ribbonElement ζ ℓ * ofQuotient ζ ℓ (UqSl2.ribbonV ζ ℓ) = 1 := by
  set r := ribbonElement ζ ℓ
  set r' := ofQuotient ζ ℓ (UqSl2.ribbonV ζ ℓ)
  set R' := Algebra.TensorProduct.map (ofQuotient ζ ℓ) (ofQuotient ζ ℓ) (UqSl2.rMatrix ζ ℓ)
  have hr : ∀ x, r * x = x * r := ribbonElement_central ζ ℓ
  have hr' : ∀ x, r' * x = x * r' := fun x => by
    obtain ⟨a, rfl⟩ := ofQuotient_surjective ζ ℓ x
    rw [← map_mul, (UqSl2.ribbonV_commute a).eq, map_mul]
  obtain ⟨hRR', hR'R⟩ := rMatrix_mul_comm ζ ℓ
  have hRR'2 : TensorProduct.comm k _ _ (rMatrix ζ ℓ) * R' = 1 := by
    have h := congrArg (TensorProduct.comm k _ _) hRR'
    rw [Hopf.comm_mul, TensorProduct.comm_comm] at h
    simpa [Algebra.TensorProduct.one_def] using h
  have hR'R2 : R' * TensorProduct.comm k _ _ (rMatrix ζ ℓ) = 1 := by
    have h := congrArg (TensorProduct.comm k _ _) hR'R
    rw [Hopf.comm_mul, TensorProduct.comm_comm] at h
    simpa [Algebra.TensorProduct.one_def] using h
  set M := TensorProduct.comm k _ _ (rMatrix ζ ℓ) * rMatrix ζ ℓ
  set M' := TensorProduct.comm k _ _ R' * R'
  have hMM' : M * M' = 1 := by
    rw [mul_assoc, ← mul_assoc (rMatrix ζ ℓ), hRR', one_mul, hRR'2]
  have hM'M : M' * M = 1 := by
    rw [mul_assoc, ← mul_assoc R', hR'R2, one_mul, hR'R]
  have hΔ' : Coalgebra.comul (R := k) r' * M' = r' ⊗ₜ[k] r' := by
    have h := congrArg (Algebra.TensorProduct.map (ofQuotient ζ ℓ) (ofQuotient ζ ℓ))
      (comul_ribbonV_mul (q := ζ) (ℓ := ℓ))
    rw [map_mul, map_mul, Algebra.TensorProduct.map_tmul, ← comul_ofQuotient,
      ← Hopf.comm_map (A := UqSl2.SmallU ζ ℓ) (ofQuotient ζ ℓ) (UqSl2.rMatrix ζ ℓ)] at h
    exact h
  have hΔ := comul_ribbonElement_mul ζ ℓ
  have hΔr : Coalgebra.comul (R := k) r = (r ⊗ₜ[k] r) * M' := by
    rw [← hΔ, mul_assoc, hMM', mul_one]
  have hΔr' : Coalgebra.comul (R := k) r' = (r' ⊗ₜ[k] r') * M := by
    rw [← hΔ', mul_assoc, hM'M, mul_one]
  have hc : ∀ z : SmallSlTwo ζ ℓ ⊗[k] SmallSlTwo ζ ℓ, (r' ⊗ₜ[k] r') * z = z * (r' ⊗ₜ[k] r') := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [hr']
    | add u v hu hv => rw [mul_add, add_mul, hu, hv]
  refine eq_one_of_central_of_isGroupLike ζ ℓ
    (fun x => by rw [mul_assoc, hr', ← mul_assoc, hr, mul_assoc]) ⟨?_, ?_⟩
  · have hε : Coalgebra.counit (R := k) r' = 1 := by
      rw [show r' = (equivQuotient ζ ℓ).symm (UqSl2.ribbonV ζ ℓ) from rfl,
        CoalgHomClass.counit_comp_apply]
      exact (UqSl2.isUniversalRMatrix_rMatrix ζ ℓ).counit_eq_one_of_comul_mul
        UqSl2.ribbonV_isUnit comul_ribbonV_mul
    rw [Bialgebra.counit_mul, counit_ribbonElement, hε, mul_one]
  · rw [Bialgebra.comul_mul, hΔr, hΔr', mul_assoc, ← mul_assoc M', ← hc M', mul_assoc, hM'M,
      mul_one, Algebra.TensorProduct.tmul_mul_tmul]

variable {ζ ℓ}

/-- `r⁻¹ = π(v)`. -/
theorem inverse_ribbonElement_eq_ofQuotient :
    Ring.inverse (ribbonElement ζ ℓ) = ofQuotient ζ ℓ (ribbonV ζ ℓ) := by
  rw [← mul_one (Ring.inverse (ribbonElement ζ ℓ)), ← ribbonElement_mul_ofQuotient_ribbonV ζ ℓ,
    ← mul_assoc, Ring.inverse_mul_cancel _ (isUnit_ribbonElement ζ ℓ), one_mul]

variable [NeZero ℓ]

omit hodd in
/-- `[m] = (ζ^m - ζ^(-m)) / (ζ - ζ⁻¹)` as a quantum number modulo `ℓ`. -/
theorem balancedInt_eq_quantumNumber (hℓ : 3 ≤ ℓ) (m : ℕ) :
    balancedInt ζ (m : ℤ) = quantumNumber ζ (m : ZMod ℓ) := by
  have hq := hζ.out.pow_eq_one
  rw [quantumNumber, eq_div_iff (rootExp_sub_inv_ne_zero (ℓ := ℓ) hζ.out hℓ),
    rootExp_neg hq, rootExp_natCast hq, ← Units.val_inv_eq_inv_val,
    balancedInt_natCast_mul_sub, ← inv_pow, Units.val_inv_eq_inv_val]

end QuantumGroup.SmallSlTwo

end
