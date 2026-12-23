/-
Tests for the twisted comultiplication and the twisted R-matrix.
-/
import Canon.Published3.Hopf.TwistedRMatrix
import Canon.Hopf.QuasitriangularQuasiHopf
import Canon.Hopf.TwistedQuasiBialgebra
import Canon.Lemmas.Links3.Hopf.PermTwistFlip

/-!
# Tests for twisted comultiplications and R-matrices
-/

namespace Published3

namespace TwistedRMatrixSanity

open scoped TensorProduct

open AdicAlgebra

section General

variable {k : Type*} [CommRing k] {I : Ideal k} {H : Type*} [Ring H] [Algebra k H]

/-- The twist intertwines the twisted and the old comultiplication: `J Δᴶ(x) = Δ(x) J`. -/
theorem mul_twistComul (J : (completion I (H ⊗[k] H))ˣ) (Δ : H →ₐ[k] completion I (H ⊗[k] H))
    (x : H) : J.val * twistComul J Δ x = Δ x * J.val := by
  change J.val * (J⁻¹.val * Δ x * J.val) = _
  rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]

/-- Twisting by `J` and then by `K` is twisting by `J K`. -/
theorem twistComul_twistComul (J K : (completion I (H ⊗[k] H))ˣ)
    (Δ : H →ₐ[k] completion I (H ⊗[k] H)) :
    twistComul K (twistComul J Δ) = twistComul (J * K) Δ := by
  refine AlgHom.ext fun x => ?_
  change K⁻¹.val * (J⁻¹.val * Δ x * J.val) * K.val = (J * K)⁻¹.val * Δ x * (J * K).val
  simp only [mul_inv_rev, Units.val_mul, mul_assoc]

/-- The comultiplication of the twist `Qᴶ` of a quasi-bialgebra `Q` is the twisted
comultiplication. -/
theorem comul_eq_twistComul {Q : Hopf.AdicQuasiBialgebra I H} {J : (completion I (H ⊗[k] H))ˣ}
    {Δ' : H →ₐ[k] completion I (H ⊗[k] H)} {Φ' : completion I ((H ⊗[k] H) ⊗[k] H)}
    (h : Q.IsTwistedBy J Δ' Φ') : Δ' = twistComul J Q.comul :=
  AlgHom.ext h.comul

/-- The flip of the two factors is its own inverse. -/
theorem flip_flip (x : completion I (H ⊗[k] H)) :
    map I (Algebra.TensorProduct.comm k H H).toAlgHom
      (map I (Algebra.TensorProduct.comm k H H).toAlgHom x) = x := by
  have e : (Algebra.TensorProduct.comm k H H).toAlgHom.comp
      (Algebra.TensorProduct.comm k H H).toAlgHom = AlgHom.id k (H ⊗[k] H) :=
    AlgHom.ext fun y => (Algebra.TensorProduct.comm k H H).left_inv y
  rw [← AlgHom.comp_apply, ← map_comp, e, map_id, AlgHom.id_apply]

/-- Twisting an R-matrix by `J` and then by `K` is twisting it by `J K`. -/
theorem twistRMatrix_twistRMatrix (J K : (completion I (H ⊗[k] H))ˣ)
    (R : completion I (H ⊗[k] H)) :
    twistRMatrix K (twistRMatrix J R) = twistRMatrix (J * K) R := by
  simp only [twistRMatrix, mul_inv_rev, Units.val_mul, map_mul, mul_assoc]

/-- The twisted R-matrix is an R-matrix for the twisted comultiplication: if `R Δ(x) = Δᵒᵖ(x) R`,
then `Rᴶ Δᴶ(x) = (Δᴶ)ᵒᵖ(x) Rᴶ`. -/
theorem twistRMatrix_mul_twistComul (J : (completion I (H ⊗[k] H))ˣ)
    (Δ : H →ₐ[k] completion I (H ⊗[k] H)) (R : completion I (H ⊗[k] H)) (x : H)
    (h : R * Δ x = map I (Algebra.TensorProduct.comm k H H).toAlgHom (Δ x) * R) :
    twistRMatrix J R * twistComul J Δ x =
      map I (Algebra.TensorProduct.comm k H H).toAlgHom (twistComul J Δ x) * twistRMatrix J R := by
  have e : map I (Algebra.TensorProduct.comm k H H).toAlgHom J.val *
      map I (Algebra.TensorProduct.comm k H H).toAlgHom J⁻¹.val = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  calc twistRMatrix J R * twistComul J Δ x
      = map I (Algebra.TensorProduct.comm k H H).toAlgHom J⁻¹.val * R *
          (J.val * twistComul J Δ x) := by rw [twistRMatrix, mul_assoc]
    _ = map I (Algebra.TensorProduct.comm k H H).toAlgHom J⁻¹.val * (R * Δ x) * J.val := by
        rw [mul_twistComul]
        simp only [mul_assoc]
    _ = map I (Algebra.TensorProduct.comm k H H).toAlgHom J⁻¹.val *
          map I (Algebra.TensorProduct.comm k H H).toAlgHom (Δ x) *
          (map I (Algebra.TensorProduct.comm k H H).toAlgHom J.val *
            map I (Algebra.TensorProduct.comm k H H).toAlgHom J⁻¹.val) * R * J.val := by
        rw [h, e, mul_one]
        simp only [mul_assoc]
    _ = map I (Algebra.TensorProduct.comm k H H).toAlgHom (J⁻¹.val * Δ x * J.val) *
          twistRMatrix J R := by
        simp only [twistRMatrix, map_mul, mul_assoc]

/-- The R-matrix `J₂₁ J⁻¹` is twisted by `J` to `1`. -/
theorem twistRMatrix_flip_mul_inv (J : (completion I (H ⊗[k] H))ˣ) :
    twistRMatrix J (map I (Algebra.TensorProduct.comm k H H).toAlgHom J.val * J⁻¹.val) = 1 := by
  rw [twistRMatrix, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul, Units.inv_mul]

/-- An invertible element `R` twists its flip `R₂₁` back to `R`. -/
theorem twistRMatrix_flip (R : (completion I (H ⊗[k] H))ˣ) :
    twistRMatrix R (map I (Algebra.TensorProduct.comm k H H).toAlgHom R.val) = R.val := by
  rw [twistRMatrix, ← map_mul, Units.inv_mul, map_one, one_mul]

/-- The R-matrix `R` of a quasitriangular quasi-Hopf algebra twists the opposite comultiplication
to the comultiplication. -/
theorem twistComul_rMatrix (Q : Hopf.QuasitriangularQuasiHopfAlgebra I H) :
    twistComul Q.rMatrix ((map I (Algebra.TensorProduct.comm k H H).toAlgHom).comp Q.comul) =
      Q.comul := by
  refine AlgHom.ext fun x => Q.rMatrix.isUnit.mul_left_cancel ?_
  rw [mul_twistComul, Q.rMatrix_comul]
  rfl

/-- A triangular R-matrix stays triangular: if `R₂₁ R = 1`, then `Rᴶ₂₁ Rᴶ = 1`.  In particular the
twist `J₂₁⁻¹ J` of `R = 1` is triangular. -/
theorem flip_mul_twistRMatrix (J : (completion I (H ⊗[k] H))ˣ) (R : completion I (H ⊗[k] H))
    (h : map I (Algebra.TensorProduct.comm k H H).toAlgHom R * R = 1) :
    map I (Algebra.TensorProduct.comm k H H).toAlgHom (twistRMatrix J R) * twistRMatrix J R =
      1 := by
  have e : map I (Algebra.TensorProduct.comm k H H).toAlgHom J.val *
      map I (Algebra.TensorProduct.comm k H H).toAlgHom J⁻¹.val = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  calc map I (Algebra.TensorProduct.comm k H H).toAlgHom (twistRMatrix J R) * twistRMatrix J R
      = J⁻¹.val * map I (Algebra.TensorProduct.comm k H H).toAlgHom R *
          (map I (Algebra.TensorProduct.comm k H H).toAlgHom J.val *
            map I (Algebra.TensorProduct.comm k H H).toAlgHom J⁻¹.val) * R * J.val := by
        simp only [twistRMatrix, map_mul, flip_flip, mul_assoc]
    _ = J⁻¹.val * (map I (Algebra.TensorProduct.comm k H H).toAlgHom R * R) * J.val := by
        rw [e, mul_one]
        simp only [mul_assoc]
    _ = 1 := by rw [h, mul_one, Units.inv_mul]

end General

/-- Example: the twist `J = 1 + (σ - 1) ⊗ (τ - 1)` of the group algebra `ℚ[S₃]` changes its
comultiplication. -/
theorem twistComul_permTwist_ne :
    twistComul PermTwistFlip.twist (Hopf.AdicQuasiBialgebra.ofBialgebra (⊥ : Ideal ℚ)
        (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).comul ≠
      (Hopf.AdicQuasiBialgebra.ofBialgebra (⊥ : Ideal ℚ)
        (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).comul := by
  intro h
  have h' := mul_twistComul PermTwistFlip.twist (Hopf.AdicQuasiBialgebra.ofBialgebra (⊥ : Ideal ℚ)
    (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).comul Hopf.PermTwist.s
  rw [h] at h'
  exact Hopf.PermTwist.of_twist_mul_ne h'

/-- Example: the twist of the R-matrix `1` of the group algebra `ℚ[S₃]` by
`J = 1 + (σ - 1) ⊗ (τ - 1)` is not `1`. -/
theorem twistRMatrix_permTwist_ne : twistRMatrix PermTwistFlip.twist 1 ≠ 1 := by
  intro h
  rw [twistRMatrix, mul_one] at h
  have h' := congrArg (map ⊥ PermTwistFlip.flip PermTwistFlip.twist.val * ·) h
  simp only [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul, mul_one] at h'
  exact PermTwistFlip.map_flip_twist_ne h'.symm

end TwistedRMatrixSanity

end Published3
