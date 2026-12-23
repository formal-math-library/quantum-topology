/-
Tests for the quasi-R-matrix.
-/
import Canon.QuantumGroup.QuasiRMatrix
import Canon.Lemmas.FurtherNotions.TensorBar.Generators
import Canon.Lemmas.FurtherNotions.TensorBar.Integrality
import Canon.Lemmas.FurtherNotions.TensorBar.QuasiR
import Canon.Lemmas.Crystal.WeightLatticeSl2

/-!
# Tests for the quasi-R-matrix `Θ^(ℓ)`

Throughout, `W` is a weight lattice, `λ₁, …, λ_ℓ` are dominant weights, `v_m` is the highest weight
vector of `V(λ_m)`, and `Θ^(ℓ) = IntegrableModule.quasiR W λ _` is the quasi-R-matrix of
`V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)`.  The generators of the quantum group with torus `P*` act on the tensor product
through the coproduct of the source, by `IntegrableModule.piTensorE` and
`IntegrableModule.piTensorF`, and through the bar-conjugate coproduct `F_i ⊗ K_i + 1 ⊗ F_i`,
`E_i ⊗ 1 + K_i⁻¹ ⊗ E_i`, by `FurtherNotions.TensorBar.actE` and `FurtherNotions.TensorBar.actF`.

* `lattice_quasiR_mul_actF`, `lattice_quasiR_mul_actE`,
  `lattice_quasiR_mul_actK`: the law of a quasi-R-matrix, for the generators of the quantum
  group; `lattice_quasiR_mul_piTensorF_ne`: it fails with the two coproducts exchanged.
* `lattice_quasiR_snocTensor_vector`: `Θ^(ℓ+1) (x ⊗ v) = Θ^(ℓ) x ⊗ v`;
  `lattice_eq_quasiR_of_mul_actF`: this and the law for the `F_i` and the `K_i` determine
  the quasi-R-matrix; `lattice_quasiR_eq_one_of_le_one`: it is `1` for at most one factor.
* `lattice_isUnit_quasiR`, `lattice_quasiR_mem_piTensorIntegralForm`: `Θ^(ℓ)` is invertible, and
  maps the integral form `V_λ^ℤ` of the tensor product into itself.
* `lattice_quasiR_tprod_of_vector`, `lattice_quasiR_two_tprod_F_smul_vector`,
  `lattice_quasiR_three_tprod_vector_F_smul`: values on two and three factors;
  `lattice_quasiR_ne_one`: `Θ^(2)` is not the identity.
* `lattice_quasiR_sl2`, `lattice_quasiR_sl2_three`: `𝔰𝔩₂` with the weight lattice `ℤ` and
  `V(1) ⊗ V(1)`, `V(1) ⊗ V(1) ⊗ V(1)`.
-/

namespace QuantumGroup.QuasiRMatrixSanity

open IntegrableModule FurtherNotions.TensorBar

open scoped TensorProduct

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)
  {l : ℕ} (lam : Fin l → P) (hlam : ∀ m, W.IsDominant (lam m))

/-! ### The law of the quasi-R-matrix -/

/-- `Θ^(ℓ) Δ^(ℓ)(F_i) = Δbar^(ℓ)(F_i) Θ^(ℓ)` for the coproduct `Δ F_i = F_i ⊗ K_i + 1 ⊗ F_i` and its
bar-conjugate `Δbar F_i = F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`. -/
theorem lattice_quasiR_mul_actF (i : I) :
    quasiR W lam hlam * actF W lam hlam i =
      piTensorF W lam hlam i * quasiR W lam hlam := by
  rw [actF_eq, piTensorF_eq]
  exact quasiR_mul_piTensorFBar C (fun m => labels W (lam m)) i

/-- `Θ^(ℓ) Δ^(ℓ)(E_i) = Δbar^(ℓ)(E_i) Θ^(ℓ)` for the coproduct `Δ E_i = E_i ⊗ 1 + K_i⁻¹ ⊗ E_i` and
its bar-conjugate `Δbar E_i = E_i ⊗ 1 + K_i ⊗ E_i`. -/
theorem lattice_quasiR_mul_actE (i : I) :
    quasiR W lam hlam * actE W lam hlam i =
      piTensorE W lam hlam i * quasiR W lam hlam := by
  rw [actE_eq, piTensorE_eq]
  exact quasiR_mul_piTensorEBar C (fun m => labels W (lam m)) i

/-- `Θ^(ℓ) Δ^(ℓ)(K_i) = Δbar^(ℓ)(K_i) Θ^(ℓ)`: both coproducts of `K_i` are `K_i ⊗ K_i`. -/
theorem lattice_quasiR_mul_actK (i : I) :
    quasiR W lam hlam * actK W lam hlam i = actK W lam hlam i * quasiR W lam hlam := by
  rw [actK_eq]
  exact quasiR_commute_map_opK C (fun m => labels W (lam m)) i

/-- The law fails with the two coproducts exchanged: on two factors `Θ^(2)` does not conjugate
`F_i ⊗ K_i⁻¹ + 1 ⊗ F_i` into `F_i ⊗ K_i + 1 ⊗ F_i`, when `F_i` kills neither highest weight
vector. -/
theorem lattice_quasiR_mul_piTensorF_ne (lam : Fin 2 → P) (hlam : ∀ m, W.IsDominant (lam m)) (i : I)
    (h0 : 0 < W.coroot i (lam 0)) (h1 : 0 < W.coroot i (lam 1)) :
    quasiR W lam hlam * piTensorF W lam hlam i ≠
      actF W lam hlam i * quasiR W lam hlam := by
  rw [actF_eq, piTensorF_eq]
  exact quasiR_mul_piTensorF_ne C (fun m => labels W (lam m)) i (Int.lt_toNat.mpr h0)
    (Int.lt_toNat.mpr h1)

/-- The quasi-R-matrix of `l + 1` factors sends `x ⊗ v`, for the highest weight vector `v` of the
last factor, to `Θ^(l) x ⊗ v`. -/
theorem lattice_quasiR_snocTensor_vector (lam : Fin (l + 1) → P) (hlam : ∀ m, W.IsDominant (lam m))
    (x : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule W (lam m.castSucc) (hlam m.castSucc)) :
    quasiR W lam hlam
        (PiTensorProduct.snocTensor (fun m => IntegrableModule W (lam m) (hlam m)) x
          (vector W (lam (Fin.last l)) (hlam (Fin.last l)))) =
      PiTensorProduct.snocTensor (fun m => IntegrableModule W (lam m) (hlam m))
        (quasiR W (fun m => lam m.castSucc) (fun m => hlam m.castSucc) x)
        (vector W (lam (Fin.last l)) (hlam (Fin.last l))) :=
  quasiR_snocTensor_vector C (fun m => labels W (lam m)) x

/-- Uniqueness: an operator of `l + 1` factors that satisfies the law of the quasi-R-matrix for the
`F_i` and the `K_i`, and sends `x ⊗ v` to `Θ^(l) x ⊗ v` for the highest weight vector `v` of the
last factor, is the quasi-R-matrix. -/
theorem lattice_eq_quasiR_of_mul_actF (lam : Fin (l + 1) → P)
    (hlam : ∀ m, W.IsDominant (lam m))
    (T : Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)))
    (hK : ∀ i, T * actK W lam hlam i = actK W lam hlam i * T)
    (hF : ∀ i, T * actF W lam hlam i = piTensorF W lam hlam i * T)
    (hv : ∀ x : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule W (lam m.castSucc) (hlam m.castSucc),
      T (PiTensorProduct.snocTensor (fun m => IntegrableModule W (lam m) (hlam m)) x
          (vector W (lam (Fin.last l)) (hlam (Fin.last l)))) =
        PiTensorProduct.snocTensor (fun m => IntegrableModule W (lam m) (hlam m))
          (quasiR W (fun m => lam m.castSucc) (fun m => hlam m.castSucc) x)
          (vector W (lam (Fin.last l)) (hlam (Fin.last l)))) :
    T = quasiR W lam hlam := by
  refine eq_quasiR_of_mul_piTensorFBar C (fun m => labels W (lam m)) T (fun i => ?_)
    (fun i => ?_) hv
  · have h := hK i
    rwa [actK_eq] at h
  · have h := hF i
    rwa [actF_eq, piTensorF_eq] at h

/-- With at most one tensor factor the quasi-R-matrix is the identity. -/
theorem lattice_quasiR_eq_one_of_le_one (hl : l ≤ 1) : quasiR W lam hlam = 1 :=
  quasiR_eq_one_of_le_one C (fun m => labels W (lam m)) hl

/-- The quasi-R-matrix `Θ^(ℓ)` is invertible. -/
theorem lattice_isUnit_quasiR : IsUnit (quasiR W lam hlam) :=
  isUnit_quasiR C fun m => labels W (lam m)

/-- `Θ^(ℓ)` maps the integral form `V_λ^ℤ` of the tensor product into itself. -/
theorem lattice_quasiR_mem_piTensorIntegralForm
    {x : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)}
    (hx : x ∈ piTensorIntegralForm W lam hlam) :
    quasiR W lam hlam x ∈ piTensorIntegralForm W lam hlam :=
  quasiR_mem_piTensorIntegralForm W lam hlam hx

/-! ### Values -/

/-- `Θ^(ℓ)` fixes the pure tensors `x ⊗ v ⊗ ⋯ ⊗ v` whose components after the first are the
highest weight vectors. -/
theorem lattice_quasiR_tprod_of_vector (x : ∀ m : Fin l, IntegrableModule W (lam m) (hlam m))
    (hx : ∀ m : Fin l, (m : ℕ) ≠ 0 → x m = vector W (lam m) (hlam m)) :
    quasiR W lam hlam (PiTensorProduct.tprod (RatFunc ℚ) x) = PiTensorProduct.tprod (RatFunc ℚ) x :=
  quasiR_tprod_of_vector C (fun m => labels W (lam m)) x hx

/-- On two factors, `Θ (x ⊗ F_i v) = x ⊗ F_i v - (q_i - q_i⁻¹) [⟨h_i, λ₂⟩]_i F_i x ⊗ v` for the
highest weight vector `v` of the second factor, with the quantum integer at `q_i`. -/
theorem lattice_quasiR_two_tprod_F_smul_vector (lam : Fin 2 → P) (hlam : ∀ m, W.IsDominant (lam m))
    (i : I) (x : ∀ m : Fin 2, IntegrableModule W (lam m) (hlam m))
    (hx : x 1 = vector W (lam 1) (hlam 1)) :
    quasiR W lam hlam (PiTensorProduct.tprod (RatFunc ℚ) (Function.update x 1
        (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i •
          vector W (lam 1) (hlam 1)))) =
      PiTensorProduct.tprod (RatFunc ℚ) (Function.update x 1
          (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i •
            vector W (lam 1) (hlam 1))) -
        (((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹) *
            qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
              (W.coroot i (lam 1)).toNat) •
          PiTensorProduct.tprod (RatFunc ℚ) (Function.update x 0
            (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i •
              x 0)) := by
  rw [uq_F_smul_eq_opF, uq_F_smul_eq_opF]
  exact quasiR_two_tprod_update_opF C (fun m => labels W (lam m)) i x hx

/-- On three factors, `Θ (v ⊗ v ⊗ F_i v) = v ⊗ v ⊗ F_i v - (q_i - q_i⁻¹) [⟨h_i, λ₃⟩]_i x` with
`x = q_i ^ (-⟨h_i, λ₂⟩) F_i v ⊗ v ⊗ v + v ⊗ F_i v ⊗ v`: the coefficient `q_i ^ (-⟨h_i, λ₂⟩)` is the
difference of `q_i ^ ⟨h_i, λ₂⟩`, from `K_i` in the coproduct of `F_i`, and of
`(q_i - q_i⁻¹) [⟨h_i, λ₂⟩]_i`, from `Θ_{12}` applied after `Θ_{(12)3}`. -/
theorem lattice_quasiR_three_tprod_vector_F_smul (lam : Fin 3 → P)
    (hlam : ∀ m, W.IsDominant (lam m)) (i : I) :
    quasiR W lam hlam (PiTensorProduct.tprod (RatFunc ℚ)
        (Function.update (fun m => vector W (lam m) (hlam m)) 2
          (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i •
            vector W (lam 2) (hlam 2)))) =
      PiTensorProduct.tprod (RatFunc ℚ)
          (Function.update (fun m => vector W (lam m) (hlam m)) 2
            (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
              i • vector W (lam 2) (hlam 2))) -
        (((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹) *
            qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
              (W.coroot i (lam 2)).toNat) •
          (((RatFunc.X : RatFunc ℚ) ^ (C.d i * (W.coroot i (lam 1)).toNat))⁻¹ •
              PiTensorProduct.tprod (RatFunc ℚ)
                (Function.update (fun m => vector W (lam m) (hlam m)) 0
                  (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
                    W.torusDatum i • vector W (lam 0) (hlam 0))) +
            PiTensorProduct.tprod (RatFunc ℚ)
              (Function.update (fun m => vector W (lam m) (hlam m)) 1
                (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
                  W.torusDatum i • vector W (lam 1) (hlam 1)))) := by
  rw [uq_F_smul_eq_opF, uq_F_smul_eq_opF, uq_F_smul_eq_opF]
  exact quasiR_three_tprod_vector_opF C (fun m => labels W (lam m)) i

/-! ### `𝔰𝔩₂` -/

/-- The weight `1` of the weight lattice `ℤ` of `𝔰𝔩₂` is dominant. -/
theorem sl2_isDominant_one : WeightLattice.sl2.IsDominant (1 : ℤ) := fun _ => zero_le_one

/-- For `𝔰𝔩₂` with its weight lattice `ℤ` and `V(1) ⊗ V(1)`, with the highest weight vector `v`
and `w = F v`: `Θ (v ⊗ w) = v ⊗ w - (q - q⁻¹) w ⊗ v`. -/
theorem lattice_quasiR_sl2 (v w : IntegrableModule WeightLattice.sl2 1 sl2_isDominant_one)
    (hv : v = vector WeightLattice.sl2 1 sl2_isDominant_one)
    (hw : w = Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      WeightLattice.sl2.torusDatum 0 • v) :
    quasiR WeightLattice.sl2 (fun _ : Fin 2 => 1) (fun _ => sl2_isDominant_one)
        (PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun _ => v) 1 w)) =
      PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun _ => v) 1 w) -
        ((RatFunc.X : RatFunc ℚ) - (RatFunc.X : RatFunc ℚ)⁻¹) •
          PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun _ => v) 0 w) := by
  subst hw hv
  have h := lattice_quasiR_two_tprod_F_smul_vector WeightLattice.sl2 (fun _ : Fin 2 => (1 : ℤ))
    (fun _ => sl2_isDominant_one) 0 (fun _ => vector WeightLattice.sl2 1 sl2_isDominant_one) rfl
  have hc : (WeightLattice.sl2.coroot 0 (1 : ℤ)).toNat = 1 := rfl
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  rwa [hc, hd, pow_one, pow_one, Nat.cast_one, qInt_one, mul_one] at h

/-- For `𝔰𝔩₂` with its weight lattice `ℤ` and `V(1) ⊗ V(1) ⊗ V(1)`, with the highest weight
vector `v` and `w = F v`: `Θ (v ⊗ v ⊗ w) = v ⊗ v ⊗ w - (q - q⁻¹) (q⁻¹ w ⊗ v ⊗ v + v ⊗ w ⊗ v)`. -/
theorem lattice_quasiR_sl2_three (v w : IntegrableModule WeightLattice.sl2 1 sl2_isDominant_one)
    (hv : v = vector WeightLattice.sl2 1 sl2_isDominant_one)
    (hw : w = Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      WeightLattice.sl2.torusDatum 0 • v) :
    quasiR WeightLattice.sl2 (fun _ : Fin 3 => 1) (fun _ => sl2_isDominant_one)
        (PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun _ => v) 2 w)) =
      PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun _ => v) 2 w) -
        ((RatFunc.X : RatFunc ℚ) - (RatFunc.X : RatFunc ℚ)⁻¹) •
          ((RatFunc.X : RatFunc ℚ)⁻¹ •
              PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun _ => v) 0 w) +
            PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun _ => v) 1 w)) := by
  subst hw hv
  have h := lattice_quasiR_three_tprod_vector_F_smul WeightLattice.sl2 (fun _ : Fin 3 => (1 : ℤ))
    (fun _ => sl2_isDominant_one) 0
  have hc : (WeightLattice.sl2.coroot 0 (1 : ℤ)).toNat = 1 := rfl
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  simp only [hc, hd, pow_one, mul_one, Nat.cast_one, qInt_one] at h
  exact h

/-- For `𝔰𝔩₂` and `V(1) ⊗ V(1)` the quasi-R-matrix is not the identity. -/
theorem lattice_quasiR_ne_one :
    quasiR WeightLattice.sl2 (fun _ : Fin 2 => 1) (fun _ => sl2_isDominant_one) ≠ 1 := by
  intro h
  have h1 := coeff_eq_neg_of_prod_canonicalSumV_eq (CartanDatum.typeA 1)
    (fun _ : Fin 2 => fun _ => 1) _ (quasiRCoeff_zero _) 0 le_rfl (c := 0)
    ((LinearMap.congr_fun h _).trans (by rw [zero_smul, sub_zero]; rfl))
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  rw [quasiRCoeff_single_mul, hd, pow_one, pow_one, Nat.cast_one, qInt_one, mul_one] at h1
  field_simp at h1
  exact LusztigFree.X_pow_ne_one two_ne_zero (by linear_combination -h1)

end QuantumGroup.QuasiRMatrixSanity
