import Canon.Other.Proofs.Lemmas.Algebra.CompletedSeparation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Representation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Truncation.Invariant

/-!
# Matrix representations of the truncated quantum group

A representation of `U_ℏ` by series of matrices gives one of `U_ℏ / ℏ ^ N` by matrices over the
truncated scalars. The class of a series in two legs, multiplied with a fixed element between its
legs, has entries read from the Kronecker square of the representation.

## Main definitions

* `Canon.FormalQuantumGroup.MatrixRep.truncRep`: the representation of the truncation.

## Main statements

* `Canon.FormalQuantumGroup.MatrixRep.truncRep_mul'_mulLeft_truncSquare`: the entries.
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {a : I → I → ℤ} {d : I → kˣ} {N n : ℕ}

namespace MatrixRep

variable (φ : MatrixRep a d n)

/-- An entry of a representation of `U_ℏ`, as a functional. -/
def entryFunctional (i j : Fin n) : FormalQuantumGroup a d →ₗ[PowerSeries k] PowerSeries k where
  toFun x := matrixEntry i j (φ.toHom x)
  map_add' x y := PowerSeries.ext fun m ↦ by simp
  map_smul' r x := by
    refine PowerSeries.ext fun m ↦ ?_
    rw [Algebra.smul_def, map_mul]
    change coeff m (matrixEntry i j (HAdic.extend φ.action (scalarSeries r) * _)) = _
    rw [HAdic.extend_scalarSeries, coeff_matrixEntry, coeff_scalarSeries_mul, RingHom.id_apply,
      smul_eq_mul, PowerSeries.coeff_mul, Matrix.sum_apply]
    simp

private theorem entries_truncMk (u : PowerSeries (Free I k)) :
    (Matrix.of fun i j ↦ truncFunctional (N := N) (φ.entryFunctional i j) (truncMk a d N u)) =
      Matrix.of fun i j ↦ Ideal.Quotient.mk _ (matrixEntry i j (HAdic.extend φ.action u)) := rfl

/-- The representation of the truncation. -/
def truncRep : Truncation a d N →ₐ[TruncScalar k N] Matrix (Fin n) (Fin n) (TruncScalar k N) :=
  AlgHom.ofLinearMap
    { toFun := fun x ↦ Matrix.of fun i j ↦ truncFunctional (N := N) (φ.entryFunctional i j) x
      map_add' := fun x y ↦ by ext; simp
      map_smul' := fun r x ↦ by ext; simp }
    (by
      change (Matrix.of fun i j ↦ truncFunctional (N := N) (φ.entryFunctional i j) 1) = 1
      rw [← map_one (truncMk a d N), entries_truncMk]
      ext i j
      rw [Matrix.of_apply, map_one, Matrix.one_apply,
        show matrixEntry i j (1 : PowerSeries (Matrix (Fin n) (Fin n) k)) =
          if i = j then 1 else 0 from PowerSeries.ext fun m ↦ by
            rw [coeff_matrixEntry, PowerSeries.coeff_one]
            split_ifs <;> simp_all [Matrix.one_apply, PowerSeries.coeff_one]]
      split_ifs <;> simp)
    (by
      intro x y
      obtain ⟨u, rfl⟩ := truncMk_surjective x
      obtain ⟨v, rfl⟩ := truncMk_surjective y
      change (Matrix.of fun i j ↦ truncFunctional (N := N) (φ.entryFunctional i j) _) = _ * _
      rw [← map_mul, entries_truncMk]
      ext i j
      rw [Matrix.of_apply, map_mul, matrixEntry_mul, map_sum, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun c _ ↦ map_mul _ _ _)

@[simp]
theorem truncRep_truncMk (u : PowerSeries (Free I k)) (i j : Fin n) :
    φ.truncRep (truncMk a d N u) i j = Ideal.Quotient.mk _ (matrixEntry i j
      (φ.toHom (FormalQuantumGroup.mk a d u))) := rfl

omit [Algebra ℚ k] in
/-- The entries of a product of series in the two legs of the Kronecker square. -/
theorem matrixEntry_kroneckerRep_legs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : Free I k →ₐ[k] PowerSeries (Matrix ι ι k)) (u v : PowerSeries (Free I k))
    (z x : Fin 2 → ι) :
    matrixEntry z x (HAdic.extend (kroneckerRep (fun _ : Unit ↦ ψ) fun _ : Fin 2 ↦ ())
        (legSeries 0 u * legSeries 1 v)) =
      matrixEntry (z 0) (x 0) (HAdic.extend ψ u) * matrixEntry (z 1) (x 1) (HAdic.extend ψ v) := by
  rw [map_mul, HAdic.extend_kroneckerRep_legSeries, HAdic.extend_kroneckerRep_legSeries]
  refine PowerSeries.ext fun m ↦ ?_
  rw [coeff_matrixEntry, PowerSeries.coeff_mul, PowerSeries.coeff_mul, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [coeff_matrixEntry, coeff_matrixEntry, mapAlgHom_apply, mapAlgHom_apply, coeff_map, coeff_map,
    RingHom.coe_coe, RingHom.coe_coe]
  refine Eq.trans ?_ (Fin.prod_univ_two fun i ↦
    (![coeff p.1 (HAdic.extend ψ u), coeff p.2 (HAdic.extend ψ v)] i) (z i) (x i))
  simp only [AlgHom.comp_apply, PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply]
  rw [← map_mul, PiTensorProduct.tprod_mul_tprod, piKronecker_tprod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  fin_cases i <;> simp

theorem truncSquare_X_mul (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    truncSquare a d N (X * u) = (Ideal.Quotient.mk _ (X : PowerSeries k) : TruncScalar k N) •
      truncSquare a d N u := by
  rw [truncSquare, map_mul, truncEval_X]
  exact (Algebra.smul_def (truncParam k N) _).symm

omit [Algebra ℚ k] in
theorem matrixEntry_extend_X_mul {A ι : Type*} [Ring A] [Algebra k A] [Fintype ι] [DecidableEq ι]
    (ψ : A →ₐ[k] PowerSeries (Matrix ι ι k)) (u : PowerSeries A) (z x : ι) :
    matrixEntry z x (HAdic.extend ψ (X * u)) = X * matrixEntry z x (HAdic.extend ψ u) := by
  refine PowerSeries.ext fun m ↦ ?_
  rw [HAdic.extend_X_mul]
  cases m <;> simp [coeff_succ_X_mul]

/-- **Multiplying the legs.** The class of a series in two legs with `g` between its legs has the
entries of the Kronecker square contracted with those of `g`. -/
theorem truncRep_mul'_mulLeft_truncSquare (g : PowerSeries (Free I k))
    (z : PowerSeries (⨂[k] _ : Fin 2, Free I k)) (i j : Fin n) :
    φ.truncRep (LinearMap.mul' (TruncScalar k N) (Truncation a d N)
        ((LinearMap.mulLeft (TruncScalar k N) (truncMk a d N g)).lTensor _
          (truncSquare a d N z))) i j =
      Ideal.Quotient.mk _ (∑ c, ∑ e, matrixEntry c e (φ.toHom (FormalQuantumGroup.mk a d g)) *
        matrixEntry ![i, e] ![c, j]
          (HAdic.extend (kroneckerRep (fun _ : Unit ↦ φ.action) fun _ : Fin 2 ↦ ()) z)) := by
  set Ψ := kroneckerRep (fun _ : Unit ↦ φ.action) fun _ : Fin 2 ↦ ()
  set rhs : PowerSeries (⨂[k] _ : Fin 2, Free I k) → TruncScalar k N := fun z ↦
    Ideal.Quotient.mk _ (∑ c, ∑ e, matrixEntry c e (φ.toHom (FormalQuantumGroup.mk a d g)) *
      matrixEntry ![i, e] ![c, j] (HAdic.extend Ψ z))
  set lhs : PowerSeries (⨂[k] _ : Fin 2, Free I k) → TruncScalar k N := fun z ↦
    φ.truncRep (LinearMap.mul' (TruncScalar k N) (Truncation a d N)
      ((LinearMap.mulLeft (TruncScalar k N) (truncMk a d N g)).lTensor _
        (truncSquare a d N z))) i j
  change lhs z = rhs z
  have hadd : ∀ u v, lhs (u + v) = lhs u + lhs v ∧ rhs (u + v) = rhs u + rhs v := fun u v ↦ by
    refine ⟨by simp only [lhs, map_add, Matrix.add_apply], ?_⟩
    simp only [rhs, ← map_add, ← Finset.sum_add_distrib, ← mul_add]
    simp only [map_add]
    congr 1
  have hlegs : ∀ u v, lhs (legSeries 0 u * legSeries 1 v) =
      rhs (legSeries 0 u * legSeries 1 v) := fun u v ↦ by
    simp only [lhs, rhs, truncSquare_legs, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
      LinearMap.mulLeft_apply]
    rw [← map_mul, ← map_mul, truncRep_truncMk, map_mul (FormalQuantumGroup.mk a d),
      map_mul (FormalQuantumGroup.mk a d), map_mul, map_mul, matrixEntry_mul]
    congr 1
    simp only [matrixEntry_mul, Finset.mul_sum, Ψ, matrixEntry_kroneckerRep_legs]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, toHom_mk]
    ring
  have hX : ∀ u, lhs (X * u) = Ideal.Quotient.mk _ X * lhs u ∧
      rhs (X * u) = Ideal.Quotient.mk _ X * rhs u := fun u ↦ by
    constructor
    · simp only [lhs, truncSquare_X_mul]
      rw [map_smul, map_smul, map_smul, Matrix.smul_apply, smul_eq_mul]
    · simp only [rhs, Ψ, matrixEntry_extend_X_mul, ← map_mul, Finset.mul_sum, mul_left_comm X]
  suffices h : ∀ M ≤ N, ∀ u, ∃ y, lhs u - rhs u = Ideal.Quotient.mk _ (X ^ M : PowerSeries k) * y by
    obtain ⟨y, hy⟩ := h N le_rfl z
    rw [← sub_eq_zero, hy, map_pow]
    exact mul_eq_zero_of_left truncParam_pow _
  intro M
  induction M with
  | zero => exact fun _ u ↦ ⟨_, by rw [pow_zero, map_one, one_mul]⟩
  | succ M ih =>
    intro hM u
    have hC : lhs (C (constantCoeff u)) = rhs (C (constantCoeff u)) := by
      induction constantCoeff u using PiTensorProduct.induction_on with
      | add p q hp hq => rw [map_add, (hadd _ _).1, (hadd _ _).2, hp, hq]
      | smul_tprod r f =>
        rw [show C (r • PiTensorProduct.tprod k f) =
          legSeries 0 (C (r • f 0)) * legSeries 1 (C (f 1)) by
            simp only [legSeries, mapAlgHom_apply, map_C, RingHom.coe_coe, ← map_mul, map_smul,
              PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply, smul_mul_assoc,
              PiTensorProduct.tprod_mul_tprod]
            congr 3
            funext i
            fin_cases i <;> simp]
        exact hlegs _ _
    obtain ⟨y, hy⟩ := ih (Nat.le_of_succ_le hM)
      (PowerSeries.mk fun p ↦ coeff (p + 1) u)
    refine ⟨y, ?_⟩
    conv_lhs => rw [eq_X_mul_shift_add_const u]
    rw [(hadd _ _).1, (hadd _ _).2, (hX _).1, (hX _).2, hC, add_sub_add_right_eq_sub, ← mul_sub,
      hy, pow_succ', map_mul, mul_assoc]

end MatrixRep

end Canon.FormalQuantumGroup

end
