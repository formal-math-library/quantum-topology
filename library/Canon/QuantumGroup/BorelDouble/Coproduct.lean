/-
The coproduct of the Drinfeld double of the quantum Borel subalgebra of `U_q(sl_(n+1))`.
-/
import Canon.QuantumGroup.BorelDouble
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The coproduct of `D_q(𝔟)`

`D_q(𝔟)` has the coproduct with `Δ (E i) = E i ⊗ 1 + K i ⊗ E i`,
`Δ (F i) = F i ⊗ K' i + 1 ⊗ F i` and grouplike `K i`, `K' i`.

## Main definitions

* `QuantumGroup.BorelDouble.comul`: the coproduct, an algebra map to the tensor square.
-/

namespace QuantumGroup.BorelDouble

open TensorProduct

variable (k : Type*) [Field k] (q : kˣ) (n : ℕ)

/-- A relation of `D_q(𝔟)` holds among the generators. -/
theorem mk_rel {a b : FreeAlgebra k (Gen n)} (h : Rel k q n a b) : mk k q n a = mk k q n b :=
  RingQuot.mkAlgHom_rel k h

/-- The value of the coproduct at each generator. -/
noncomputable def comulGen : Gen n → BorelDouble k q n ⊗[k] BorelDouble k q n
  | .E i => E k q n i ⊗ₜ 1 + K k q n i ⊗ₜ E k q n i
  | .F i => F k q n i ⊗ₜ K' k q n i + 1 ⊗ₜ F k q n i
  | .K i => K k q n i ⊗ₜ K k q n i
  | .Kinv i => Kinv k q n i ⊗ₜ Kinv k q n i
  | .K' i => K' k q n i ⊗ₜ K' k q n i
  | .K'inv i => K'inv k q n i ⊗ₜ K'inv k q n i

variable {k} {A : Type*} [Ring A] [Algebra k A]

/-- Sums `u + w`, `u' + w'` of elements that commute up to powers of `c` satisfy the quantum Serre
relation if `u`, `u'` and `w`, `w'` do. -/
theorem serre_add {c d : k} (hd : c * d = 1) {u w u' w' : A}
    (h₁ : w * u = c ^ 2 • (u * w)) (h₂ : w * u' = d • (u' * w))
    (h₃ : w' * u = d • (u * w'))
    (hu : u ^ 2 * u' + u' * u ^ 2 = (c + d) • (u * u' * u))
    (hw : w ^ 2 * w' + w' * w ^ 2 = (c + d) • (w * w' * w)) :
    (u + w) ^ 2 * (u' + w') + (u' + w') * (u + w) ^ 2 =
      (c + d) • ((u + w) * (u' + w') * (u + w)) := by
  have a₁ : ∀ z, w * (u * z) = c ^ 2 • (u * (w * z)) := fun z => by
    rw [← mul_assoc, h₁, smul_mul_assoc, mul_assoc]
  have a₂ : ∀ z, w * (u' * z) = d • (u' * (w * z)) := fun z => by
    rw [← mul_assoc, h₂, smul_mul_assoc, mul_assoc]
  have a₃ : ∀ z, w' * (u * z) = d • (u * (w' * z)) := fun z => by
    rw [← mul_assoc, h₃, smul_mul_assoc, mul_assoc]
  simp only [pow_two, mul_assoc] at hu hw
  rw [← sub_eq_zero] at hu hw ⊢
  calc (u + w) ^ 2 * (u' + w') + (u' + w') * (u + w) ^ 2 -
        (c + d) • ((u + w) * (u' + w') * (u + w))
      = (u * (u * u') + u' * (u * u) - (c + d) • (u * (u' * u))) +
        (w * (w * w') + w' * (w * w) - (c + d) • (w * (w' * w))) := by
        simp only [pow_two, mul_add, add_mul, mul_assoc, a₁, a₂, a₃, h₁, h₂, h₃,
          mul_smul_comm, smul_mul_assoc, smul_add, smul_smul]
        match_scalars <;> grobner
    _ = 0 := by rw [hu, hw, add_zero]

/-- The values `comulGen` satisfy the relations of `D_q(𝔟)`. -/
theorem lift_comulGen_rel {a b : FreeAlgebra k (Gen n)} (h : Rel k q n a b) :
    FreeAlgebra.lift k (comulGen k q n) a = FreeAlgebra.lift k (comulGen k q n) b := by
  have rel {a b} (h : Rel k q n a b) := mk_rel k q n h
  have KE : ∀ i j, K k q n i * E k q n j =
      ((q ^ CartanMatrix.A n i j : kˣ) : k) • (E k q n j * K k q n i) := fun i j => by
    simpa [E, K] using rel (.K_E i j)
  have KF : ∀ i j, K k q n i * F k q n j =
      ((q ^ (-CartanMatrix.A n i j) : kˣ) : k) • (F k q n j * K k q n i) := fun i j => by
    simpa [F, K] using rel (.K_F i j)
  have K'E : ∀ i j, K' k q n i * E k q n j =
      ((q ^ (-CartanMatrix.A n i j) : kˣ) : k) • (E k q n j * K' k q n i) := fun i j => by
    simpa [E, K'] using rel (.K'_E i j)
  have K'F : ∀ i j, K' k q n i * F k q n j =
      ((q ^ CartanMatrix.A n i j : kˣ) : k) • (F k q n j * K' k q n i) := fun i j => by
    simpa [F, K'] using rel (.K'_F i j)
  have KK : ∀ i j, K k q n i * K k q n j = K k q n j * K k q n i := fun i j => by
    simpa [K] using rel (.K_K i j)
  have K'K' : ∀ i j, K' k q n i * K' k q n j = K' k q n j * K' k q n i := fun i j => by
    simpa [K'] using rel (.K'_K' i j)
  have EF : ∀ i, E k q n i * F k q n i - F k q n i * E k q n i =
      ((q : k) - (q⁻¹ : kˣ)) • (K k q n i - K' k q n i) := fun i => by
    simpa [E, F, K, K'] using rel (.E_F i)
  have symm : ∀ i j, CartanMatrix.A n i j = CartanMatrix.A n j i := fun i j => by
    simp [CartanMatrix.A, Matrix.of_apply, eq_comm, or_comm]
  have diag : ∀ i, CartanMatrix.A n i i = 2 := fun i => by simp [CartanMatrix.A]
  have cd : (q : k) * ((q⁻¹ : kˣ) : k) = 1 := by simp
  cases h <;> simp only [map_mul, map_add, map_sub, map_smul, map_pow, map_one,
    FreeAlgebra.lift_ι_apply, comulGen]
  case K_Kinv i =>
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    have := rel (.K_Kinv i)
    rw [map_mul, map_one] at this
    simp [K, Kinv, this, Algebra.TensorProduct.one_def]
  case Kinv_K i =>
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    have := rel (.Kinv_K i)
    rw [map_mul, map_one] at this
    simp [K, Kinv, this, Algebra.TensorProduct.one_def]
  case K'_K'inv i =>
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    have := rel (.K'_K'inv i)
    rw [map_mul, map_one] at this
    simp [K', K'inv, this, Algebra.TensorProduct.one_def]
  case K'inv_K' i =>
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    have := rel (.K'inv_K' i)
    rw [map_mul, map_one] at this
    simp [K', K'inv, this, Algebra.TensorProduct.one_def]
  case K_K i j => simp only [Algebra.TensorProduct.tmul_mul_tmul, KK i j]
  case K'_K' i j => simp only [Algebra.TensorProduct.tmul_mul_tmul, K'K' i j]
  case K_K' i j =>
    have := rel (.K_K' i j)
    rw [map_mul, map_mul] at this
    simp only [Algebra.TensorProduct.tmul_mul_tmul, K, K', this]
  case K_E i j =>
    simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, KE,
      KK i j, tmul_smul, smul_tmul', smul_add]
  case K_F i j =>
    have := rel (.K_K' i j)
    rw [map_mul, map_mul] at this
    simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, KF,
      tmul_smul, smul_tmul', smul_add,
      show K k q n i * K' k q n j = K' k q n j * K k q n i from this]
  case K'_E i j =>
    have := rel (.K_K' j i)
    rw [map_mul, map_mul] at this
    simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, K'E,
      tmul_smul, smul_tmul', smul_add, show K' k q n i * K k q n j = K k q n j * K' k q n i from
        this.symm]
  case K'_F i j =>
    simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, K'F,
      K'K' i j, tmul_smul, smul_tmul', smul_add]
  case E_F i =>
    have h₁ : (K k q n i * F k q n i) ⊗ₜ[k] (E k q n i * K' k q n i) =
        (F k q n i * K k q n i) ⊗ₜ[k] (K' k q n i * E k q n i) := by
      rw [KF, K'E, smul_tmul]
    calc _ = (E k q n i * F k q n i - F k q n i * E k q n i) ⊗ₜ[k] K' k q n i +
          K k q n i ⊗ₜ[k] (E k q n i * F k q n i - F k q n i * E k q n i) := by
          simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
            sub_tmul, tmul_sub, h₁]
          abel
      _ = _ := by
          rw [EF, ← smul_tmul', tmul_smul, ← smul_add, sub_tmul, tmul_sub, sub_add_sub_cancel']
  case E_F_ne i j hij =>
    have e := rel (.E_F_ne i j hij)
    rw [map_mul, map_mul] at e
    have e' : E k q n i * F k q n j = F k q n j * E k q n i := e
    have h₁ : (K k q n i * F k q n j) ⊗ₜ[k] (E k q n i * K' k q n j) =
        (F k q n j * K k q n i) ⊗ₜ[k] (K' k q n j * E k q n i) := by
      rw [KF, K'E, symm i j, smul_tmul]
    simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, h₁, e']
    abel
  case serre_E i j hij =>
    have s : E k q n i ^ 2 * E k q n j + E k q n j * E k q n i ^ 2 =
        ((q : k) + (q⁻¹ : kˣ)) • (E k q n i * E k q n j * E k q n i) := by
      simpa [E] using rel (.serre_E i j hij)
    apply serre_add cd
    · simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, KE, diag, zpow_ofNat,
        smul_tmul', Units.val_pow_eq_pow_val]
    · simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, KE, hij, zpow_neg_one,
        smul_tmul']
    · simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, KE, symm j i, hij,
        zpow_neg_one, smul_tmul']
    · simp only [Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, ← add_tmul, ← smul_tmul', s]
    · simp only [pow_two, Algebra.TensorProduct.tmul_mul_tmul, mul_assoc] at s ⊢
      rw [show K k q n i * (K k q n j * K k q n i) = K k q n i * (K k q n i * K k q n j) by
          rw [KK j i], show K k q n j * (K k q n i * K k q n i) =
            K k q n i * (K k q n i * K k q n j) by rw [← mul_assoc, KK j i, mul_assoc, KK j i],
        ← tmul_add, s, tmul_smul]
  case serre_F i j hij =>
    have s : F k q n i ^ 2 * F k q n j + F k q n j * F k q n i ^ 2 =
        ((q : k) + (q⁻¹ : kˣ)) • (F k q n i * F k q n j * F k q n i) := by
      simpa [F] using rel (.serre_F i j hij)
    rw [add_comm (F k q n i ⊗ₜ[k] K' k q n i), add_comm (F k q n j ⊗ₜ[k] K' k q n j)]
    apply serre_add cd
    · simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, K'F, diag, zpow_ofNat,
        tmul_smul, Units.val_pow_eq_pow_val]
    · simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, K'F, hij, zpow_neg_one,
        tmul_smul]
    · simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, K'F, symm j i, hij,
        zpow_neg_one, tmul_smul]
    · simp only [Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, ← tmul_add, ← tmul_smul, s]
    · simp only [pow_two, Algebra.TensorProduct.tmul_mul_tmul, mul_assoc] at s ⊢
      rw [show K' k q n i * (K' k q n j * K' k q n i) = K' k q n i * (K' k q n i * K' k q n j) by
          rw [K'K' j i], show K' k q n j * (K' k q n i * K' k q n i) =
            K' k q n i * (K' k q n i * K' k q n j) by
          rw [← mul_assoc, K'K' j i, mul_assoc, K'K' j i],
        ← add_tmul, s, ← smul_tmul']
  case comm_E i j hij =>
    have e : E k q n i * E k q n j = E k q n j * E k q n i := by
      simpa [E] using rel (.comm_E i j hij)
    simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, KE, hij,
      symm j i, zpow_zero, Units.val_one, one_smul, e, KK i j]
    abel
  case comm_F i j hij =>
    have e : F k q n i * F k q n j = F k q n j * F k q n i := by
      simpa [F] using rel (.comm_F i j hij)
    simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, K'F, hij,
      symm j i, zpow_zero, Units.val_one, one_smul, e, K'K' i j]
    abel

variable (k) in
/-- The coproduct of `D_q(𝔟)`: the algebra map to the tensor square with
`Δ (E i) = E i ⊗ 1 + K i ⊗ E i`, `Δ (F i) = F i ⊗ K' i + 1 ⊗ F i`, `Δ (K i) = K i ⊗ K i` and
`Δ (K' i) = K' i ⊗ K' i`.

See more: schrader-shapiro-cluster-realization-u p.9 -/
noncomputable def comul : BorelDouble k q n →ₐ[k] BorelDouble k q n ⊗[k] BorelDouble k q n :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (comulGen k q n),
    fun _ _ h => lift_comulGen_rel q n h⟩

end QuantumGroup.BorelDouble
