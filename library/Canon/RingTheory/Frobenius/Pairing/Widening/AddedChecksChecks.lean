import Canon.RingTheory.Frobenius.Pairing
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Data.Matrix.Mul

open TensorPower LinearMap

namespace AddedChecks

open TensorProduct

namespace TensorPower

variable {k : Type*} [CommSemiring k] {A : Type*} [AddCommMonoid A] [Module k A]

theorem juxtapose_tprod_append {m n p q : ℕ} (φ : ⨂[k]^m A →ₗ[k] ⨂[k]^n A)
    (ψ : ⨂[k]^p A →ₗ[k] ⨂[k]^q A) (f : Fin m → A) (g : Fin p → A) :
    juxtapose φ ψ (PiTensorProduct.tprod k (Fin.append f g)) =
      mulEquiv (φ (PiTensorProduct.tprod k f) ⊗ₜ ψ (PiTensorProduct.tprod k g)) := by
  rw [← tprod_mul_tprod k f g, gMul_def]
  simp [juxtapose]

theorem juxtapose_comp {m n r p q s : ℕ} (φ : ⨂[k]^m A →ₗ[k] ⨂[k]^n A)
    (φ' : ⨂[k]^n A →ₗ[k] ⨂[k]^r A) (ψ : ⨂[k]^p A →ₗ[k] ⨂[k]^q A)
    (ψ' : ⨂[k]^q A →ₗ[k] ⨂[k]^s A) :
    juxtapose (φ' ∘ₗ φ) (ψ' ∘ₗ ψ) = juxtapose φ' ψ' ∘ₗ juxtapose φ ψ := by
  apply LinearMap.ext
  intro x
  simp [juxtapose, TensorProduct.map_comp]

theorem juxtapose_id {m p : ℕ} :
    juxtapose (LinearMap.id : ⨂[k]^m A →ₗ[k] ⨂[k]^m A) (LinearMap.id : ⨂[k]^p A →ₗ[k] _) =
      LinearMap.id := by
  apply LinearMap.ext
  intro x
  simp [juxtapose]

end TensorPower

theorem Algebra.self_mul'_linearMap (k : Type*) [Field k] :
    (∀ a b : k, LinearMap.mul' k k (a ⊗ₜ b) = a * b) ∧ Algebra.linearMap k k = LinearMap.id :=
  ⟨fun _ _ => LinearMap.mul'_apply, LinearMap.ext fun _ => rfl⟩

namespace LinearMap

variable {k : Type*} [CommSemiring k]
variable {V : Type*} [AddCommMonoid V] [Module k V] {W : Type*} [AddCommMonoid W] [Module k W]

theorem leftSnake_apply_eq_zero (β : V →ₗ[k] W →ₗ[k] k) (γ : k →ₗ[k] W ⊗[k] V) (v : V)
    (hv : ∀ w, β v w = 0) : leftSnake β γ v = 0 := by
  simp only [leftSnake, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.rid_symm_apply, TensorProduct.map_tmul, LinearMap.id_apply]
  induction γ 1 using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [hv]
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy, add_zero]

theorem rightSnake_apply_eq_zero (β : V →ₗ[k] W →ₗ[k] k) (γ : k →ₗ[k] W ⊗[k] V) (w : W)
    (hw : ∀ v, β v w = 0) : rightSnake β γ w = 0 := by
  simp only [rightSnake, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.lid_symm_apply, TensorProduct.map_tmul, LinearMap.id_apply]
  induction γ 1 using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [hw]
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy, add_zero]

noncomputable def fstPairing : ℚ →ₗ[ℚ] ℚ × ℚ →ₗ[ℚ] ℚ :=
  (LinearMap.mul ℚ ℚ).compl₂ (LinearMap.fst ℚ ℚ ℚ)

theorem isNondegenerate_mul : IsNondegenerate (LinearMap.mul ℚ ℚ) := by
  refine ⟨⟨LinearMap.toSpanSingleton ℚ _ (1 ⊗ₜ 1), ?_⟩, ⟨LinearMap.toSpanSingleton ℚ _ (1 ⊗ₜ 1), ?_⟩⟩
  · apply LinearMap.ext
    intro x
    simp [leftSnake]
  · apply LinearMap.ext
    intro x
    simp [rightSnake]

theorem isNondegenerate_zero_punit : IsNondegenerate (0 : PUnit →ₗ[ℚ] PUnit →ₗ[ℚ] ℚ) :=
  ⟨⟨0, LinearMap.ext fun _ => Subsingleton.elim _ _⟩,
    ⟨0, LinearMap.ext fun _ => Subsingleton.elim _ _⟩⟩

theorem not_isNondegenerateLeft_zero : ¬ IsNondegenerateLeft (0 : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ) := by
  rintro ⟨γ, h⟩
  have h1 := LinearMap.congr_fun h 1
  rw [leftSnake_apply_eq_zero _ γ 1 (fun _ => rfl)] at h1
  exact zero_ne_one h1

theorem isNondegenerateLeft_fstPairing : IsNondegenerateLeft fstPairing := by
  refine ⟨LinearMap.toSpanSingleton ℚ _ ((1, 0) ⊗ₜ 1), ?_⟩
  apply LinearMap.ext
  intro x
  simp [leftSnake, fstPairing]

theorem not_isNondegenerateRight_fstPairing : ¬ IsNondegenerateRight fstPairing := by
  rintro ⟨γ, h⟩
  have h1 := LinearMap.congr_fun h (0, 1)
  rw [rightSnake_apply_eq_zero _ γ (0, 1) (fun v => by simp [fstPairing])] at h1
  simpa using congrArg Prod.snd h1

theorem not_isNondegenerate_fstPairing : ¬ IsNondegenerate fstPairing :=
  fun h => not_isNondegenerateRight_fstPairing h.2

noncomputable def entryPairing :
    Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun x y => (x * y) 0 0) (by simp [Matrix.add_mul])
    (by simp [Matrix.smul_mul]) (by simp [Matrix.mul_add]) (by simp [Matrix.mul_smul])

theorem isAssociativePairing_entryPairing :
    IsAssociativePairing (Matrix (Fin 2) (Fin 2) ℚ) entryPairing := by
  intro x a y
  simp [entryPairing, smul_eq_mul, Matrix.mul_assoc]

theorem not_isAssociativePairing_fstSnd :
    ¬ IsAssociativePairing (ℚ × ℚ)
      ((LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.fst ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ)) := by
  intro h
  have h1 := h 1 (1, 0) 1
  simp at h1

end LinearMap

end AddedChecks
