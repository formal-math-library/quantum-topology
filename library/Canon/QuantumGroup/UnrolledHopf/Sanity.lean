/-
Tests for the Hopf algebra structure of the unrolled quantum group of `sl(2)`.
-/
import Canon.QuantumGroup.UnrolledHopf
import Canon.Lemmas.QuantumGroup.UnrolledTwoDim
import Canon.Lemmas.QuantumGroup.UnrolledClosure
import Canon.Hopf.Representation
import Canon.Hopf.QuantumTrace
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Tests for the Hopf algebra structure of `U_q^H sl(2)`

* The values of the coproduct, the counit and the antipode on the five generators.
* `K` and `K⁻¹` are group-like; the square of the antipode is conjugation by `K`, so `K` is a
  pivotal element; the antipode is bijective.
* Computed values on products: `Δ (E²)`, `Δ (K E)`, `S (E F)`, `S (F E)`, `S (E²)`, `ε` of
  monomials.
* The action on tensor products and duals of representations, and its values in a
  two-dimensional representation.
* For `q² ≠ 1`: the coproduct is not cocommutative, the antipode is not an involution and is
  not multiplicative.
* The same over `ℂ` at the parameter `q = exp (π i / r)`, `r ≥ 2`, of the sources.
* The relations `E ^ r = F ^ r = 0` of the sources: at `q = exp (π i / r)`,
  `Δ (E ^ r) = 1 ⊗ E ^ r + E ^ r ⊗ K ^ r` and `Δ (F ^ r) = K⁻ʳ ⊗ F ^ r + F ^ r ⊗ 1`; the counit
  kills the powers of `E` and `F`, and the antipode sends them to multiples of `E ^ n K⁻ⁿ` and
  `Kⁿ F ^ n`.
-/

namespace QuantumGroup

namespace UnrolledHopfSanity

open UnrolledSl2 TensorProduct

universe u

variable {k : Type u} [Field k] {q : kˣ}

section Values

/-- `Δ E = 1 ⊗ E + E ⊗ K`. -/
theorem comul_E :
    Coalgebra.comul (R := k) (E : UnrolledSl2 k q) = 1 ⊗ₜ E + E ⊗ₜ K := comulAlgHom_E

/-- `Δ F = K⁻¹ ⊗ F + F ⊗ 1`. -/
theorem comul_F :
    Coalgebra.comul (R := k) (F : UnrolledSl2 k q) = Kinv ⊗ₜ F + F ⊗ₜ 1 := comulAlgHom_F

/-- `Δ H = H ⊗ 1 + 1 ⊗ H`. -/
theorem comul_H :
    Coalgebra.comul (R := k) (H : UnrolledSl2 k q) = H ⊗ₜ 1 + 1 ⊗ₜ H := comulAlgHom_H

/-- `Δ K = K ⊗ K`. -/
theorem comul_K :
    Coalgebra.comul (R := k) (K : UnrolledSl2 k q) = K ⊗ₜ K := comulAlgHom_K

/-- `Δ K⁻¹ = K⁻¹ ⊗ K⁻¹`. -/
theorem comul_Kinv :
    Coalgebra.comul (R := k) (Kinv : UnrolledSl2 k q) = Kinv ⊗ₜ Kinv := comulAlgHom_Kinv

/-- `ε E = 0`. -/
theorem counit_E : Coalgebra.counit (R := k) (E : UnrolledSl2 k q) = 0 := counitAlgHom_E

/-- `ε F = 0`. -/
theorem counit_F : Coalgebra.counit (R := k) (F : UnrolledSl2 k q) = 0 := counitAlgHom_F

/-- `ε H = 0`. -/
theorem counit_H : Coalgebra.counit (R := k) (H : UnrolledSl2 k q) = 0 := counitAlgHom_H

/-- `ε K = 1`. -/
theorem counit_K : Coalgebra.counit (R := k) (K : UnrolledSl2 k q) = 1 := counitAlgHom_K

/-- `ε K⁻¹ = 1`. -/
theorem counit_Kinv : Coalgebra.counit (R := k) (Kinv : UnrolledSl2 k q) = 1 :=
  counitAlgHom_Kinv

/-- `S E = -E K⁻¹`. -/
theorem antipode_E : HopfAlgebra.antipode k (E : UnrolledSl2 k q) = -(E * Kinv) :=
  congrArg MulOpposite.unop antipodeAlgHom_E

/-- `S F = -K F`. -/
theorem antipode_F : HopfAlgebra.antipode k (F : UnrolledSl2 k q) = -(K * F) :=
  congrArg MulOpposite.unop antipodeAlgHom_F

/-- `S H = -H`. -/
theorem antipode_H : HopfAlgebra.antipode k (H : UnrolledSl2 k q) = -H :=
  congrArg MulOpposite.unop antipodeAlgHom_H

/-- `S K = K⁻¹`. -/
theorem antipode_K : HopfAlgebra.antipode k (K : UnrolledSl2 k q) = Kinv :=
  congrArg MulOpposite.unop antipodeAlgHom_K

/-- `S K⁻¹ = K`. -/
theorem antipode_Kinv : HopfAlgebra.antipode k (Kinv : UnrolledSl2 k q) = K :=
  congrArg MulOpposite.unop antipodeAlgHom_Kinv

end Values

section Structure

/-- `K` is group-like. -/
theorem isGroupLikeElem_K : IsGroupLikeElem k (K : UnrolledSl2 k q) :=
  ⟨counit_K, comul_K⟩

/-- `K⁻¹` is group-like. -/
theorem isGroupLikeElem_Kinv : IsGroupLikeElem k (Kinv : UnrolledSl2 k q) :=
  ⟨counit_Kinv, comul_Kinv⟩

/-- The square of the antipode is conjugation by `K`: `S (S x) = K x K⁻¹` for every `x`. -/
theorem antipode_antipode (x : UnrolledSl2 k q) :
    HopfAlgebra.antipode k (HopfAlgebra.antipode k x) = K * x * Kinv := by
  obtain ⟨y, rfl⟩ := mk_surjective x
  induction y using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, map_smul,
      HopfAlgebra.antipode_one, HopfAlgebra.antipode_one, mul_smul_comm, mul_one, smul_mul_assoc,
      K_mul_Kinv]
  | grade1 i =>
    fin_cases i
    · change HopfAlgebra.antipode k (HopfAlgebra.antipode k E) = K * E * Kinv
      rw [antipode_E, map_neg, HopfAlgebra.antipode_mul_antidistrib, antipode_E, antipode_Kinv,
        mul_neg, neg_neg, mul_assoc]
    · change HopfAlgebra.antipode k (HopfAlgebra.antipode k F) = K * F * Kinv
      rw [antipode_F, map_neg, HopfAlgebra.antipode_mul_antidistrib, antipode_F, antipode_K,
        neg_mul, neg_neg]
    · change HopfAlgebra.antipode k (HopfAlgebra.antipode k K) = K * K * Kinv
      rw [antipode_K, antipode_Kinv, mul_assoc, K_mul_Kinv, mul_one]
    · change HopfAlgebra.antipode k (HopfAlgebra.antipode k Kinv) = K * Kinv * Kinv
      rw [antipode_Kinv, antipode_K, K_mul_Kinv, one_mul]
    · change HopfAlgebra.antipode k (HopfAlgebra.antipode k H) = K * H * Kinv
      rw [antipode_H, map_neg, antipode_H, neg_neg, ← H_mul_K, mul_assoc, K_mul_Kinv, mul_one]
  | mul a b ha hb =>
    rw [map_mul, HopfAlgebra.antipode_mul_antidistrib, HopfAlgebra.antipode_mul_antidistrib, ha,
      hb]
    simp only [mul_assoc, Kinv_mul_K_mul]
  | add a b ha hb => simp only [map_add, ha, hb, mul_add, add_mul]

/-- `K` is a pivotal element: it is group-like and conjugation by it is the square of the
antipode. -/
theorem isPivotalElem_K : Hopf.IsPivotalElem k (K : UnrolledSl2 k q) :=
  ⟨isGroupLikeElem_K, fun x => by rw [antipode_antipode, antipode_K]⟩

/-- The antipode is bijective. -/
theorem antipode_bijective :
    Function.Bijective fun x : UnrolledSl2 k q => HopfAlgebra.antipode k x := by
  constructor
  · intro x y h
    have h2 := congrArg (HopfAlgebra.antipode k) h
    rw [antipode_antipode, antipode_antipode] at h2
    have h3 := congrArg (fun z => Kinv * z * K) h2
    simpa only [mul_assoc, Kinv_mul_K_mul, Kinv_mul_K, mul_one] using h3
  · intro y
    refine ⟨HopfAlgebra.antipode k (Kinv * y * K), ?_⟩
    change HopfAlgebra.antipode k (HopfAlgebra.antipode k (Kinv * y * K)) = y
    rw [antipode_antipode]
    simp only [mul_assoc, K_mul_Kinv_mul, K_mul_Kinv, mul_one]

end Structure

section Products

/-- `Δ (E²) = 1 ⊗ E² + (1 + q²) E ⊗ E K + E² ⊗ K²`. -/
theorem comul_E_mul_E :
    Coalgebra.comul (R := k) (E * E : UnrolledSl2 k q) =
      1 ⊗ₜ (E * E) + (1 + (q : k) ^ 2) • (E ⊗ₜ (E * K)) + (E * E) ⊗ₜ (K * K) := by
  rw [Bialgebra.comul_mul, comul_E]
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, K_mul_E,
    TensorProduct.tmul_smul, add_smul, one_smul]
  abel

/-- `Δ (K E) = K ⊗ K E + K E ⊗ K²`. -/
theorem comul_K_mul_E :
    Coalgebra.comul (R := k) (K * E : UnrolledSl2 k q) =
      K ⊗ₜ (K * E) + (K * E) ⊗ₜ (K * K) := by
  rw [Bialgebra.comul_mul, comul_E, comul_K]
  simp only [mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one]

/-- `S (E F) = F E`. -/
theorem antipode_E_mul_F : HopfAlgebra.antipode k (E * F : UnrolledSl2 k q) = F * E := by
  rw [HopfAlgebra.antipode_mul_antidistrib, antipode_E, antipode_F, neg_mul_neg]
  have h : (K * F * (E * Kinv) : UnrolledSl2 k q) = (K * F * Kinv) * (K * E * Kinv) := by
    simp only [mul_assoc, Kinv_mul_K_mul]
  rw [h, K_mul_F_mul_Kinv, K_mul_E_mul_Kinv, smul_mul_smul_comm, inv_sq_mul_sq, one_smul]

/-- `S (F E) = E F`. -/
theorem antipode_F_mul_E : HopfAlgebra.antipode k (F * E : UnrolledSl2 k q) = E * F := by
  rw [HopfAlgebra.antipode_mul_antidistrib, antipode_E, antipode_F, neg_mul_neg]
  simp only [mul_assoc, Kinv_mul_K_mul]

/-- `S (E²) = q⁻² E² K⁻²`. -/
theorem antipode_E_mul_E :
    HopfAlgebra.antipode k (E * E : UnrolledSl2 k q) =
      ((q : k)⁻¹ ^ 2) • (E * E * (Kinv * Kinv)) := by
  rw [HopfAlgebra.antipode_mul_antidistrib, antipode_E, neg_mul_neg]
  have h : (E * Kinv * (E * Kinv) : UnrolledSl2 k q) = E * (Kinv * E) * Kinv := by
    simp only [mul_assoc]
  have h2 : (Kinv * E : UnrolledSl2 k q) = ((q : k)⁻¹ ^ 2) • (E * Kinv) := by
    rw [E_mul_Kinv, smul_smul, inv_sq_mul_sq, one_smul]
  rw [h, h2, mul_smul_comm, smul_mul_assoc]
  simp only [mul_assoc]

/-- `ε (E F) = 0`, `ε (K K) = 1` and `ε (K - K⁻¹) = 0`. -/
theorem counit_products :
    Coalgebra.counit (R := k) (E * F : UnrolledSl2 k q) = 0 ∧
      Coalgebra.counit (R := k) (K * K : UnrolledSl2 k q) = 1 ∧
      Coalgebra.counit (R := k) (K - Kinv : UnrolledSl2 k q) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Bialgebra.counit_mul, counit_E, zero_mul]
  · rw [Bialgebra.counit_mul, counit_K, one_mul]
  · rw [map_sub, counit_K, counit_Kinv, sub_self]

end Products

section Representations

variable {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (ρ : UnrolledSl2 k q →ₐ[k] Module.End k V) (σ : UnrolledSl2 k q →ₐ[k] Module.End k W)

/-- Through the coproduct, `E` acts on a tensor product of two representations by
`E (v ⊗ w) = v ⊗ E w + E v ⊗ K w`. -/
theorem comul_E_tensor_apply (v : V) (w : W) :
    Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (Algebra.TensorProduct.map ρ σ (Coalgebra.comul (R := k) E)) (v ⊗ₜ[k] w) =
      v ⊗ₜ[k] σ E w + ρ E v ⊗ₜ[k] σ K w := by
  rw [comul_E, map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_add,
    map_one]
  rfl

/-- Through the coproduct, `F` acts on a tensor product of two representations by
`F (v ⊗ w) = K⁻¹ v ⊗ F w + F v ⊗ w`. -/
theorem comul_F_tensor_apply (v : V) (w : W) :
    Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (Algebra.TensorProduct.map ρ σ (Coalgebra.comul (R := k) F)) (v ⊗ₜ[k] w) =
      ρ Kinv v ⊗ₜ[k] σ F w + ρ F v ⊗ₜ[k] w := by
  rw [comul_F, map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_add,
    map_one]
  rfl

/-- Through the coproduct, `H` acts on a tensor product of two representations by
`H (v ⊗ w) = H v ⊗ w + v ⊗ H w`. -/
theorem comul_H_tensor_apply (v : V) (w : W) :
    Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (Algebra.TensorProduct.map ρ σ (Coalgebra.comul (R := k) H)) (v ⊗ₜ[k] w) =
      ρ H v ⊗ₜ[k] w + v ⊗ₜ[k] σ H w := by
  rw [comul_H, map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_add,
    map_one, map_one]
  rfl

/-- Through the coproduct, `K` acts on a tensor product of two representations by
`K (v ⊗ w) = K v ⊗ K w`. -/
theorem comul_K_tensor_apply (v : V) (w : W) :
    Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (Algebra.TensorProduct.map ρ σ (Coalgebra.comul (R := k) K)) (v ⊗ₜ[k] w) =
      ρ K v ⊗ₜ[k] σ K w := by
  rw [comul_K, Algebra.TensorProduct.map_tmul]
  rfl

/-- The tensor product of representations of the library, `Hopf.tensorRep`, gives
`E (v ⊗ w) = v ⊗ E w + E v ⊗ K w`. -/
theorem tensorRep_E_apply (v : V) (w : W) :
    Hopf.tensorRep ρ σ E (v ⊗ₜ[k] w) = v ⊗ₜ[k] σ E w + ρ E v ⊗ₜ[k] σ K w :=
  comul_E_tensor_apply ρ σ v w

/-- The dual representation of the library, `Hopf.dualRep`, gives `(E φ) v = -φ (E K⁻¹ v)`. -/
theorem dualRep_E_apply (φ : Module.Dual k V) (v : V) :
    Hopf.dualRep ρ E φ v = -φ (ρ E (ρ Kinv v)) := by
  change φ (ρ (HopfAlgebra.antipode k E) v) = _
  rw [antipode_E, map_neg, map_mul, LinearMap.neg_apply, map_neg, Module.End.mul_apply]

/-- The dual representation of the library, `Hopf.dualRep`, gives `(F φ) v = -φ (K F v)`. -/
theorem dualRep_F_apply (φ : Module.Dual k V) (v : V) :
    Hopf.dualRep ρ F φ v = -φ (ρ K (ρ F v)) := by
  change φ (ρ (HopfAlgebra.antipode k F) v) = _
  rw [antipode_F, map_neg, map_mul, LinearMap.neg_apply, map_neg, Module.End.mul_apply]

/-- The dual representation gives `(H φ) v = -φ (H v)`: the weights of the dual are the
opposites of the weights. -/
theorem dualRep_H_apply (φ : Module.Dual k V) (v : V) :
    Hopf.dualRep ρ H φ v = -φ (ρ H v) := by
  rw [dualRep_H]
  rfl

/-- The dual representation gives `(K⁻¹ φ) v = φ (K v)`. -/
theorem dualRep_Kinv_apply (φ : Module.Dual k V) (v : V) :
    Hopf.dualRep ρ Kinv φ v = φ (ρ K v) := by
  rw [dualRep_Kinv]
  rfl

end Representations

section TwoDimensional

variable (hq : (q : k) ^ 2 ≠ 1)

include hq

/-- For `q² ≠ 1` there is a representation on `k²` with `E e₁ = e₀` and `K e₁ = q⁻¹ e₁` in
which, through the coproduct, `E (e₁ ⊗ e₁) = e₁ ⊗ e₀ + q⁻¹ e₀ ⊗ e₁`. -/
theorem exists_rep_comul_E_apply :
    ∃ ρ : UnrolledSl2 k q →ₐ[k] Module.End k (Fin 2 → k),
      ρ E ![0, 1] = ![1, 0] ∧ ρ K ![0, 1] = (q : k)⁻¹ • ![0, 1] ∧
      Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
          (Algebra.TensorProduct.map ρ ρ (Coalgebra.comul (R := k) E))
          (![0, 1] ⊗ₜ[k] ![0, 1]) =
        ![0, 1] ⊗ₜ[k] ![1, 0] + (q : k)⁻¹ • (![1, 0] ⊗ₜ[k] ![0, 1]) := by
  have hE : twoDimRep hq E ![0, 1] = ![1, 0] := by rw [twoDimRep_E_apply]; simp
  have hK : twoDimRep hq K ![0, 1] = (q : k)⁻¹ • ![0, 1] := by rw [twoDimRep_K_apply]; simp
  refine ⟨twoDimRep hq, hE, hK, ?_⟩
  rw [comul_E_tensor_apply, hE, hK, TensorProduct.tmul_smul]

/-- For `q² ≠ 1` there is a representation on `k²` with `F e₀ = e₁` and `K⁻¹ e₀ = q⁻¹ e₀` in
which, through the coproduct, `F (e₀ ⊗ e₀) = q⁻¹ e₀ ⊗ e₁ + e₁ ⊗ e₀`. -/
theorem exists_rep_comul_F_apply :
    ∃ ρ : UnrolledSl2 k q →ₐ[k] Module.End k (Fin 2 → k),
      ρ F ![1, 0] = ![0, 1] ∧ ρ Kinv ![1, 0] = (q : k)⁻¹ • ![1, 0] ∧
      Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
          (Algebra.TensorProduct.map ρ ρ (Coalgebra.comul (R := k) F))
          (![1, 0] ⊗ₜ[k] ![1, 0]) =
        (q : k)⁻¹ • (![1, 0] ⊗ₜ[k] ![0, 1]) + ![0, 1] ⊗ₜ[k] ![1, 0] := by
  have hF : twoDimRep hq F ![1, 0] = ![0, 1] := by rw [twoDimRep_F_apply]; simp
  have hK : twoDimRep hq Kinv ![1, 0] = (q : k)⁻¹ • ![1, 0] := by
    rw [twoDimRep_Kinv_apply]; simp
  refine ⟨twoDimRep hq, hF, hK, ?_⟩
  rw [comul_F_tensor_apply, hF, hK, TensorProduct.smul_tmul']

/-- For `q² ≠ 1` there is a representation on `k²` with `E e₁ = e₀` and `K⁻¹ e₁ = q e₁` in
which the antipode of `E` sends `e₁` to `-q e₀`. -/
theorem exists_rep_antipode_E_apply :
    ∃ ρ : UnrolledSl2 k q →ₐ[k] Module.End k (Fin 2 → k),
      ρ E ![0, 1] = ![1, 0] ∧ ρ Kinv ![0, 1] = (q : k) • ![0, 1] ∧
      ρ (HopfAlgebra.antipode k E) ![0, 1] = -((q : k) • ![1, 0]) := by
  have hE : twoDimRep hq E ![0, 1] = ![1, 0] := by rw [twoDimRep_E_apply]; simp
  have hK : twoDimRep hq Kinv ![0, 1] = (q : k) • ![0, 1] := by
    rw [twoDimRep_Kinv_apply]; simp
  refine ⟨twoDimRep hq, hE, hK, ?_⟩
  rw [antipode_E, map_neg, map_mul, LinearMap.neg_apply, Module.End.mul_apply, hK, map_smul, hE]

/-- For `q² ≠ 1` the coproduct is not cocommutative: the flip does not fix `Δ E`. -/
theorem comm_comul_E_ne :
    TensorProduct.comm k (UnrolledSl2 k q) (UnrolledSl2 k q) (Coalgebra.comul E) ≠
      Coalgebra.comul (R := k) (E : UnrolledSl2 k q) := by
  intro h
  have h1 := congrArg
    (LinearMap.mul' k k ∘ₗ TensorProduct.map
      (Matrix.entryLinearMap k k 0 1 ∘ₗ (twoDimMat hq).toLinearMap)
      (Matrix.entryLinearMap k k 0 0 ∘ₗ (twoDimMat hq).toLinearMap)) h
  rw [comul_E] at h1
  simp at h1
  exact hq (by rw [← h1, one_pow])

/-- For `q² ≠ 1` the antipode is not an involution: `S (S E) ≠ E`. -/
theorem antipode_antipode_E_ne :
    HopfAlgebra.antipode k (HopfAlgebra.antipode k E) ≠ (E : UnrolledSl2 k q) := by
  rw [antipode_antipode, K_mul_E_mul_Kinv]
  intro h
  have h1 := congrFun (congrFun (congrArg (twoDimMat hq) h) 0) 1
  rw [map_smul, twoDimMat_E] at h1
  exact hq (by simpa using h1)

/-- For `q² ≠ 1` the antipode is not multiplicative: `S (E F) ≠ S E * S F`. -/
theorem antipode_E_mul_F_ne :
    HopfAlgebra.antipode k (E * F : UnrolledSl2 k q) ≠
      HopfAlgebra.antipode k E * HopfAlgebra.antipode k F := by
  rw [antipode_E_mul_F, antipode_E, antipode_F, neg_mul_neg]
  simp only [mul_assoc, Kinv_mul_K_mul]
  exact fun h => E_mul_F_ne hq h.symm

end TwoDimensional

section SourceParameter

/-- The parameter `q = exp (π i / r)` of the sources satisfies `q² ≠ 1` for `r ≥ 2`. -/
theorem exp_sq_ne_one {r : ℕ} (hr : 2 ≤ r) {q : ℂˣ}
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I / r)) : (q : ℂ) ^ 2 ≠ 1 := by
  intro h
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have h1 : (q : ℂ) ^ 2 = Complex.exp (2 * (Real.pi * Complex.I / r)) := by
    rw [hq, ← Complex.exp_nat_mul]
    norm_num
  rw [h1, Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have h2 : ((1 : ℤ) : ℂ) = ((n * r : ℤ) : ℂ) := by
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    push_cast
    field_simp at hn
    linear_combination hn
  have h3 : (1 : ℤ) = n * r := by exact_mod_cast h2
  have h4 : (r : ℤ) ≤ 1 := Int.le_of_dvd one_pos ⟨n, by rw [mul_comm]; exact h3⟩
  omega

/-- Over `ℂ` at the parameter `q = exp (π i / r)` of the sources, `r ≥ 2`, the coproduct is not
cocommutative. -/
theorem source_comm_comul_E_ne {r : ℕ} (hr : 2 ≤ r) (q : ℂˣ)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I / r)) :
    TensorProduct.comm ℂ (UnrolledSl2 ℂ q) (UnrolledSl2 ℂ q) (Coalgebra.comul E) ≠
      Coalgebra.comul (R := ℂ) (E : UnrolledSl2 ℂ q) :=
  comm_comul_E_ne (exp_sq_ne_one hr hq)

/-- Over `ℂ` at the parameter `q = exp (π i / r)` of the sources, `r ≥ 2`, the antipode is not
an involution. -/
theorem source_antipode_antipode_E_ne {r : ℕ} (hr : 2 ≤ r) (q : ℂˣ)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I / r)) :
    HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ E) ≠ (E : UnrolledSl2 ℂ q) :=
  antipode_antipode_E_ne (exp_sq_ne_one hr hq)

/-- Over `ℂ` at `q = exp (π i / 2)`, the case `r = 2` of the sources, `q² = -1` and the middle
term of `Δ (E²)` vanishes: `Δ (E²) = 1 ⊗ E² + E² ⊗ K²`. -/
theorem source_two_comul_E_mul_E (q : ℂˣ)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I / 2)) :
    Coalgebra.comul (R := ℂ) (E * E : UnrolledSl2 ℂ q) =
      1 ⊗ₜ (E * E) + (E * E) ⊗ₜ (K * K) := by
  have h : 1 + (q : ℂ) ^ 2 = 0 := by
    rw [hq, ← Complex.exp_nat_mul]
    have h2 : ((2 : ℕ) : ℂ) * (Real.pi * Complex.I / 2) = Real.pi * Complex.I := by
      push_cast
      ring
    rw [h2, Complex.exp_pi_mul_I]
    ring
  rw [comul_E_mul_E, h, zero_smul, add_zero]

end SourceParameter

section SourceQuotient

/-- `ε (E ^ n) = 0` and `ε (F ^ n) = 0` for `n ≠ 0`. -/
theorem counit_E_pow_and_F_pow {n : ℕ} (hn : n ≠ 0) :
    Coalgebra.counit (R := k) ((E : UnrolledSl2 k q) ^ n) = 0 ∧
      Coalgebra.counit (R := k) ((F : UnrolledSl2 k q) ^ n) = 0 := by
  rw [Bialgebra.counit_pow, Bialgebra.counit_pow, counit_E, counit_F, zero_pow hn]
  exact ⟨rfl, rfl⟩

/-- `S (E ^ n) = (-1) ^ n q ^ (-n (n - 1)) E ^ n K⁻ⁿ`: the antipode of a power of `E` is a
multiple of that power times a power of `K⁻¹`. -/
theorem antipode_E_pow_eq (n : ℕ) :
    HopfAlgebra.antipode k ((E : UnrolledSl2 k q) ^ n) =
      ((-1) ^ n * ((q⁻¹ : kˣ) : k) ^ (n * (n - 1))) • (E ^ n * Kinv ^ n) := by
  rw [antipode_E_pow, neg_pow, E_mul_Kinv_pow, mul_smul]
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow, h.neg_one_pow, one_mul, one_smul]
  · rw [h.neg_one_pow, h.neg_one_pow, neg_one_mul, neg_smul, one_smul]

/-- `S (F ^ n) = (-1) ^ n q ^ (n (n - 1)) Kⁿ F ^ n`: the antipode of a power of `F` is a
multiple of a power of `K` times that power. -/
theorem antipode_F_pow_eq (n : ℕ) :
    HopfAlgebra.antipode k ((F : UnrolledSl2 k q) ^ n) =
      ((-1) ^ n * (q : k) ^ (n * (n - 1))) • (K ^ n * F ^ n) := by
  rw [antipode_F_pow, neg_pow, K_mul_F_pow, mul_smul]
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow, h.neg_one_pow, one_mul, one_smul]
  · rw [h.neg_one_pow, h.neg_one_pow, neg_one_mul, neg_smul, one_smul]

/-- At the parameter `q = exp (π i / r)` of the sources, `r ≠ 0`, the middle terms of
`Δ (E ^ r) = (1 ⊗ E + E ⊗ K) ^ r` vanish, as the Gaussian binomial coefficients `[r choose s]`,
`0 < s < r`, do: `Δ (E ^ r) = 1 ⊗ E ^ r + E ^ r ⊗ K ^ r`. -/
theorem source_comul_E_pow {r : ℕ} (hr : r ≠ 0) :
    Coalgebra.comul (R := ℂ) ((E : UnrolledSl2 ℂ (rootQ r)) ^ r) =
      1 ⊗ₜ (E ^ r) + (E ^ r) ⊗ₜ (K ^ r) := by
  have hcomm : (E ⊗ₜ[ℂ] K : UnrolledSl2 ℂ (rootQ r) ⊗[ℂ] UnrolledSl2 ℂ (rootQ r)) * (1 ⊗ₜ E) =
      (((rootQ r : ℂˣ) : ℂ) ^ 2) • ((1 ⊗ₜ E) * (E ⊗ₜ K)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul, K_mul_E, TensorProduct.tmul_smul]
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  rw [Bialgebra.comul_pow, comul_E, add_pow_of_qcomm (rootQ (m + 1)) hcomm (m + 1),
    Finset.sum_range_succ, Finset.sum_range_succ']
  rw [Finset.sum_eq_zero fun s hs => by
    rw [qBinomial_rootQ_eq_zero (Nat.succ_pos s) (Nat.succ_lt_succ (Finset.mem_range.1 hs)),
      mul_zero, zero_smul]]
  simp only [zero_add, Nat.sub_zero, zero_mul, pow_zero, qBinomial_zero_right, mul_one, one_smul,
    one_mul, Nat.sub_self, mul_zero, qBinomial_self, Algebra.TensorProduct.tmul_pow, one_pow]
  exact add_comm _ _

/-- At the parameter `q = exp (π i / r)` of the sources, `r ≠ 0`:
`Δ (F ^ r) = K⁻ʳ ⊗ F ^ r + F ^ r ⊗ 1`. With the values of the counit and of the antipode on
powers these are the identities that make the relations `E ^ r = F ^ r = 0` of the sources
compatible with the coproduct, the counit and the antipode. -/
theorem source_comul_F_pow {r : ℕ} (hr : r ≠ 0) :
    Coalgebra.comul (R := ℂ) ((F : UnrolledSl2 ℂ (rootQ r)) ^ r) =
      (Kinv ^ r) ⊗ₜ (F ^ r) + (F ^ r) ⊗ₜ 1 := by
  have hcomm : (Kinv ⊗ₜ[ℂ] F : UnrolledSl2 ℂ (rootQ r) ⊗[ℂ] UnrolledSl2 ℂ (rootQ r)) * (F ⊗ₜ 1) =
      (((rootQ r : ℂˣ) : ℂ) ^ 2) • ((F ⊗ₜ 1) * (Kinv ⊗ₜ F)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul, F_mul_Kinv, TensorProduct.smul_tmul', smul_smul, ← mul_pow,
      mul_inv_cancel₀ (rootQ r).ne_zero, one_pow, one_smul]
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  rw [Bialgebra.comul_pow, comul_F, add_comm (Kinv ⊗ₜ[ℂ] F) (F ⊗ₜ[ℂ] 1),
    add_pow_of_qcomm (rootQ (m + 1)) hcomm (m + 1), Finset.sum_range_succ,
    Finset.sum_range_succ']
  rw [Finset.sum_eq_zero fun s hs => by
    rw [qBinomial_rootQ_eq_zero (Nat.succ_pos s) (Nat.succ_lt_succ (Finset.mem_range.1 hs)),
      mul_zero, zero_smul]]
  simp only [zero_add, Nat.sub_zero, zero_mul, pow_zero, qBinomial_zero_right, mul_one, one_smul,
    one_mul, Nat.sub_self, mul_zero, qBinomial_self, Algebra.TensorProduct.tmul_pow, one_pow]

end SourceQuotient

end UnrolledHopfSanity

end QuantumGroup
