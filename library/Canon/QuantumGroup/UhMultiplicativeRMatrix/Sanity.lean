/-
Tests for the multiplicative universal R-matrix of the h-adic quantum group.
-/
import Canon.QuantumGroup.UhMultiplicativeRMatrix
import Canon.Lemmas.QuantumGroup.UhTensorRep
import Canon.Lemmas.QuantumGroup.RootVectorValues
import Canon.Lemmas.QuantumGroup.UhCartanFactor
import Canon.Lemmas.QuantumGroup.RMatrix.OppositeForm
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.UhHopf
import Canon.Lemmas.Hadic.Exp
import Canon.Lemmas.Hadic.RMatrixFlip
import Canon.Lemmas.RootSystem.RankOneWord
import Canon.Lemmas.RootSystem.LongestWords
import Canon.Lemmas.QuantumGroup.UhSl3Rep
import Canon.Lemmas.QuantumGroup.QuantumWeyl.DrinfeldForm
import Canon.Lemmas.QuantumGroup.QuantumWeyl.DrinfeldFormWeights
import Canon.Lemmas.QuantumGroup.QuantumWeyl.RMatrixUniqueness
import Canon.Lemmas.RootSystem.WordPositivity
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Tests for the multiplicative universal R-matrix

* `drinfeldJimboComul`: its values on the generators, which determine it, its symmetric form in
  the generators `E K^(-1/2)`, `K^(1/2) F`, and its value in the tensor square of the vector
  representation of rank one, where it differs from `comul`.
* `multiplicativeRMatrix`: the values along the empty word, along one letter and in the vector
  representation of rank one; it is the flip of the element `D Θ⁻¹` of Habiro and Lê along every
  word, so that along a reduced word of the longest element it intertwines `drinfeldJimboComul` with its
  opposite.
* `HasDrinfeldForm`: it holds for the products along one letter, along the empty word and along
  the longest word of type `A₂`, which needs monomials whose letters come in two different
  orders; a multiple of the Cartan part has it only if the multiple is `1`; it fails for a term
  whose weights in the two factors are not opposite, even with equal lengths, and, in rank one, for `1`, for the inverse of
  the Cartan part and for the flipped element, a universal R-matrix for the other coproduct; among
  the universal R-matrices it gives back the product along the longest word.
* `IsDrinfeldRMatrix`: it is universality with that normalisation; exactly one element has it, the
  product along any longest word; in rank one the product along the letter has it, while the
  Cartan part, `1` and the second universal R-matrix `(R₂₁)⁻¹` have not.
-/

namespace QuantumGroup

namespace UhB

open PowerSeries Kronecker

section Coproduct

variable {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)

/-- `Δ(E_i) = E_i ⊗̂ K_i + 1 ⊗̂ E_i`. -/
theorem drinfeldJimboComul_E_eq (i : I) : drinfeldJimboComul k C t (E k C t i) =
    Hadic.tmul k (E k C t i) (K k C t i : UhB k C t) + Hadic.tmul k 1 (E k C t i) := by
  rw [drinfeldJimboComul_eq, AlgHom.comp_apply, comul_E, map_add, Hadic.completedTensorComm_tmul,
    Hadic.completedTensorComm_tmul, add_comm]

/-- `Δ(F_i) = F_i ⊗̂ 1 + K_i⁻¹ ⊗̂ F_i`. -/
theorem drinfeldJimboComul_F_eq (i : I) : drinfeldJimboComul k C t (F k C t i) =
    Hadic.tmul k (F k C t i) 1 +
      Hadic.tmul k (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) (F k C t i) := by
  rw [drinfeldJimboComul_eq, AlgHom.comp_apply, comul_F, map_add, Hadic.completedTensorComm_tmul,
    Hadic.completedTensorComm_tmul, add_comm]

/-- `Δ(H_i) = H_i ⊗̂ 1 + 1 ⊗̂ H_i`. -/
theorem drinfeldJimboComul_H_eq (i : I) : drinfeldJimboComul k C t (H k C t i) =
    Hadic.tmul k (H k C t i) 1 + Hadic.tmul k 1 (H k C t i) := by
  rw [drinfeldJimboComul_eq, AlgHom.comp_apply, comul_H, map_add, Hadic.completedTensorComm_tmul,
    Hadic.completedTensorComm_tmul, add_comm]

/-- The values on the generators determine the coproduct. -/
theorem algHom_eq_drinfeldJimboComul
    (φ : UhB k C t →ₐ[k⟦X⟧] Hadic.completedTensor k (UhB k C t) (UhB k C t))
    (hE : ∀ i, φ (E k C t i) =
      Hadic.tmul k (E k C t i) (K k C t i : UhB k C t) + Hadic.tmul k 1 (E k C t i))
    (hF : ∀ i, φ (F k C t i) = Hadic.tmul k (F k C t i) 1 +
      Hadic.tmul k (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) (F k C t i))
    (hH : ∀ i, φ (H k C t i) = Hadic.tmul k (H k C t i) 1 + Hadic.tmul k 1 (H k C t i)) :
    φ = drinfeldJimboComul k C t :=
  hom_ext (fun i => by rw [hE, drinfeldJimboComul_E_eq]) (fun i => by rw [hF, drinfeldJimboComul_F_eq])
    fun i => by rw [hH, drinfeldJimboComul_H_eq]

/-- In the tensor square of a vector representation, on `v₀ ⊗ v₁ ↦ v₀ ⊗ v₀` the coefficient of
`Δ(E)` is `1` and on `v₁ ⊗ v₀ ↦ v₀ ⊗ v₀` it is `q_i`: the factor `K_i` stands to the right of
`E_i`. -/
theorem map_drinfeldJimboComul_E_vector (i : I)
    (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (Φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧)
    (hE : ρ (E k C t i) = !![0, 1; 0, 0]) (hH : ρ (H k C t i) = !![1, 0; 0, -1])
    (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b) :
    Φ (drinfeldJimboComul k C t (E k C t i)) (0, 0) (1, 0) = ((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) ∧
      Φ (drinfeldJimboComul k C t (E k C t i)) (0, 0) (0, 1) = 1 := by
  rw [drinfeldJimboComul_E_eq, map_add, hΦ, hΦ, hE, map_one, map_K_of_map_H k C t ρ i hH]
  constructor <;> simp [Matrix.add_apply]

open Polynomial in
/-- **Drinfeld's symmetric form.**  There are square roots `a` of `K_i` and `b` of `K_i⁻¹`,
inverse to each other, with `Δ X = X ⊗̂ a + b ⊗̂ X` for `X = E_i b` and for `X = a F_i`. -/
theorem exists_drinfeldJimboComul_symmetric (i : I) :
    ∃ a b : UhB k C t, a * a = K k C t i ∧ a * b = 1 ∧ b * a = 1 ∧
      drinfeldJimboComul k C t (E k C t i * b) =
        Hadic.tmul k (E k C t i * b) a + Hadic.tmul k b (E k C t i * b) ∧
      drinfeldJimboComul k C t (a * F k C t i) =
        Hadic.tmul k (a * F k C t i) a + Hadic.tmul k b (a * F k C t i) := by
  obtain ⟨s, hs⟩ : ∃ s : k⟦X⟧, s = PowerSeries.C (algebraMap ℚ k (1 / 2)) * (C.d i • t) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : UhB k C t,
      a = cartanEval k (H k C t i) ((PowerSeries.exp k[X]).subst (cartanArg k s)) := ⟨_, rfl⟩
  have hΔ : drinfeldJimboComul k C t a = Hadic.tmul k a a := by
    rw [drinfeldJimboComul_eq, AlgHom.comp_apply, ha, comul_cartanEval_exp,
      Hadic.completedTensorComm_tmul]
  have haa : a * a = K k C t i := by
    rw [ha, ← map_mul, K_eq_cartanEval]
    congr 1
    have e : cartanArg k s = PowerSeries.C (algebraMap ℚ k[X] (1 / 2)) *
        cartanArg k (C.d i • t) := by
      rw [hs, cartanArg, cartanArg, map_mul, PowerSeries.map_C,
        IsScalarTower.algebraMap_apply ℚ k k[X], Polynomial.algebraMap_eq]
      ring
    rw [e, ← exp_subst_add_mul _ _ (constantCoeff_cartanArg k _), ← map_add, add_halves, map_one,
      map_one, one_mul]
  obtain ⟨b, hab, hba⟩ : ∃ b, a * b = 1 ∧ b * a = 1 := by
    refine ⟨_, by rw [ha]; exact cartanEval_exp_mul_neg s _, ?_⟩
    rw [ha, ← map_mul, mul_comm, map_mul]
    exact cartanEval_exp_mul_neg s _
  have hK : (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) = b * b := by
    have h : b * b * (K k C t i : UhB k C t) = 1 := by
      rw [← haa, mul_assoc, ← mul_assoc b a a, hba, one_mul, hba]
    exact (left_inv_eq_right_inv h (Units.mul_inv _)).symm
  have hb : drinfeldJimboComul k C t b = Hadic.tmul k b b := by
    refine left_inv_eq_right_inv (by rw [← map_mul, hba, map_one]) ?_
    rw [hΔ, Hadic.tmul_mul_tmul, hab, Hadic.tmul_one_one]
  refine ⟨a, b, haa, hab, hba, ?_, ?_⟩
  · rw [map_mul, drinfeldJimboComul_E_eq, hb, add_mul, Hadic.tmul_mul_tmul, Hadic.tmul_mul_tmul,
      one_mul, ← haa, mul_assoc, hab, mul_one]
  · rw [map_mul, drinfeldJimboComul_F_eq, hΔ, mul_add, Hadic.tmul_mul_tmul, Hadic.tmul_mul_tmul,
      mul_one, hK, ← mul_assoc, hab, one_mul]

end Coproduct

section Word

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧)

/-- Along the empty word the product is the Cartan part. -/
theorem multiplicativeRMatrix_nil (hC : C.IsFiniteType) :
    multiplicativeRMatrix k C t hC [] =
      ((diagonalPart k C t hC : (Hadic.completedTensor k (UhB k C t) (UhB k C t))ˣ) :
        Hadic.completedTensor k (UhB k C t) (UhB k C t)) := by
  simp [multiplicativeRMatrix]

/-- Along one letter the product is `D · exp_{q_i} ((q_i - q_i⁻¹) E_i ⊗̂ F_i)`. -/
theorem multiplicativeRMatrix_singleton (hC : C.IsFiniteType) (i : I) :
    multiplicativeRMatrix k C t hC [i] =
      ((diagonalPart k C t hC : (Hadic.completedTensor k (UhB k C t) (UhB k C t))ˣ) :
        Hadic.completedTensor k (UhB k C t) (UhB k C t)) *
        Hadic.qExp k (((q k t ^ C.d i) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
          ((((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
            Hadic.tmul k (E k C t i) (F k C t i)) := by
  have hE : posRootVector k C t [i] ⟨0, Nat.succ_pos _⟩ = E k C t i :=
    rootVectorE_cons_zero _ _ _ _ _ _ i []
  have hF : negRootVector k C t [i] ⟨0, Nat.succ_pos _⟩ = F k C t i :=
    rootVectorF_cons_zero _ _ _ _ _ _ i []
  rw [← hE, ← hF]
  simp [multiplicativeRMatrix]

/-- **Link with the element of Habiro and Lê.**  Along every word the product is the flip of
`D Θ⁻¹`, the element `rMatrixOp` formed for the opposite coproduct. -/
theorem multiplicativeRMatrix_eq_comm_rMatrixOp (hC : C.IsFiniteType) (w : List I) :
    multiplicativeRMatrix k C t hC w =
      Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (rMatrixOp k C t hC w) := by
  have hD : ((diagonalPart k C t hC : (Hadic.completedTensor k (UhB k C t) (UhB k C t))ˣ) :
      Hadic.completedTensor k (UhB k C t) (UhB k C t)) = rMatrix.cartan k C t t := rfl
  rw [rMatrixOp, map_mul, inverse_quasiRMatrixOp, completedTensorComm_map_quasi, hD,
    completedTensorComm_cartan, multiplicativeRMatrix, hD, map_list_prod, List.map_ofFn]
  congr 2
  refine congrArg List.ofFn (funext fun r => ?_)
  rw [Function.comp_apply, Hadic.map_qExp k _ _ (isUnit_prod_sum_range_q_pow k t _)
    (exists_q_pow_sub_inv_smul_eq k t _ _), map_smul, Hadic.completedTensorComm_tmul]

end Word

section Longest

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [Field k] [CharZero k]
  (C : CartanDatum I) (t : k⟦X⟧)

/-- Along a reduced word of the longest element the product intertwines `drinfeldJimboComul` with its
opposite and is invertible. -/
theorem multiplicativeRMatrix_mul_drinfeldJimboComul (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0)
    {w : List I} (hw : C.IsLongestWord w) :
    IsUnit (multiplicativeRMatrix k C t hC w) ∧
      ∀ x, multiplicativeRMatrix k C t hC w * drinfeldJimboComul k C t x =
        Hadic.completedTensorComm k _ _ (drinfeldJimboComul k C t x) * multiplicativeRMatrix k C t hC w := by
  have h := isUniversalRMatrix_rMatrixOp k C t hC ht hw
  rw [multiplicativeRMatrix_eq_comm_rMatrixOp]
  refine ⟨h.isUnit.map _, fun x => ?_⟩
  have hx := congrArg (Hadic.completedTensorComm k (UhB k C t) (UhB k C t)) (h.mul_comul x)
  rw [map_mul, map_mul] at hx
  simpa [drinfeldJimboComul_eq] using hx

end Longest

section RankOne

variable {I : Type*} [Fintype I] [DecidableEq I] [Subsingleton I]
  (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)

/-- In rank one, with symmetrizer `d`, the Cartan part is `exp (t h (d / 2) • H ⊗̂ H)`: the
factor `(B⁻¹) = d / 2` of the formula with `B = 2 / d`. -/
theorem coe_diagonalPart_eq_exp (hC : C.IsFiniteType) (i : I) :
    ((diagonalPart k C t hC : (Hadic.completedTensor k (UhB k C t) (UhB k C t))ˣ) :
        Hadic.completedTensor k (UhB k C t) (UhB k C t)) =
      Hadic.exp k ((X * t : k⟦X⟧) • ((PowerSeries.C (algebraMap ℚ k (C.d i / 2)) : k⟦X⟧) •
        Hadic.tmul k (H k C t i) (H k C t i))) := by
  show Hadic.exp k _ = _
  rw [Fintype.sum_subsingleton _ i, Fintype.sum_subsingleton _ i]
  have hd : (C.d i : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos i).ne'
  have h : (C.d i : ℚ) * rMatrix.invPairing C i i * C.d i = C.d i / 2 := by
    rw [rMatrix.invPairing, Matrix.inv_subsingleton, Matrix.diagonal_apply_eq,
      Ring.inverse_eq_inv', Matrix.of_apply, CartanDatum.pairing, C.cartan_diag]
    push_cast
    field_simp
  rw [h]

/-- **The R-matrix in the vector representation of rank one**: it is
`diag (u, u⁻¹, u⁻¹, u) (1 + (q_i - q_i⁻¹) E ⊗ F)` with `u = e^{t h d / 2}`. -/
theorem map_multiplicativeRMatrix_vector (hC : C.IsFiniteType) (i : I)
    (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (Φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧)
    (hE : ρ (E k C t i) = !![0, 1; 0, 0]) (hF : ρ (F k C t i) = !![0, 0; 1, 0])
    (hH : ρ (H k C t i) = !![1, 0; 0, -1]) (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b) :
    Φ (multiplicativeRMatrix k C t hC [i]) =
      (Matrix.diagonal fun ab : Fin 2 × Fin 2 =>
          ((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2)) *
            (![1, -1] ab.1 * ![1, -1] ab.2)) : k⟦X⟧ˣ) : k⟦X⟧)) *
        (1 + (((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
          ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
            (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧))) := by
  rw [multiplicativeRMatrix_singleton, map_mul, coe_diagonalPart_eq_exp k C t hC i,
    map_exp_smul_tmul_H_H ρ Φ hΦ i hH,
    map_qExp_smul_tmul_E_F ρ Φ hΦ i hE hF _ (exists_q_pow_sub_inv_eq k t (C.d i))]

/-- Such `ρ` and `Φ` exist, and there the entry of the R-matrix that carries `E ⊗ F` is
`e^{-t h d / 2} (q_i - q_i⁻¹)`, and the opposite entry is `0`. -/
theorem exists_map_multiplicativeRMatrix_vector (hC : C.IsFiniteType) (i : I) :
    ∃ (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
      (Φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
        Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧),
      ρ (E k C t i) = !![0, 1; 0, 0] ∧ ρ (F k C t i) = !![0, 0; 1, 0] ∧
      ρ (H k C t i) = !![1, 0; 0, -1] ∧ (∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b) ∧
      Φ (multiplicativeRMatrix k C t hC [i]) (0, 1) (1, 0) =
        ((q k (-(t * PowerSeries.C (algebraMap ℚ k (C.d i / 2)))) : k⟦X⟧ˣ) : k⟦X⟧) *
          (((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ∧
      Φ (multiplicativeRMatrix k C t hC [i]) (1, 0) (0, 1) = 0 := by
  refine ⟨rankOneRep k C t, Hadic.tensorRep k (rankOneRep k C t) (rankOneRep k C t),
    rankOneRep_E k C t i, rankOneRep_F k C t i, rankOneRep_H k C t i,
    Hadic.tensorRep_tmul k _ _, ?_, ?_⟩ <;>
  · rw [map_multiplicativeRMatrix_vector k C t hC i _ _ (rankOneRep_E k C t i)
      (rankOneRep_F k C t i) (rankOneRep_H k C t i) (Hadic.tensorRep_tmul k _ _),
      Matrix.diagonal_mul]
    simp 

end RankOne

section Form

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧)

/-- The Cartan part has Drinfeld's form. -/
theorem hasDrinfeldForm_nil (hC : C.IsFiniteType) :
    HasDrinfeldForm k C t hC (multiplicativeRMatrix k C t hC []) :=
  ⟨1, by rw [sub_self]; exact zero_mem _, by rw [multiplicativeRMatrix_nil, mul_one]⟩

/-- The product along one letter has Drinfeld's form. -/
theorem hasDrinfeldForm_singleton (hC : C.IsFiniteType) (i : I) :
    HasDrinfeldForm k C t hC (multiplicativeRMatrix k C t hC [i]) := by
  refine ⟨_, fun n => ?_, multiplicativeRMatrix_singleton k C t hC i⟩
  obtain ⟨S, hS⟩ := Hadic.hasSum_qExp k (A := Hadic.completedTensor k (UhB k C t) (UhB k C t))
    (((q k t ^ C.d i) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
    (exists_q_pow_sub_inv_smul_eq k t (C.d i) (Hadic.tmul k (E k C t i) (F k C t i))) n
  obtain ⟨y, hy⟩ := hS (insert 0 S) (Finset.subset_insert 0 S)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_insert_self 0 S)] at hy
  refine ⟨∑ m ∈ (insert 0 S).erase 0, Hadic.qExpTerm k
    (((q k t ^ C.d i) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
    ((((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
      Hadic.tmul k (E k C t i) (F k C t i)) m, sum_mem fun m hm => ?_, y, (Eq.trans ?_ hy)⟩
  · obtain ⟨u, hu⟩ := isUnit_prod_sum_range_q_pow k t (C.d i) m
    rw [Hadic.qExpTerm, smul_pow, ← hu,
      show (algebraMap k⟦X⟧ (Hadic.completedTensor k (UhB k C t) (UhB k C t))) (u : k⟦X⟧) =
        ((Units.map (algebraMap k⟦X⟧ _).toMonoidHom u : (Hadic.completedTensor k (UhB k C t)
          (UhB k C t))ˣ) : Hadic.completedTensor k (UhB k C t) (UhB k C t)) from rfl,
      Ring.inverse_unit, ← map_inv]
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
    have hp : ∀ m : ℕ, Hadic.tmul k (E k C t i) (F k C t i) ^ m =
        Hadic.tmul k (E k C t i ^ m) (F k C t i ^ m) := fun m => by
      induction m with
      | zero => simp only [pow_zero]; exact (map_one _).symm
      | succ m ih => rw [pow_succ, pow_succ, pow_succ, ih, Hadic.tmul_mul_tmul]
    rw [← Algebra.smul_def, smul_smul, hp]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨List.replicate m i, List.replicate m i, by simpa using Finset.ne_of_mem_erase hm,
        List.Perm.refl _, by simp⟩)
  · have h0 : Hadic.qExpTerm k (((q k t ^ C.d i) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
        ((((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
          Hadic.tmul k (E k C t i) (F k C t i)) 0 = 1 := by
      simp [Hadic.qExpTerm]
    rw [h0]
    abel

/-- **The leading term is `1 ⊗̂ 1`.**  The counit on both factors sends an element of Drinfeld's
form to `1`. -/
theorem counit_counitLeft_of_hasDrinfeldForm (hC : C.IsFiniteType)
    {R : Hadic.completedTensor k (UhB k C t) (UhB k C t)} (hR : HasDrinfeldForm k C t hC R) :
    counit k C t (counitLeft k C t R) = 1 := by
  obtain ⟨Θ, hΘ, rfl⟩ := hR
  have hD : ((counit k C t).comp (counitLeft k C t))
      (↑(diagonalPart k C t hC) : Hadic.completedTensor k (UhB k C t) (UhB k C t)) = 1 := by
    show ((counit k C t).comp (counitLeft k C t)) (Hadic.exp k _) = 1
    rw [Hadic.map_exp_mul_smul, map_sum]
    simp [AlgHom.comp_apply, counitLeft_tmul, counit_H, Hadic.exp_zero]
  have hspan : ∀ x ∈ Submodule.span k⟦X⟧ {x | ∃ v w : List I, v ≠ [] ∧ v.Perm w ∧
      x = Hadic.tmul k (v.map (E k C t)).prod (w.map (F k C t)).prod},
      ((counit k C t).comp (counitLeft k C t)) x = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨_ | ⟨j, v⟩, w, hv, -, rfl⟩ := hx
      · exact absurd rfl hv
      · rw [AlgHom.comp_apply, counitLeft_tmul, List.map_cons, List.prod_cons, map_mul, counit_E,
          zero_mul, zero_smul, map_zero]
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [map_smul, hx, smul_zero]
  have hΘ1 : ((counit k C t).comp (counitLeft k C t)) (Θ - 1) = 0 := by
    ext m
    rw [map_zero]
    obtain ⟨u, hu, y, hy⟩ := hΘ (m + 1)
    rw [sub_eq_iff_eq_add.mp hy, map_add, map_smul, hspan u hu, add_zero, smul_eq_mul]
    exact X_pow_dvd_iff.mp (dvd_mul_right _ _) m (Nat.lt_succ_self m)
  rw [map_sub, map_one, sub_eq_zero] at hΘ1
  rw [map_mul, map_mul]
  rw [AlgHom.comp_apply] at hD hΘ1
  rw [hD, hΘ1, mul_one]

/-- A multiple of the Cartan part has Drinfeld's form exactly when the multiple is `1`. -/
theorem hasDrinfeldForm_smul_diagonalPart_iff (hC : C.IsFiniteType) (c : k⟦X⟧) :
    HasDrinfeldForm k C t hC
      (c • ((diagonalPart k C t hC : (Hadic.completedTensor k (UhB k C t) (UhB k C t))ˣ) :
        Hadic.completedTensor k (UhB k C t) (UhB k C t))) ↔ c = 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : HasDrinfeldForm k C t hC
        ((diagonalPart k C t hC : (Hadic.completedTensor k (UhB k C t) (UhB k C t))ˣ) :
          Hadic.completedTensor k (UhB k C t) (UhB k C t)) :=
      ⟨1, by rw [sub_self]; exact zero_mem _, (mul_one _).symm⟩
    have h2 := counit_counitLeft_of_hasDrinfeldForm k C t hC h
    rwa [map_smul, map_smul, counit_counitLeft_of_hasDrinfeldForm k C t hC h1, smul_eq_mul,
      mul_one] at h2
  · exact ⟨1, by rw [sub_self]; exact zero_mem _, by rw [h, one_smul, mul_one]⟩

/-- Over a non-trivial ring `0` has not Drinfeld's form. -/
theorem not_hasDrinfeldForm_zero [Nontrivial k] (hC : C.IsFiniteType) :
    ¬ HasDrinfeldForm k C t hC 0 := fun h => by
  have h2 := counit_counitLeft_of_hasDrinfeldForm k C t hC h
  rw [map_zero, map_zero] at h2
  exact zero_ne_one h2

end Form

section Functional

variable {I : Type*} [Subsingleton I]
  (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)

/-- In the tensor square of the vector representation, the series of Drinfeld's form have equal
entries at the places `((0,0),(0,0))` and `((0,1),(0,1))` and the entry `0` at `((1,0),(0,1))`. -/
theorem eq_of_mem_closure (i : I) {Θ : Hadic.completedTensor k (UhB k C t) (UhB k C t)}
    (hΘ : Θ ∈ Hadic.closure k (Submodule.span k⟦X⟧
      {x | ∃ v w : List I, x = Hadic.tmul k (v.map (E k C t)).prod (w.map (F k C t)).prod}))
    (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (Φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧)
    (hE : ρ (E k C t i) = !![0, 1; 0, 0]) (hF : ρ (F k C t i) = !![0, 0; 1, 0])
    (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b) :
    Φ Θ (0, 0) (0, 0) = Φ Θ (0, 1) (0, 1) ∧ Φ Θ (1, 0) (0, 1) = 0 := by
  have hword : ∀ (M : Matrix (Fin 2) (Fin 2) k⟦X⟧) (g : I → UhB k C t), ρ (g i) = M →
      ∀ v : List I, ρ (v.map g).prod = M ^ v.length := by
    intro M g hg v
    induction v with
    | nil => simp
    | cons j v ih =>
      rw [List.map_cons, List.prod_cons, map_mul, ih, Subsingleton.elim j i, hg,
        List.length_cons, pow_succ']
  have hspan : ∀ x ∈ Submodule.span k⟦X⟧
      {x | ∃ v w : List I, x = Hadic.tmul k (v.map (E k C t)).prod (w.map (F k C t)).prod},
      Φ x (0, 0) (0, 0) = Φ x (0, 1) (0, 1) ∧ Φ x (1, 0) (0, 1) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, w, rfl⟩ := hx
      rw [hΦ, hword _ _ hE v, hword _ _ hF w]
      rcases v.length with _ | _ | a <;> rcases w.length with _ | _ | b <;>
        simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
    | zero => simp
    | add x y _ _ hx hy => simp [hx.1, hx.2, hy.1, hy.2]
    | smul c x _ hx => simp [hx.1, hx.2]
  have key : ∀ z : k⟦X⟧, (∀ n : ℕ, (X : k⟦X⟧) ^ n ∣ z) → z = 0 := by
    intro z hz
    ext m
    rw [map_zero]
    exact (X_pow_dvd_iff.mp (hz (m + 1))) m (Nat.lt_succ_self m)
  refine ⟨sub_eq_zero.mp (key _ fun n => ?_), key _ fun n => ?_⟩ <;>
  obtain ⟨w, hw, y, hy⟩ := hΘ n <;> obtain ⟨h1, h2⟩ := hspan w hw <;>
  rw [show Φ Θ = Φ w + (X ^ n : k⟦X⟧) • Φ y by rw [← map_smul, ← hy, map_sub, add_sub_cancel]] <;>
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h1, h2]
  · exact ⟨Φ y (0, 0) (0, 0) - Φ y (0, 1) (0, 1), by ring⟩
  · exact ⟨Φ y (1, 0) (0, 1), by ring⟩

end Functional

section NonExample

/-- The Cartan datum of `𝔰𝔩₂`. -/
def sl2Datum : CartanDatum Unit where
  cartan := fun _ _ => 2
  d := fun _ => 1
  cartan_diag := fun _ => rfl
  cartan_nonpos := fun i j h => absurd (Subsingleton.elim i j) h
  d_pos := fun _ => Nat.one_pos
  symm := fun _ _ => rfl

/-- The Cartan datum of `𝔰𝔩₂` is of finite type. -/
theorem isFiniteType_sl2Datum : sl2Datum.IsFiniteType :=
  CartanDatum.IsLongestWord.isFiniteType sl2Datum (sl2Datum.isLongestWord_singleton ())

/-- The coproduct `drinfeldJimboComul` of `U_h(𝔰𝔩₂)` at `q = e^h` is not `comul`. -/
theorem drinfeldJimboComul_ne_comul : drinfeldJimboComul ℚ sl2Datum 1 ≠ comul ℚ sl2Datum 1 := by
  intro h
  have h1 := (map_drinfeldJimboComul_E_vector ℚ sl2Datum 1 () (rankOneRep ℚ sl2Datum 1)
    (Hadic.tensorRep ℚ (rankOneRep ℚ sl2Datum 1) (rankOneRep ℚ sl2Datum 1))
    (rankOneRep_E ℚ _ 1 ()) (rankOneRep_H ℚ _ 1 ()) (Hadic.tensorRep_tmul ℚ _ _)).1
  rw [h, comul_E, map_add, Hadic.tensorRep_tmul, Hadic.tensorRep_tmul, map_one, rankOneRep_E,
    map_K_of_map_H ℚ sl2Datum 1 _ () (rankOneRep_H ℚ _ 1 ())] at h1
  have h2 := congrArg (coeff 1) h1
  simp [Matrix.add_apply, sl2Datum, q_coeff_one] at h2

/-- Drinfeld's form fails for the flipped element, which is a universal R-matrix for the other
coproduct, and for the inverse of the Cartan part. -/
theorem not_hasDrinfeldForm :
    ¬ HasDrinfeldForm ℚ sl2Datum 1 isFiniteType_sl2Datum
        (Hadic.completedTensorComm ℚ _ _
          (multiplicativeRMatrix ℚ sl2Datum 1 isFiniteType_sl2Datum [()])) ∧
      ¬ HasDrinfeldForm ℚ sl2Datum 1 isFiniteType_sl2Datum
        (↑(diagonalPart ℚ sl2Datum 1 isFiniteType_sl2Datum)⁻¹) ∧
      ¬ HasDrinfeldForm ℚ sl2Datum 1 isFiniteType_sl2Datum 1 := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = rankOneRep ℚ sl2Datum 1 := ⟨_, rfl⟩
  obtain ⟨Φ, hΦ'⟩ : ∃ Φ, Φ = Hadic.tensorRep ℚ ρ ρ := ⟨_, rfl⟩
  have hΦ : ∀ a b, Φ (Hadic.tmul ℚ a b) = ρ a ⊗ₖ ρ b := hΦ' ▸ Hadic.tensorRep_tmul ℚ _ _
  have hE : ρ (E ℚ sl2Datum 1 ()) = !![0, 1; 0, 0] := hρ ▸ rankOneRep_E ℚ _ 1 ()
  have hF : ρ (F ℚ sl2Datum 1 ()) = !![0, 0; 1, 0] := hρ ▸ rankOneRep_F ℚ _ 1 ()
  have hH : ρ (H ℚ sl2Datum 1 ()) = !![1, 0; 0, -1] := hρ ▸ rankOneRep_H ℚ _ 1 ()
  have c0 : ∀ a : ℚ⟦X⟧, constantCoeff ((q ℚ a : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = 1 := fun a => by
    rw [← coeff_zero_eq_constantCoeff_apply, q_coeff_zero]
  set D : Hadic.completedTensor ℚ (UhB ℚ sl2Datum 1) (UhB ℚ sl2Datum 1) :=
    ↑(diagonalPart ℚ sl2Datum 1 isFiniteType_sl2Datum) with hD'
  obtain ⟨g, hg⟩ : ∃ g : Fin 2 × Fin 2 → ℚ⟦X⟧, Φ D = Matrix.diagonal g ∧
      constantCoeff (g (0, 0)) = 1 ∧ constantCoeff (g (0, 1)) = 1 ∧
      constantCoeff (g (1, 0)) = 1 ∧
      coeff 1 (g (0, 0)) = 1 / 2 ∧ coeff 1 (g (0, 1)) = -(1 / 2) := by
    refine ⟨_, by rw [hD', coe_diagonalPart_eq_exp ℚ sl2Datum 1 isFiniteType_sl2Datum (),
      map_exp_smul_tmul_H_H ρ Φ hΦ () hH], c0 _, c0 _, c0 _, ?_, ?_⟩ <;>
    simp [q_coeff_one, sl2Datum]
  obtain ⟨hgD, g00, g01, g10, d00, d01⟩ := hg
  have m1 : ∀ a b : ℚ⟦X⟧,
      coeff 1 (a * b) = constantCoeff a * coeff 1 b + coeff 1 a * constantCoeff b := fun a b => by
    simp [coeff_mul, Finset.Nat.antidiagonal_succ]
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨Θ, hΘ, h⟩ <;>
    obtain ⟨h1, h2⟩ := eq_of_mem_closure ℚ sl2Datum 1 ()
      (mem_closure_span_tmul_prod_of_sub_one ℚ sl2Datum 1 hΘ) ρ Φ hE hF hΦ <;>
    rw [← hD'] at h <;> apply_fun Φ at h <;> rw [map_mul, hgD] at h
  · obtain ⟨c, hc, hc1⟩ : ∃ c : ℚ⟦X⟧, (∃ c', c = X * c') ∧ Φ (Hadic.completedTensorComm ℚ _ _
        (multiplicativeRMatrix ℚ sl2Datum 1 isFiniteType_sl2Datum [()])) =
          Matrix.diagonal g * (1 + c • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧) ⊗ₖ
            (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧))) ∧ coeff 1 c = 2 := by
      refine ⟨_, exists_q_pow_sub_inv_eq ℚ 1 (sl2Datum.d ()), ?_, ?_⟩
      · have hN : ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧) ⊗ₖ
            (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧)) ^ 2 = 0 := by
          rw [sq, ← Matrix.mul_kronecker_mul]
          have h0 : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧) * !![0, 1; 0, 0] = 0 := by
            ext a b
            fin_cases a <;> fin_cases b <;> simp
          rw [h0, Matrix.kronecker_zero]
        rw [multiplicativeRMatrix_singleton, map_mul, map_mul,
          show ((diagonalPart ℚ sl2Datum 1 isFiniteType_sl2Datum :
            (Hadic.completedTensor ℚ (UhB ℚ sl2Datum 1) (UhB ℚ sl2Datum 1))ˣ) :
            Hadic.completedTensor ℚ (UhB ℚ sl2Datum 1) (UhB ℚ sl2Datum 1)) =
              rMatrix.cartan ℚ sl2Datum 1 1 from rfl, completedTensorComm_cartan,
          show rMatrix.cartan ℚ sl2Datum 1 1 = D from rfl, hgD,
          Hadic.map_qExp ℚ _ _ (isUnit_prod_sum_range_q_pow ℚ 1 _)
            (exists_q_pow_sub_inv_smul_eq ℚ 1 _ _), map_smul, Hadic.completedTensorComm_tmul,
          Hadic.map_qExp_of_sq_eq_zero ℚ Φ _ (exists_q_pow_sub_inv_smul_eq ℚ 1 _ _)
            (by rw [map_smul, hΦ, hE, hF, smul_pow, hN, smul_zero]),
          map_smul, hΦ, hE, hF]
      · simp [sl2Datum, ← q_neg_eq, q_coeff_one]
        norm_num
    have h3 := congrArg (coeff 1) (congrFun (congrFun (hc1.1.symm.trans h) (1, 0)) (0, 1))
    rw [Matrix.diagonal_mul, Matrix.diagonal_mul, h2, mul_zero] at h3
    obtain ⟨c', rfl⟩ := hc
    simp [coeff_mul, Finset.Nat.antidiagonal_succ, g10] at h3
    simp [coeff_mul, Finset.Nat.antidiagonal_succ] at hc1
    linarith [hc1.2]
  · have h3 := congrArg (Φ D * ·) h
    simp only [← map_mul, hD', Units.mul_inv, map_one] at h3
    rw [← hD', hgD, ← mul_assoc, Matrix.diagonal_mul_diagonal] at h3
    have e1 := congrFun (congrFun h3 (0, 0)) (0, 0)
    have e2 := congrFun (congrFun h3 (0, 1)) (0, 1)
    rw [Matrix.diagonal_mul, Matrix.one_apply_eq] at e1 e2
    rw [h1] at e1
    have h4 := congrArg (coeff 1) (e1.symm.trans e2)
    have h5 := congrArg constantCoeff e2
    simp only [map_mul, map_one, g01, one_mul] at h5
    simp only [m1, map_mul, ← h5, g00, g01, d00, d01] at h4
    linarith
  · rw [map_one] at h
    have e1 := congrFun (congrFun h (0, 0)) (0, 0)
    have e2 := congrFun (congrFun h (0, 1)) (0, 1)
    rw [Matrix.diagonal_mul, Matrix.one_apply_eq] at e1 e2
    rw [h1] at e1
    have h4 := congrArg (coeff 1) (e1.symm.trans e2)
    have h5 := congrArg constantCoeff e2
    simp only [map_mul, map_one, g01, one_mul] at h5
    simp only [m1, ← h5, g00, g01, d00, d01] at h4
    linarith

end NonExample

section Numeric


variable (C : CartanDatum Unit)
  (ρ : UhB ℚ C 1 →ₐ[ℚ⟦X⟧] Matrix (Fin 2) (Fin 2) ℚ⟦X⟧)
  (Φ : Hadic.completedTensor ℚ (UhB ℚ C 1) (UhB ℚ C 1) →ₐ[ℚ⟦X⟧]
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ⟦X⟧)

/-- In rank one over `ℚ` at `q = e^h`: the coefficient of `h` in the two entries that tell
`Δ(E) = E ⊗̂ K + 1 ⊗̂ E` from the opposite coproduct is `d` and `0`. -/
theorem coeff_one_map_drinfeldJimboComul_E (hE : ρ (E ℚ C 1 ()) = !![0, 1; 0, 0])
    (hH : ρ (H ℚ C 1 ()) = !![1, 0; 0, -1]) (hΦ : ∀ a b, Φ (Hadic.tmul ℚ a b) = ρ a ⊗ₖ ρ b) :
    coeff 1 (Φ (drinfeldJimboComul ℚ C 1 (E ℚ C 1 ())) (0, 0) (1, 0)) = C.d () ∧
      coeff 1 (Φ (drinfeldJimboComul ℚ C 1 (E ℚ C 1 ())) (0, 0) (0, 1)) = 0 := by
  obtain ⟨h1, h2⟩ := map_drinfeldJimboComul_E_vector ℚ C 1 () ρ Φ hE hH hΦ
  rw [h1, h2]
  refine ⟨?_, by simp⟩
  rw [← q_nsmul_eq, q_coeff_one]
  simp

/-- In rank one over `ℚ` at `q = e^h`, along one letter: the first diagonal entry of the R-matrix
has the coefficient `d / 2` of `h` and the entry of `E ⊗ F` the coefficient `2 d`. -/
theorem coeff_one_map_multiplicativeRMatrix (hC : C.IsFiniteType)
    (hE : ρ (E ℚ C 1 ()) = !![0, 1; 0, 0]) (hF : ρ (F ℚ C 1 ()) = !![0, 0; 1, 0])
    (hH : ρ (H ℚ C 1 ()) = !![1, 0; 0, -1]) (hΦ : ∀ a b, Φ (Hadic.tmul ℚ a b) = ρ a ⊗ₖ ρ b) :
    coeff 1 (Φ (multiplicativeRMatrix ℚ C 1 hC [()]) (0, 0) (0, 0)) = (C.d () : ℚ) / 2 ∧
      coeff 1 (Φ (multiplicativeRMatrix ℚ C 1 hC [()]) (0, 1) (1, 0)) = 2 * C.d () := by
  rw [map_multiplicativeRMatrix_vector ℚ C 1 hC () ρ Φ hE hF hH hΦ, Matrix.diagonal_mul,
    Matrix.diagonal_mul]
  constructor
  · simp [q_coeff_one]
  · simp [coeff_mul, Finset.Nat.antidiagonal_succ, q_coeff_one, ← q_nsmul_eq, ← q_neg_eq, constantCoeff_q]
    ring

/-- **The order of the factors.**  In rank one over `ℚ` at `q = e^h`, along the word `[i, i]`,
which is not reduced: the diagonal entry at (highest) ⊗ (lowest) exceeds the one at
(lowest) ⊗ (highest) by `4 d²` in the coefficient of `h²`; the product from the last position to
the first exchanges the two entries. -/
theorem coeff_two_map_pair_self (hC : C.IsFiniteType)
    (hE : ρ (E ℚ C 1 ()) = !![0, 1; 0, 0]) (hF : ρ (F ℚ C 1 ()) = !![0, 0; 1, 0])
    (hH : ρ (H ℚ C 1 ()) = !![1, 0; 0, -1]) (hΦ : ∀ a b, Φ (Hadic.tmul ℚ a b) = ρ a ⊗ₖ ρ b) :
    coeff 2 (Φ (multiplicativeRMatrix ℚ C 1 hC [(), ()]) (0, 1) (0, 1)) -
      coeff 2 (Φ (multiplicativeRMatrix ℚ C 1 hC [(), ()]) (1, 0) (1, 0)) =
        4 * (C.d () : ℚ) ^ 2 := by
  have hp : posRootVector ℚ C 1 [(), ()] (1 : Fin 2) =
      -(F ℚ C 1 () * (K ℚ C 1 () : UhB ℚ C 1)) := rootVectorE_pair_self _ _ _ _ _ _ ()
  have hn : negRootVector ℚ C 1 [(), ()] (1 : Fin 2) =
      -((((K ℚ C 1 ())⁻¹ : (UhB ℚ C 1)ˣ) : UhB ℚ C 1) * E ℚ C 1 ()) :=
    rootVectorF_pair_self _ _ _ _ _ _ ()
  have h : multiplicativeRMatrix ℚ C 1 hC [(), ()] =
      multiplicativeRMatrix ℚ C 1 hC [()] *
        Hadic.qExp ℚ (((q ℚ 1 ^ C.d ()) ^ (-2 : ℤ) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧)
          ((((q ℚ 1 ^ C.d () : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) - (((q ℚ 1 ^ C.d ())⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧)) •
            Hadic.tmul ℚ (posRootVector ℚ C 1 [(), ()] (1 : Fin 2))
              (negRootVector ℚ C 1 [(), ()] (1 : Fin 2))) := by
    rw [multiplicativeRMatrix_singleton]
    simp only [multiplicativeRMatrix, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
      List.prod_nil, mul_one, mul_assoc]
    exact congrArg _ (congrArg₂ (· * ·) (by
      simp [posRootVector, negRootVector, rootVectorE, rootVectorF]) rfl)
  obtain ⟨c', hc'⟩ := exists_q_pow_sub_inv_eq ℚ (1 : ℚ⟦X⟧) (C.d ())
  have hK : ∀ x y : ℚ⟦X⟧, x * y = 1 →
      (-((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧) * !![x, 0; 0, y])) ⊗ₖ
        (-(!![y, 0; 0, x] * (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧))) =
      (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧) ⊗ₖ
        (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧) := fun x y hxy => by
    ext ⟨a1, a2⟩ ⟨b1, b2⟩
    fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> simp [hxy]
  have hsq : ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧) ⊗ₖ
      (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧)) ^ 2 = 0 := by
    ext ⟨a1, a2⟩ ⟨b1, b2⟩
    fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
      simp [sq, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [h, hp, hn, map_mul, map_multiplicativeRMatrix_vector ℚ C 1 hC () ρ Φ hE hF hH hΦ, hc',
    Hadic.map_qExp_of_sq_eq_zero ℚ Φ _ ⟨c' • Hadic.tmul ℚ _ _, by rw [mul_smul]⟩
      (by
        rw [map_smul, hΦ, map_neg, map_neg, map_mul, map_mul, hE, hF,
          map_K_of_map_H ℚ C 1 ρ () hH, map_K_inv_of_map_H ℚ C 1 ρ () hH,
          hK _ _ (Units.mul_inv _), smul_pow, hsq, smul_zero]),
    map_smul, hΦ, map_neg, map_neg, map_mul, map_mul, hE, hF, map_K_of_map_H ℚ C 1 ρ () hH,
    map_K_inv_of_map_H ℚ C 1 ρ () hH, hK _ _ (Units.mul_inv _)]
  have h1 := coeff_one_q_pow_sub_inv ℚ (1 : ℚ⟦X⟧) (C.d ())
  rw [hc', coeff_succ_X_mul, map_one, mul_one] at h1
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, pow_two,
    mul_add, coeff_mul, Finset.Nat.antidiagonal_succ, coeff_X, constantCoeff_q] at h1 ⊢
  rw [h1]
  ring

/-- In rank one over `ℚ` at `q = e^h` the product along one letter has Drinfeld's form. -/
theorem hasDrinfeldForm_unit (hC : C.IsFiniteType) :
    HasDrinfeldForm ℚ C 1 hC (multiplicativeRMatrix ℚ C 1 hC [()]) :=
  hasDrinfeldForm_singleton ℚ C 1 hC ()

/-- In rank one over `ℚ` at `q = e^h` the element `1` has not Drinfeld's form. -/
theorem not_hasDrinfeldForm_one (hC : C.IsFiniteType) :
    ¬ HasDrinfeldForm ℚ C 1 hC 1 := by
  rintro ⟨Θ, hΘ, h⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = rankOneRep ℚ C 1 := ⟨_, rfl⟩
  have hE : ρ (E ℚ C 1 ()) = !![0, 1; 0, 0] := hρ ▸ rankOneRep_E ℚ _ 1 ()
  have hF : ρ (F ℚ C 1 ()) = !![0, 0; 1, 0] := hρ ▸ rankOneRep_F ℚ _ 1 ()
  have hH : ρ (H ℚ C 1 ()) = !![1, 0; 0, -1] := hρ ▸ rankOneRep_H ℚ _ 1 ()
  have hΦ := Hadic.tensorRep_tmul ℚ ρ ρ
  obtain ⟨h1, -⟩ := eq_of_mem_closure ℚ C 1 () (mem_closure_span_tmul_prod_of_sub_one ℚ C 1 hΘ) ρ _
    hE hF hΦ
  apply_fun Hadic.tensorRep ℚ ρ ρ at h
  rw [map_one, map_mul, coe_diagonalPart_eq_exp ℚ C 1 hC (),
    map_exp_smul_tmul_H_H ρ _ hΦ () hH] at h
  have e1 := congrFun (congrFun h (0, 0)) (0, 0)
  have e2 := congrFun (congrFun h (0, 1)) (0, 1)
  rw [Matrix.diagonal_mul, Matrix.one_apply_eq] at e1 e2
  rw [h1] at e1
  have h5 := congrArg constantCoeff e2
  have h4 := congrArg (coeff 1) (e1.symm.trans e2)
  simp [constantCoeff_q] at h5
  simp [coeff_mul, Finset.Nat.antidiagonal_succ, q_coeff_one, constantCoeff_q, ← h5] at h4
  have hd : (0 : ℚ) < C.d () := Nat.cast_pos.2 (C.d_pos ())
  linarith

end Numeric

section RankTwo

open CartanDatum

/-- The Cartan datum of `A₂` is of finite type. -/
theorem isFiniteType_typeA2 : (typeA 2).IsFiniteType :=
  IsLongestWord.isFiniteType _ isLongestWord_typeA_two

/-- **Drinfeld's form in rank two.**  The product along the reduced word `[0, 1, 0]` of the
longest element of `A₂` has it. -/
theorem hasDrinfeldForm_typeA_two :
    HasDrinfeldForm ℚ (typeA 2) 1 isFiniteType_typeA2
      (multiplicativeRMatrix ℚ (typeA 2) 1 isFiniteType_typeA2 [0, 1, 0]) :=
  hasDrinfeldForm_multiplicativeRMatrix ℚ _ 1 isFiniteType_typeA2 (by simp)
    isLongestWord_typeA_two.1

/-- The letters of the two factors may come in different orders. -/
theorem hasDrinfeldForm_mixed (hC : (typeA 2).IsFiniteType) :
    HasDrinfeldForm ℚ (typeA 2) 1 hC
      (((diagonalPart ℚ (typeA 2) 1 hC :
          (Hadic.completedTensor ℚ (UhB ℚ (typeA 2) 1) (UhB ℚ (typeA 2) 1))ˣ) :
          Hadic.completedTensor ℚ (UhB ℚ (typeA 2) 1) (UhB ℚ (typeA 2) 1)) *
        (1 + Hadic.tmul ℚ (E ℚ (typeA 2) 1 0 * E ℚ (typeA 2) 1 1)
          (F ℚ (typeA 2) 1 1 * F ℚ (typeA 2) 1 0))) := by
  refine ⟨_, Hadic.mem_closure_of_mem ?_, rfl⟩
  rw [add_sub_cancel_left]
  exact Submodule.subset_span ⟨[0, 1], [1, 0], by simp, List.Perm.swap 1 0 [], by simp⟩

/-- The weights in the two factors must be opposite: `D (1 + E_0 ⊗̂ 1)` has not Drinfeld's
form. -/
theorem not_hasDrinfeldForm_unbalanced (hC : (typeA 2).IsFiniteType) :
    ¬ HasDrinfeldForm ℚ (typeA 2) 1 hC
      (((diagonalPart ℚ (typeA 2) 1 hC :
          (Hadic.completedTensor ℚ (UhB ℚ (typeA 2) 1) (UhB ℚ (typeA 2) 1))ˣ) :
          Hadic.completedTensor ℚ (UhB ℚ (typeA 2) 1) (UhB ℚ (typeA 2) 1)) *
        (1 + Hadic.tmul ℚ (E ℚ (typeA 2) 1 0) (1 : UhB ℚ (typeA 2) 1))) := by
  rintro ⟨Θ, hΘ, h⟩
  rw [(diagonalPart ℚ (typeA 2) 1 hC).isUnit.mul_right_inj] at h
  rw [← h, add_sub_cancel_left] at hΘ
  obtain ⟨Φ, hΦ'⟩ : ∃ Φ, Φ =
      Hadic.tensorRep ℚ (vectorRepA2 ℚ 1) (vectorRepA2 ℚ 1) := ⟨_, rfl⟩
  have hΦ : ∀ a b, Φ (Hadic.tmul ℚ a b) = vectorRepA2 ℚ 1 a ⊗ₖ vectorRepA2 ℚ 1 b :=
    hΦ' ▸ Hadic.tensorRep_tmul ℚ _ _
  -- in the vector representation the products of the `F_i` along non-empty words have no diagonal
  have hlow : ∀ w : List (Fin 2), ∀ a b : Fin 3, a < b ∨ (a = b ∧ w ≠ []) →
      vectorRepA2 ℚ 1 (w.map (F ℚ (typeA 2) 1)).prod a b = 0 := by
    intro w
    induction w with
    | nil => intro a b hab; simp at hab; simp [Matrix.one_apply, hab.ne]
    | cons i w ih =>
      intro a b hab
      rw [List.map_cons, List.prod_cons, map_mul, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun c _ => ?_
      fin_cases i
      · rw [show (F ℚ (typeA 2) 1 ((fun i => i) ⟨0, by omega⟩)) = F ℚ (typeA 2) 1 0 from rfl,
          vectorRepA2_F_zero, Matrix.single_apply]
        split_ifs with hc
        · obtain ⟨rfl, rfl⟩ := hc
          rw [ih 0 b (Or.inl (by fin_cases b <;> simp at hab ⊢)), mul_zero]
        · rw [zero_mul]
      · rw [show (F ℚ (typeA 2) 1 ((fun i => i) ⟨1, by omega⟩)) = F ℚ (typeA 2) 1 1 from rfl,
          vectorRepA2_F_one, Matrix.single_apply]
        split_ifs with hc
        · obtain ⟨rfl, rfl⟩ := hc
          rw [ih 1 b (Or.inl (by fin_cases b <;> simp at hab ⊢)), mul_zero]
        · rw [zero_mul]
  have hspan : ∀ x ∈ Submodule.span ℚ⟦X⟧ {x | ∃ v w : List (Fin 2), v ≠ [] ∧ v.Perm w ∧
      x = Hadic.tmul ℚ (v.map (E ℚ (typeA 2) 1)).prod (w.map (F ℚ (typeA 2) 1)).prod},
      Φ x (0, 0) (1, 0) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, w, hv, hvw, rfl⟩ := hx
      rw [hΦ, Matrix.kronecker_apply,
        hlow w 0 0 (Or.inr ⟨rfl, fun hw => hv (List.perm_nil.mp (hw ▸ hvw))⟩), mul_zero]
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul c x _ hx => simp [hx]
  obtain ⟨u, hu, y, hy⟩ := hΘ 1
  have h1 := congrFun (congrFun (congrArg Φ (sub_eq_iff_eq_add.mp hy)) (0, 0)) (1, 0)
  rw [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, hspan u hu, add_zero, hΦ, map_one,
    Matrix.kronecker_apply, vectorRepA2_E_zero, Matrix.single_apply_same, Matrix.one_apply_eq,
    mul_one] at h1
  have h2 := congrArg constantCoeff h1
  simp at h2

/-- Equal lengths are not enough: `D (1 + E_0 ⊗̂ F_1)` has not Drinfeld's form. -/
theorem not_hasDrinfeldForm_unequal_letters (hC : (typeA 2).IsFiniteType) :
    ¬ HasDrinfeldForm ℚ (typeA 2) 1 hC
      (((diagonalPart ℚ (typeA 2) 1 hC :
          (Hadic.completedTensor ℚ (UhB ℚ (typeA 2) 1) (UhB ℚ (typeA 2) 1))ˣ) :
          Hadic.completedTensor ℚ (UhB ℚ (typeA 2) 1) (UhB ℚ (typeA 2) 1)) *
        (1 + Hadic.tmul ℚ (E ℚ (typeA 2) 1 0) (F ℚ (typeA 2) 1 1))) :=
  not_hasDrinfeldForm_unequal_weights hC

/-- In type `A₂` the element `0` has not Drinfeld's form. -/
theorem not_hasDrinfeldForm_zero_typeA_two (hC : (typeA 2).IsFiniteType) :
    ¬ HasDrinfeldForm ℚ (typeA 2) 1 hC 0 :=
  not_hasDrinfeldForm_zero ℚ _ 1 hC

end RankTwo

section Unique

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [Field k] [CharZero k]
  (C : CartanDatum I)

/-- **The form gives back the product of root vectors.**  A universal R-matrix has Drinfeld's form
if and only if it is the Cartan part times the ordered product of the `q`-exponentials of the root
vectors along a reduced word of the longest element. -/
theorem hasDrinfeldForm_iff_eq_multiplicativeRMatrix (hC : C.IsFiniteType) {w : List I}
    (hw : C.IsLongestWord w) {R : Hadic.completedTensor k (UhB k C 1) (UhB k C 1)}
    (hR : Hadic.IsUniversalRMatrix k (drinfeldJimboComul k C 1) R) :
    HasDrinfeldForm k C 1 hC R ↔ R = multiplicativeRMatrix k C 1 hC w := by
  have ht : constantCoeff (1 : k⟦X⟧) ≠ 0 := by
    rw [map_one]
    exact one_ne_zero
  have hform := hasDrinfeldForm_multiplicativeRMatrix k C 1 hC ht hw.1
  refine ⟨fun hf => ?_, fun e => e ▸ hform⟩
  have huniv : Hadic.IsUniversalRMatrix k (drinfeldJimboComul k C 1)
      (multiplicativeRMatrix k C 1 hC w) := by
    obtain ⟨t, htC⟩ : ∃ t : k⟦X⟧, t = PowerSeries.C 1 := ⟨_, rfl⟩
    have hone : t = 1 := htC.trans (map_one _)
    rw [← hone, drinfeldJimboComul_eq, multiplicativeRMatrix, ← completedTensorComm_rMatrixOp, htC]
    exact isUniversalRMatrix_completedTensorComm_rMatrixOp k C hC (c := 1) isUnit_one hw
  exact eq_of_isUniversalRMatrix_of_hasDrinfeldForm k C 1 hC ht huniv hform hR hf

/-- The product along a reduced word of the longest element is a universal R-matrix. -/
theorem isUniversalRMatrix_multiplicativeRMatrix_of_isLongestWord (hC : C.IsFiniteType) {w : List I}
    (hw : C.IsLongestWord w) :
    Hadic.IsUniversalRMatrix k (drinfeldJimboComul k C 1)
      (multiplicativeRMatrix k C 1 hC w) := by
  obtain ⟨t, htC⟩ : ∃ t : k⟦X⟧, t = PowerSeries.C 1 := ⟨_, rfl⟩
  have hone : t = 1 := htC.trans (map_one _)
  rw [← hone, drinfeldJimboComul_eq, multiplicativeRMatrix, ← completedTensorComm_rMatrixOp, htC]
  exact isUniversalRMatrix_completedTensorComm_rMatrixOp k C hC (c := 1) isUnit_one hw

omit [CharZero k] in
/-- Drinfeld's universal R-matrix is a universal R-matrix with the normalisation of
`HasDrinfeldForm`. -/
theorem isDrinfeldRMatrix_iff [Algebra ℚ k] (t : k⟦X⟧) (hC : C.IsFiniteType)
    (R : Hadic.completedTensor k (UhB k C t) (UhB k C t)) :
    IsDrinfeldRMatrix k C t hC R ↔
      Hadic.IsUniversalRMatrix k (drinfeldJimboComul k C t) R ∧ HasDrinfeldForm k C t hC R :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- **Drinfeld's R-matrix is the product of root vectors.**  It is the Cartan part times the
ordered product of the `q`-exponentials along any reduced word of the longest element. -/
theorem isDrinfeldRMatrix_iff_eq_multiplicativeRMatrix (hC : C.IsFiniteType) {w : List I}
    (hw : C.IsLongestWord w) (R : Hadic.completedTensor k (UhB k C 1) (UhB k C 1)) :
    IsDrinfeldRMatrix k C 1 hC R ↔ R = multiplicativeRMatrix k C 1 hC w := by
  have ht : constantCoeff (1 : k⟦X⟧) ≠ 0 := by
    rw [map_one]
    exact one_ne_zero
  refine ⟨fun h => (hasDrinfeldForm_iff_eq_multiplicativeRMatrix k C hC hw h.1).1 h.2, fun e => ?_⟩
  rw [e]
  exact ⟨isUniversalRMatrix_multiplicativeRMatrix_of_isLongestWord k C hC hw,
    hasDrinfeldForm_multiplicativeRMatrix k C 1 hC ht hw.1⟩

/-- **Drinfeld's R-matrix exists and is unique.** -/
theorem existsUnique_isDrinfeldRMatrix (hC : C.IsFiniteType) :
    ∃! R, IsDrinfeldRMatrix k C 1 hC R := by
  obtain ⟨w, hw⟩ := hC.exists_isLongestWord
  exact ⟨_, (isDrinfeldRMatrix_iff_eq_multiplicativeRMatrix k C hC hw _).2 rfl,
    fun R hR => (isDrinfeldRMatrix_iff_eq_multiplicativeRMatrix k C hC hw R).1 hR⟩

end Unique

section DrinfeldRMatrix

/-- In rank one the product `D · exp_q ((q - q⁻¹) E ⊗̂ F)` is Drinfeld's universal R-matrix. -/
theorem isDrinfeldRMatrix_rankOne :
    IsDrinfeldRMatrix ℚ sl2Datum 1 isFiniteType_sl2Datum
      (multiplicativeRMatrix ℚ sl2Datum 1 isFiniteType_sl2Datum [()]) :=
  (isDrinfeldRMatrix_iff_eq_multiplicativeRMatrix ℚ sl2Datum _
    (sl2Datum.isLongestWord_singleton ()) _).2 rfl

/-- In type `A₂` the product along `[0, 1, 0]` is Drinfeld's universal R-matrix. -/
theorem isDrinfeldRMatrix_typeA_two (k : Type*) [Field k] [CharZero k] :
    IsDrinfeldRMatrix k (CartanDatum.typeA 2) (1 : k⟦X⟧) isFiniteType_typeA2
      (multiplicativeRMatrix k (CartanDatum.typeA 2) (1 : k⟦X⟧) isFiniteType_typeA2 ([0, 1, 0] : List (Fin 2))) :=
  ⟨isUniversalRMatrix_multiplicativeRMatrix_of_isLongestWord k (CartanDatum.typeA 2) isFiniteType_typeA2
      CartanDatum.isLongestWord_typeA_two,
    hasDrinfeldForm_multiplicativeRMatrix k (CartanDatum.typeA 2) 1 isFiniteType_typeA2 (by simp)
      CartanDatum.isLongestWord_typeA_two.1⟩

/-- In rank one `1` is not Drinfeld's universal R-matrix. -/
theorem not_isDrinfeldRMatrix_one :
    ¬ IsDrinfeldRMatrix ℚ sl2Datum 1 isFiniteType_sl2Datum 1 :=
  fun h => not_hasDrinfeldForm.2.2 h.2

/-- In rank one the Cartan part alone, though normalised, is not Drinfeld's universal R-matrix. -/
theorem not_isDrinfeldRMatrix_diagonalPart (C : CartanDatum Unit) (hC : C.IsFiniteType) :
    ¬ IsDrinfeldRMatrix ℚ C 1 hC
      ↑(diagonalPart ℚ C 1 hC) := fun h => by
  have e := (isDrinfeldRMatrix_iff_eq_multiplicativeRMatrix ℚ C _
    (C.isLongestWord_singleton ()) _).1 h
  obtain ⟨ρ, Φ, hE, hF, hH, hΦ, h01, -⟩ :=
    exists_map_multiplicativeRMatrix_vector ℚ C 1 hC ()
  have h0 := congrFun (congrFun (congrArg Φ e) (0, 1)) (1, 0)
  rw [coe_diagonalPart_eq_exp ℚ C 1 hC (),
    map_exp_smul_tmul_H_H ρ Φ hΦ () hH, Matrix.diagonal_apply_ne _ (by decide)] at h0
  have h1 := congrArg (coeff 1) (h0.trans h01)
  have c0 : ∀ a : ℚ⟦X⟧, constantCoeff ((q ℚ a : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = 1 := fun a => by
    rw [← coeff_zero_eq_constantCoeff_apply, q_coeff_zero]
  have hd : C.d () ≠ 0 := (C.d_pos ()).ne'
  have h2 := coeff_one_q_pow_sub_inv ℚ (1 : ℚ⟦X⟧) (C.d ())
  simp [coeff_mul, Finset.Nat.antidiagonal_succ, c0] at h1 h2
  rw [h2] at h1
  simp [hd] at h1

/-- In rank one the second universal R-matrix `(R₂₁)⁻¹` of the same coproduct is universal and is
not Drinfeld's. -/
theorem not_isDrinfeldRMatrix_inverse_comm (C : CartanDatum Unit) (hC : C.IsFiniteType) :
    Hadic.IsUniversalRMatrix ℚ (drinfeldJimboComul ℚ C 1)
        (Ring.inverse (Hadic.completedTensorComm ℚ _ _
          (multiplicativeRMatrix ℚ C 1 hC [()]))) ∧
      ¬ IsDrinfeldRMatrix ℚ C 1 hC
        (Ring.inverse (Hadic.completedTensorComm ℚ _ _
          (multiplicativeRMatrix ℚ C 1 hC [()]))) := by
  have hw := C.isLongestWord_singleton ()
  have hR := isUniversalRMatrix_multiplicativeRMatrix_of_isLongestWord ℚ C
    hC hw
  refine ⟨hR.inverse_completedTensorComm, fun h => ?_⟩
  have e : Ring.inverse (Hadic.completedTensorComm ℚ _ _
      (multiplicativeRMatrix ℚ C 1 hC [()])) =
        multiplicativeRMatrix ℚ C 1 hC [()] :=
    (isDrinfeldRMatrix_iff_eq_multiplicativeRMatrix ℚ C _ hw _).1 h
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = rankOneRep ℚ C 1 := ⟨_, rfl⟩
  obtain ⟨Φ, hΦ'⟩ : ∃ Φ, Φ = Hadic.tensorRep ℚ ρ ρ := ⟨_, rfl⟩
  have hΦ : ∀ a b, Φ (Hadic.tmul ℚ a b) = ρ a ⊗ₖ ρ b := hΦ' ▸ Hadic.tensorRep_tmul ℚ _ _
  have hE : ρ (E ℚ C 1 ()) = !![0, 1; 0, 0] := hρ ▸ rankOneRep_E ℚ _ 1 ()
  have hF : ρ (F ℚ C 1 ()) = !![0, 0; 1, 0] := hρ ▸ rankOneRep_F ℚ _ 1 ()
  have hH : ρ (H ℚ C 1 ()) = !![1, 0; 0, -1] := hρ ▸ rankOneRep_H ℚ _ 1 ()
  have hN : ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧) ⊗ₖ
      (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧)) ^ 2 = 0 := by
    rw [sq, ← Matrix.mul_kronecker_mul]
    have h0 : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧) * !![0, 1; 0, 0] = 0 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp
    rw [h0, Matrix.kronecker_zero]
  obtain ⟨c, hc⟩ : ∃ c : ℚ⟦X⟧, Φ (Hadic.completedTensorComm ℚ _ _
      (multiplicativeRMatrix ℚ C 1 hC [()])) =
        Φ ↑(diagonalPart ℚ C 1 hC) *
          (1 + c • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧) ⊗ₖ
            (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧))) := by
    refine ⟨((q ℚ (1 : ℚ⟦X⟧) ^ C.d () : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) -
      (((q ℚ (1 : ℚ⟦X⟧) ^ C.d ())⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧), ?_⟩
    rw [multiplicativeRMatrix_singleton, map_mul, map_mul,
      show ((diagonalPart ℚ C 1 hC :
        (Hadic.completedTensor ℚ (UhB ℚ C 1) (UhB ℚ C 1))ˣ) :
        Hadic.completedTensor ℚ (UhB ℚ C 1) (UhB ℚ C 1)) =
          rMatrix.cartan ℚ C 1 1 from rfl, completedTensorComm_cartan,
      Hadic.map_qExp ℚ _ _ (isUnit_prod_sum_range_q_pow ℚ 1 _)
        (exists_q_pow_sub_inv_smul_eq ℚ 1 _ _), map_smul, Hadic.completedTensorComm_tmul,
      Hadic.map_qExp_of_sq_eq_zero ℚ Φ _ (exists_q_pow_sub_inv_smul_eq ℚ 1 _ _)
        (by rw [map_smul, hΦ, hE, hF, smul_pow, hN, smul_zero]),
      map_smul, hΦ, hE, hF]
  -- `R₂₁ R = 1` would make the first diagonal entry of the Cartan part a square root of `1`
  have h1 := Ring.mul_inverse_cancel _ (hR.isUnit.map
    (Hadic.completedTensorComm ℚ (UhB ℚ C 1) (UhB ℚ C 1)))
  have h2 := congrFun (congrFun (((map_mul Φ _ _).symm.trans (congrArg Φ
    ((congrArg (Hadic.completedTensorComm ℚ _ _
      (multiplicativeRMatrix ℚ C 1 hC [()]) * ·) e).symm.trans h1))).trans
        (map_one Φ)) (0, 0)) (0, 0)
  rw [Matrix.one_apply_eq, hc,
    map_multiplicativeRMatrix_vector ℚ C 1 hC () ρ Φ hE hF hH hΦ,
    coe_diagonalPart_eq_exp ℚ C 1 hC (),
    map_exp_smul_tmul_H_H ρ Φ hΦ () hH] at h2
  have h3 := congrArg (coeff 1) h2
  have c0 : ∀ a : ℚ⟦X⟧, constantCoeff ((q ℚ a : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = 1 := fun a => by
    rw [← coeff_zero_eq_constantCoeff_apply, q_coeff_zero]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.diagonal, Matrix.one_apply, coeff_mul,
    Finset.Nat.antidiagonal_succ, c0, q_coeff_one, (C.d_pos ()).ne'] at h3

end DrinfeldRMatrix

end UhB

end QuantumGroup
