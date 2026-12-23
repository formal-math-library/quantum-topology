/-
Tests for the Hopf link pairing of the h-adic quantum group of `𝔰𝔩₂`.
-/
import Canon.QuantumGroup.UhHopfLinkPairing
import Canon.QuantumGroup.UhSlTwo
import Canon.RepresentationTheory.QuantumGroup.SlTwo.RepresentationRing
import Canon.Lemmas.QuantumGroup.UhHopfLinkValue
import Canon.Lemmas.Hadic.TensorFormBilinear
import Canon.Lemmas.Hadic.TensorInjective
import Mathlib.LinearAlgebra.Basis.Basic

namespace QuantumGroup

namespace UhB

open PowerSeries

variable (k : Type*) [Field k] [CharZero k]

/-! ### The modules `V_n` -/

/-- In `V_n`: `F e_j = [j + 1] e_{j + 1}`, and `F e_n = 0`. -/
theorem stdRep_F_mulVec (n j : ℕ) :
    (stdRep k (CartanDatum.typeA 1) (halfParameter k) n (constantCoeff_halfParameter_ne_zero k)
        (F k (CartanDatum.typeA 1) (halfParameter k) 0)).mulVec (stdVec k n j) =
      qInt (q k (halfParameter k)) ((j : ℤ) + 1) • stdVec k n (j + 1) := by
  have h := stdEnd_F_stdVec (n := n) (CartanDatum.typeA 1) (constantCoeff_halfParameter_ne_zero k)
    (0 : Fin 1) j
  rwa [q_pow_d_typeA_one] at h

/-- In `V_n`: `E e_{j + 1} = [n - j] e_j`. -/
theorem stdRep_E_mulVec_succ (n j : ℕ) :
    (stdRep k (CartanDatum.typeA 1) (halfParameter k) n (constantCoeff_halfParameter_ne_zero k)
        (E k (CartanDatum.typeA 1) (halfParameter k) 0)).mulVec (stdVec k n (j + 1)) =
      qInt (q k (halfParameter k)) ((n : ℤ) - j) • stdVec k n j := by
  have h := stdEnd_E_stdVec_succ (n := n) (CartanDatum.typeA 1)
    (constantCoeff_halfParameter_ne_zero k) (0 : Fin 1) j
  rwa [q_pow_d_typeA_one] at h

/-- In `V_n` the vector `e_0` is a highest weight vector: `E e_0 = 0`. -/
theorem stdRep_E_mulVec_zero (n : ℕ) :
    (stdRep k (CartanDatum.typeA 1) (halfParameter k) n (constantCoeff_halfParameter_ne_zero k)
        (E k (CartanDatum.typeA 1) (halfParameter k) 0)).mulVec (stdVec k n 0) = 0 :=
  stdEnd_E_stdVec_zero (n := n) (CartanDatum.typeA 1) (constantCoeff_halfParameter_ne_zero k)
    (0 : Fin 1)

/-- In `V_n`: `H e_j = (n - 2 j) e_j`. -/
theorem stdRep_H_mulVec (n j : ℕ) :
    (stdRep k (CartanDatum.typeA 1) (halfParameter k) n (constantCoeff_halfParameter_ne_zero k)
        (H k (CartanDatum.typeA 1) (halfParameter k) 0)).mulVec (stdVec k n j) =
      (((n : ℤ) - 2 * j : ℤ) : k⟦X⟧) • stdVec k n j :=
  stdEnd_H_stdVec (n := n) (CartanDatum.typeA 1) (constantCoeff_halfParameter_ne_zero k)
    (0 : Fin 1) j

/-- The module `V_n` has no endomorphisms besides the scalars: a matrix that commutes with the
matrices of `H` and of `E` is a multiple of the identity. -/
theorem eq_smul_one_of_commute_stdRep (n : ℕ) (Z : Matrix (Fin (n + 1)) (Fin (n + 1)) k⟦X⟧)
    (hH : stdRep k (CartanDatum.typeA 1) (halfParameter k) n
        (constantCoeff_halfParameter_ne_zero k) (H k (CartanDatum.typeA 1) (halfParameter k) 0) *
          Z =
      Z * stdRep k (CartanDatum.typeA 1) (halfParameter k) n
        (constantCoeff_halfParameter_ne_zero k) (H k (CartanDatum.typeA 1) (halfParameter k) 0))
    (hE : stdRep k (CartanDatum.typeA 1) (halfParameter k) n
        (constantCoeff_halfParameter_ne_zero k) (E k (CartanDatum.typeA 1) (halfParameter k) 0) *
          Z =
      Z * stdRep k (CartanDatum.typeA 1) (halfParameter k) n
        (constantCoeff_halfParameter_ne_zero k)
        (E k (CartanDatum.typeA 1) (halfParameter k) 0)) :
    Z = Z 0 0 • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k⟦X⟧) := by
  rw [stdRep_H_eq_diagonal] at hH
  refine Matrix.eq_smul_one_of_commute Z _ _ ?_ ?_ hH hE
  · intro a b hab
    have h1 : ((n : ℤ) - 2 * (a : ℕ) : ℤ) = (n : ℤ) - 2 * (b : ℕ) :=
      Int.cast_injective (α := k) (PowerSeries.C_injective hab)
    exact Fin.ext (by omega)
  · intro a b hab
    rw [stdRep_E, stdE_apply, if_pos hab.symm]
    exact qInt_q_pow_ne_zero (CartanDatum.typeA 1) (constantCoeff_halfParameter_ne_zero k) 0
      (by have := b.isLt; omega)

/-! ### The quantum traces -/

/-- The quantum trace in `V_n` is the trace of the matrix of `K⁻¹ x`. -/
theorem stdQuantumTrace_apply (n : ℕ) (x : UhB k (CartanDatum.typeA 1) (halfParameter k)) :
    stdQuantumTrace k n x =
      Matrix.trace (stdRep k (CartanDatum.typeA 1) (halfParameter k) n
        (constantCoeff_halfParameter_ne_zero k)
        ((((K k (CartanDatum.typeA 1) (halfParameter k) 0)⁻¹ :
          (UhB k (CartanDatum.typeA 1) (halfParameter k))ˣ) :
          UhB k (CartanDatum.typeA 1) (halfParameter k)) * x)) :=
  rfl

/-- In `V_n` the element `K⁻¹` is diagonal with the entries `v^(-(n - 2 a))`, `v = e^{h/2}`. -/
theorem stdRep_K_inv_typeA_one (n : ℕ) :
    stdRep k (CartanDatum.typeA 1) (halfParameter k) n (constantCoeff_halfParameter_ne_zero k)
        (((K k (CartanDatum.typeA 1) (halfParameter k) 0)⁻¹ :
          (UhB k (CartanDatum.typeA 1) (halfParameter k))ˣ) :
          UhB k (CartanDatum.typeA 1) (halfParameter k)) =
      Matrix.diagonal fun a : Fin (n + 1) =>
        ((q k (halfParameter k) ^ (-((n : ℤ) - 2 * (a : ℕ))) : (k⟦X⟧)ˣ) : k⟦X⟧) := by
  have h := (stdRep_K (CartanDatum.typeA 1) (n := n) (constantCoeff_halfParameter_ne_zero k)
    (0 : Fin 1)).2
  rwa [q_pow_d_typeA_one] at h

/-- The quantum dimension of `V_n`: the quantum trace of `1` is the quantum integer
`[n + 1]`. -/
theorem stdQuantumTrace_one (n : ℕ) :
    stdQuantumTrace k n 1 = qInt (q k (halfParameter k)) ((n + 1 : ℕ) : ℤ) := by
  rw [stdQuantumTrace_apply, mul_one, stdRep_K_inv_typeA_one, Matrix.trace_diagonal,
    sum_zpow_neg_eq_qInt]

/-- The quantum trace in the vector representation `V_1` of `E F` is `v⁻¹`: the twist is by
`K⁻¹`, not by `K`. -/
theorem stdQuantumTrace_one_E_mul_F :
    stdQuantumTrace k 1 (E k (CartanDatum.typeA 1) (halfParameter k) 0 *
        F k (CartanDatum.typeA 1) (halfParameter k) 0) =
      (((q k (halfParameter k))⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) := by
  rw [stdQuantumTrace_apply, map_mul, map_mul, stdRep_K_inv_typeA_one, stdRep_E, stdRep_F,
    Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag_apply, Matrix.diagonal_mul, stdE_mul_stdF_apply, if_true]
  simp [qInt_one, qInt_zero]

/-- The quantum trace in the vector representation `V_1` of `F E` is `v`. -/
theorem stdQuantumTrace_one_F_mul_E :
    stdQuantumTrace k 1 (F k (CartanDatum.typeA 1) (halfParameter k) 0 *
        E k (CartanDatum.typeA 1) (halfParameter k) 0) =
      ((q k (halfParameter k) : (k⟦X⟧)ˣ) : k⟦X⟧) := by
  rw [stdQuantumTrace_apply, map_mul, map_mul, stdRep_K_inv_typeA_one, stdRep_E, stdRep_F,
    Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag_apply, Matrix.diagonal_mul, stdF_mul_stdE_apply, if_true]
  simp [qInt_one, qInt_zero]

/-- The quantum trace in `V_n`, an element of the representation ring. -/
theorem quantumTraceIn_single (n : ℕ) (c : k⟦X⟧) :
    quantumTraceIn k (Finsupp.single n c) = c • stdQuantumTrace k n := by
  rw [quantumTraceIn, Finsupp.linearCombination_single]

/-! ### Bilinearity -/

/-- The pairing is the value of a bilinear map at the two quantum traces. -/
theorem hopfLinkPairing_eq_bilin (x y : ℕ →₀ k⟦X⟧) :
    hopfLinkPairing k x y =
      Hadic.completedTensorFormBilin k
        (claspElement k (CartanDatum.typeA 1) (CartanDatum.isFiniteType_of_fin_one _)
          ⟨[0], CartanDatum.isLongestWord_typeA_one⟩)
        (quantumTraceIn k x) (quantumTraceIn k y) :=
  rfl

/-- The pairing is additive in the first argument. -/
theorem hopfLinkPairing_add_left (x x' y : ℕ →₀ k⟦X⟧) :
    hopfLinkPairing k (x + x') y = hopfLinkPairing k x y + hopfLinkPairing k x' y := by
  simp only [hopfLinkPairing_eq_bilin, quantumTraceIn, map_add, LinearMap.add_apply]

/-- The pairing is homogeneous in the first argument. -/
theorem hopfLinkPairing_smul_left (c : k⟦X⟧) (x y : ℕ →₀ k⟦X⟧) :
    hopfLinkPairing k (c • x) y = c * hopfLinkPairing k x y := by
  simp only [hopfLinkPairing_eq_bilin, quantumTraceIn, map_smul, LinearMap.smul_apply,
    smul_eq_mul]

/-- The pairing is additive in the second argument. -/
theorem hopfLinkPairing_add_right (x y y' : ℕ →₀ k⟦X⟧) :
    hopfLinkPairing k x (y + y') = hopfLinkPairing k x y + hopfLinkPairing k x y' := by
  simp only [hopfLinkPairing_eq_bilin, quantumTraceIn, map_add]

/-- The pairing is homogeneous in the second argument. -/
theorem hopfLinkPairing_smul_right (c : k⟦X⟧) (x y : ℕ →₀ k⟦X⟧) :
    hopfLinkPairing k x (c • y) = c * hopfLinkPairing k x y := by
  simp only [hopfLinkPairing_eq_bilin, quantumTraceIn, map_smul, smul_eq_mul]

/-! ### The pairing through the slices of the clasp element -/

/-- **The pairing is the quantum trace of `ξ`.**  `⟨x, y⟩ = tr_q^x(ξ(y))`, where
`ξ(y) = (id ⊗̂ tr_q^y)(J)` is the slice of the clasp element `J` by the quantum trace in `y`,
the value at `y` of the homomorphism `ξ` to the centre of `U_h(𝔰𝔩₂)`. -/
theorem hopfLinkPairing_eq_quantumTraceIn_sliceLeft (x y : ℕ →₀ k⟦X⟧) :
    hopfLinkPairing k x y =
      quantumTraceIn k x (Hadic.completedTensorSliceLeft (quantumTraceIn k y)
        (claspElement k (CartanDatum.typeA 1) (CartanDatum.isFiniteType_of_fin_one _)
          ⟨[0], CartanDatum.isLongestWord_typeA_one⟩)) :=
  (Hadic.apply_completedTensorSliceLeft _ _ _).symm

/-- The same on the other leg: `⟨x, y⟩ = tr_q^y((tr_q^x ⊗̂ id)(J))`. -/
theorem hopfLinkPairing_eq_quantumTraceIn_sliceRight (x y : ℕ →₀ k⟦X⟧) :
    hopfLinkPairing k x y =
      quantumTraceIn k y (Hadic.completedTensorSliceRight (quantumTraceIn k x)
        (claspElement k (CartanDatum.typeA 1) (CartanDatum.isFiniteType_of_fin_one _)
          ⟨[0], CartanDatum.isLongestWord_typeA_one⟩)) :=
  (Hadic.apply_completedTensorSliceRight _ _ _).symm

/-! ### The values -/

/-- **The Hopf link matrix.**  `⟨V_m, V_n⟩ = [(m + 1)(n + 1)]` for all `m`, `n`. -/
theorem hopfLinkPairing_single_single (m n : ℕ) :
    hopfLinkPairing k (Finsupp.single m 1) (Finsupp.single n 1) =
      qInt (q k (halfParameter k)) (((m + 1) * (n + 1) : ℕ) : ℤ) := by
  rw [hopfLinkPairing, quantumTraceIn_single, quantumTraceIn_single, one_smul, one_smul]
  have h := completedTensorForm_trace_claspElement (CartanDatum.typeA 1)
    (constantCoeff_halfParameter_ne_zero k) (CartanDatum.isFiniteType_of_fin_one _) (0 : Fin 1)
    m n
  rw [q_pow_d_typeA_one] at h
  exact h

/-- The pairing of two elements of the representation ring, from their coefficients. -/
theorem hopfLinkPairing_eq_sum (x y : ℕ →₀ k⟦X⟧) :
    hopfLinkPairing k x y = ∑ m ∈ x.support, ∑ n ∈ y.support,
      x m * y n * qInt (q k (halfParameter k)) (((m + 1) * (n + 1) : ℕ) : ℤ) := by
  have hx : ∀ z : ℕ →₀ k⟦X⟧,
      quantumTraceIn k z = ∑ m ∈ z.support, z m • stdQuantumTrace k m := fun z => by
    rw [quantumTraceIn, Finsupp.linearCombination_apply]
    rfl
  have hv : ∀ m n : ℕ, Hadic.completedTensorFormBilin k
      (claspElement k (CartanDatum.typeA 1) (CartanDatum.isFiniteType_of_fin_one _)
        ⟨[0], CartanDatum.isLongestWord_typeA_one⟩)
      (stdQuantumTrace k m) (stdQuantumTrace k n) =
      qInt (q k (halfParameter k)) (((m + 1) * (n + 1) : ℕ) : ℤ) := fun m n => by
    have h := hopfLinkPairing_single_single k m n
    rw [hopfLinkPairing, quantumTraceIn_single, quantumTraceIn_single, one_smul, one_smul] at h
    exact h
  rw [hopfLinkPairing_eq_bilin, hx x, hx y]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hv,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  ring

/-- The pairing is symmetric. -/
theorem hopfLinkPairing_comm (x y : ℕ →₀ k⟦X⟧) :
    hopfLinkPairing k x y = hopfLinkPairing k y x := by
  rw [hopfLinkPairing_eq_sum, hopfLinkPairing_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  rw [mul_comm (x m) (y n), mul_comm (m + 1) (n + 1)]

/-- The pairing with the trivial module `V_0` is the quantum dimension: `⟨V_0, V_n⟩` is the
quantum trace of `1` in `V_n`, the quantum integer `[n + 1]`. -/
theorem hopfLinkPairing_single_zero_left (n : ℕ) :
    hopfLinkPairing k (Finsupp.single 0 1) (Finsupp.single n 1) = stdQuantumTrace k n 1 := by
  rw [hopfLinkPairing_single_single, stdQuantumTrace_one, zero_add, one_mul]

/-- `⟨V_1, V_1⟩ = v³ + v + v⁻¹ + v⁻³`, `v = e^{h/2}`. -/
theorem hopfLinkPairing_single_one_one :
    hopfLinkPairing k (Finsupp.single 1 1) (Finsupp.single 1 1) =
      ((q k (halfParameter k) ^ (3 : ℤ) : (k⟦X⟧)ˣ) : k⟦X⟧) +
        ((q k (halfParameter k) : (k⟦X⟧)ˣ) : k⟦X⟧) +
        (((q k (halfParameter k))⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) +
        ((q k (halfParameter k) ^ (-3 : ℤ) : (k⟦X⟧)ˣ) : k⟦X⟧) := by
  rw [hopfLinkPairing_single_single, qInt_natCast]
  simp [Finset.sum_range_succ]

/-- At `h = 0` the pairing `⟨V_m, V_n⟩` is the product `(m + 1)(n + 1)` of the ranks. -/
theorem constantCoeff_hopfLinkPairing_single_single (m n : ℕ) :
    constantCoeff (hopfLinkPairing k (Finsupp.single m 1) (Finsupp.single n 1)) =
      (((m + 1) * (n + 1) : ℕ) : k) := by
  have h1 : Units.map ((constantCoeff : k⟦X⟧ →+* k) : k⟦X⟧ →* k) (q k (halfParameter k)) = 1 :=
    Units.ext constantCoeff_q
  rw [hopfLinkPairing_single_single, map_qInt, h1, qInt_one_unit, Int.cast_natCast]

/-- An element with coefficients outside the constants: `V_1 - [2] V_0` pairs to `0` with the
trivial module, its quantum dimension being `0`. -/
theorem hopfLinkPairing_single_sub_smul_single :
    hopfLinkPairing k
        (Finsupp.single 1 1 + (-qInt (q k (halfParameter k)) 2) • Finsupp.single 0 1)
        (Finsupp.single 0 1) = 0 := by
  rw [hopfLinkPairing_add_left, hopfLinkPairing_smul_left, hopfLinkPairing_single_single,
    hopfLinkPairing_single_single]
  simp [qInt_one]

/-! ### The pairing is not the product of the quantum dimensions -/

/-- No power of `v = e^{h/2}` with a positive exponent is `1`. -/
theorem q_halfParameter_pow_ne_one {a : ℕ} (ha : a ≠ 0) :
    ((q k (halfParameter k) : (k⟦X⟧)ˣ) : k⟦X⟧) ^ a ≠ 1 := by
  intro h
  have h1 := q_zpow_sub_one_ne_zero (constantCoeff_halfParameter_ne_zero k) (a := (a : ℤ))
    (by exact_mod_cast ha)
  rw [zpow_natCast, Units.val_pow_eq_pow_val, h, sub_self] at h1
  exact h1 rfl

/-- The pairing `⟨V_1, V_1⟩ = [4]` is not the product `⟨V_1, V_0⟩ ⟨V_0, V_1⟩ = [2]²` of the
quantum dimensions, the value on two unlinked circles: the two components of the clasp are
linked. -/
theorem hopfLinkPairing_single_one_one_ne :
    hopfLinkPairing k (Finsupp.single 1 1) (Finsupp.single 1 1) ≠
      hopfLinkPairing k (Finsupp.single 1 1) (Finsupp.single 0 1) *
        hopfLinkPairing k (Finsupp.single 0 1) (Finsupp.single 1 1) := by
  rw [hopfLinkPairing_single_one_one, hopfLinkPairing_single_single,
    hopfLinkPairing_single_single]
  norm_num only [zero_add, one_mul, mul_one, Nat.cast_ofNat, Nat.reduceAdd]
  rw [qInt_two, show (-3 : ℤ) = -((3 : ℕ) : ℤ) by norm_num, show (3 : ℤ) = ((3 : ℕ) : ℤ) by norm_num,
    zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  intro heq
  have h1 : ((q k (halfParameter k) : (k⟦X⟧)ˣ) : k⟦X⟧) *
      (((q k (halfParameter k))⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) = 1 := Units.mul_inv _
  have hw : ∀ a : ℕ, a ≠ 0 → ((q k (halfParameter k) : (k⟦X⟧)ˣ) : k⟦X⟧) ^ a ≠ 1 :=
    fun a ha => q_halfParameter_pow_ne_one k ha
  generalize ((q k (halfParameter k) : (k⟦X⟧)ˣ) : k⟦X⟧) = w at heq h1 hw
  generalize (((q k (halfParameter k))⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) = w' at heq h1
  have key : (w ^ 2 + 1) * (w ^ 3 - 1) * (w - 1) = 0 := by
    linear_combination w ^ 3 * heq +
      (2 * w ^ 3 + w * (w * w' + 1) - w ^ 2 - w ^ 2 * w' ^ 2 - w * w' - 1) * h1
  rcases mul_eq_zero.1 key with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact hw 4 (by norm_num) (by linear_combination (w ^ 2 - 1) * h)
    · exact hw 3 (by norm_num) (sub_eq_zero.1 h)
  · exact hw 1 one_ne_zero (by rw [pow_one]; exact sub_eq_zero.1 h)

/-! ### The restriction to coefficients in `ℤ[v, v⁻¹]` -/

/-- The integer powers of `v` lie in the subring `ℤ[v, v⁻¹]` of `k⟦X⟧`. -/
theorem q_zpow_mem_closure (z : ℤ) :
    ((q k (halfParameter k) ^ z : (k⟦X⟧)ˣ) : k⟦X⟧) ∈
      Subring.closure {((q k (halfParameter k) : (k⟦X⟧)ˣ) : k⟦X⟧),
        (((q k (halfParameter k))⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)} := by
  induction z using Int.induction_on with
  | zero =>
    rw [zpow_zero, Units.val_one]
    exact Subring.one_mem _
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul]
    exact Subring.mul_mem _ ih (Subring.subset_closure (Set.mem_insert _ _))
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul]
    exact Subring.mul_mem _ ih
      (Subring.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

/-- The quantum integers at `v` lie in the subring `ℤ[v, v⁻¹]` of `k⟦X⟧`. -/
theorem qInt_mem_closure (z : ℤ) :
    qInt (q k (halfParameter k)) z ∈
      Subring.closure {((q k (halfParameter k) : (k⟦X⟧)ˣ) : k⟦X⟧),
        (((q k (halfParameter k))⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)} :=
  Subring.mul_mem _ (intCast_mem _ _)
    (Subring.sum_mem _ fun _ _ => q_zpow_mem_closure k _)

/-- The pairing restricts to the elements of the representation ring with coefficients in
`ℤ[v, v⁻¹]`: on them its values lie in `ℤ[v, v⁻¹]`. -/
theorem hopfLinkPairing_mem_closure (x y : ℕ →₀ k⟦X⟧)
    (hx : ∀ n, x n ∈ Subring.closure {((q k (halfParameter k) : (k⟦X⟧)ˣ) : k⟦X⟧),
      (((q k (halfParameter k))⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)})
    (hy : ∀ n, y n ∈ Subring.closure {((q k (halfParameter k) : (k⟦X⟧)ˣ) : k⟦X⟧),
      (((q k (halfParameter k))⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)}) :
    hopfLinkPairing k x y ∈
      Subring.closure {((q k (halfParameter k) : (k⟦X⟧)ˣ) : k⟦X⟧),
        (((q k (halfParameter k))⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)} := by
  rw [hopfLinkPairing_eq_sum]
  exact Subring.sum_mem _ fun m _ => Subring.sum_mem _ fun n _ =>
    Subring.mul_mem _ (Subring.mul_mem _ (hx m) (hy n)) (qInt_mem_closure k _)

/-! ### The pairing on a representation ring -/

omit [CharZero k] in
/-- In a representation ring `(R, V)` of `U_h(𝔰𝔩₂)` with coefficients in `k⟦X⟧` the class
`V n` has the coordinates of `V_n` in the basis `V`. -/
theorem repr_repClass {R : Type*} [Ring R] [Algebra k⟦X⟧ R] {V : ℕ → R}
    (hV : QuantumSl2.IsRepresentationRing k⟦X⟧ V) (n : ℕ) :
    (Module.Basis.mk hV.linearIndependent hV.span_range.ge).repr (V n) = Finsupp.single n 1 := by
  have h := (Module.Basis.mk hV.linearIndependent hV.span_range.ge).repr_self n
  rwa [Module.Basis.mk_apply] at h

/-- On a representation ring `(R, V)` of `U_h(𝔰𝔩₂)` with coefficients in `k⟦X⟧`, read in the
coordinates of its basis `V`, the pairing of the classes `V m` and `V n` is
`[(m + 1)(n + 1)]`. -/
theorem hopfLinkPairing_repr_repr {R : Type*} [Ring R] [Algebra k⟦X⟧ R] {V : ℕ → R}
    (hV : QuantumSl2.IsRepresentationRing k⟦X⟧ V) (m n : ℕ) :
    hopfLinkPairing k ((Module.Basis.mk hV.linearIndependent hV.span_range.ge).repr (V m))
        ((Module.Basis.mk hV.linearIndependent hV.span_range.ge).repr (V n)) =
      qInt (q k (halfParameter k)) (((m + 1) * (n + 1) : ℕ) : ℤ) := by
  rw [repr_repClass k hV, repr_repClass k hV, hopfLinkPairing_single_single]

/-- The pairing with the trivial module is multiplicative on the square of the vector
representation: `⟨V_1 V_1, V_0⟩ = ⟨V_1, V_0⟩²`, as `V_1 V_1 = V_0 + V_2` in the representation
ring and `[1] + [3] = [2]²`. -/
theorem hopfLinkPairing_repr_mul {R : Type*} [Ring R] [Algebra k⟦X⟧ R] {V : ℕ → R}
    (hV : QuantumSl2.IsRepresentationRing k⟦X⟧ V) :
    hopfLinkPairing k ((Module.Basis.mk hV.linearIndependent hV.span_range.ge).repr (V 1 * V 1))
        ((Module.Basis.mk hV.linearIndependent hV.span_range.ge).repr (V 0)) =
      hopfLinkPairing k ((Module.Basis.mk hV.linearIndependent hV.span_range.ge).repr (V 1))
        ((Module.Basis.mk hV.linearIndependent hV.span_range.ge).repr (V 0)) ^ 2 := by
  have h11 : V 1 * V 1 = V 0 + V 2 := by
    rw [hV.mul]
    simp [Finset.sum_range_succ, Nat.dist]
  rw [h11, map_add, repr_repClass k hV, repr_repClass k hV, repr_repClass k hV,
    hopfLinkPairing_add_left, hopfLinkPairing_single_single, hopfLinkPairing_single_single,
    hopfLinkPairing_single_single]
  norm_num only [zero_add, one_mul, mul_one, Nat.cast_ofNat, Nat.reduceAdd, Nat.cast_one]
  rw [qInt_one, qInt_two, show (3 : ℤ) = ((3 : ℕ) : ℤ) by norm_num, qInt_natCast]
  have h1 : ((q k (halfParameter k) : (k⟦X⟧)ˣ) : k⟦X⟧) *
      (((q k (halfParameter k))⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) = 1 := Units.mul_inv _
  simp only [Nat.cast_ofNat, Int.reduceSub, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton, CharP.cast_eq_zero, mul_zero, sub_zero, zpow_ofNat,
    Units.val_pow_eq_pow_val, Nat.cast_one, mul_one, sub_self, pow_zero, Units.val_one,
    Int.reduceMul, zpow_neg, Units.inv_pow_eq_pow_inv]
  linear_combination (-2 : k⟦X⟧) * h1

/-! ### The source's ground field -/

/-- Over `ℚ`, the source's ground field, the algebra of the pairing is the quantized enveloping
algebra `UhSlTwo` of `𝔰𝔩₂` over `ℚ⟦X⟧`. -/
theorem uhB_rat_eq_uhSlTwo : UhB ℚ (CartanDatum.typeA 1) (halfParameter ℚ) = UhSlTwo :=
  rfl

/-- Over `ℚ` the parameter of the pairing is the unit `v = e^{h/2}` of `UhSlTwo`. -/
theorem q_halfParameter_rat : q ℚ (halfParameter ℚ) = UhSlTwo.v :=
  rfl

/-- Over `ℚ`: `⟨V_2, V_3⟩ = [12]`, the quantum integer at the unit `v` of `UhSlTwo`. -/
theorem hopfLinkPairing_rat_two_three :
    hopfLinkPairing ℚ (Finsupp.single 2 1) (Finsupp.single 3 1) = qInt UhSlTwo.v 12 :=
  hopfLinkPairing_single_single ℚ 2 3

/-- Over `ℚ`, in the vector representation `V_1` of `UhSlTwo`: the quantum trace of `E F` is
`v⁻¹`. -/
theorem stdQuantumTrace_rat_E_mul_F :
    stdQuantumTrace ℚ 1 (UhSlTwo.E * UhSlTwo.F) = ((UhSlTwo.v⁻¹ : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧) :=
  stdQuantumTrace_one_E_mul_F ℚ

end UhB

end QuantumGroup
