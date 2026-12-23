/-
Lemmas for the tests of the normalized PBW monomials of the h-adic quantum group.
-/
import Canon.QuantumGroup.NormalizedPBW
import Canon.QuantumGroup.UhRMatrix
import Canon.QuantumGroup.UhHopf
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.DividedPower
import Canon.Lemmas.QuantumGroup.PBW.DividedBasis
import Canon.Lemmas.QuantumGroup.HadicPBW.Family
import Canon.Lemmas.QuantumGroup.UhTensorRep
import Canon.Lemmas.QuantumGroup.UhSl2Rep
import Canon.Lemmas.QuantumGroup.UhSl3Rep
import Canon.Lemmas.QuantumGroup.UhRootVectorTriple
import Canon.QuantumGroup.RootVector.Sanity

/-!
# Lemmas for the tests of the normalized PBW monomials `E_n`, `F_n` of `U_h(𝔤)`

The tests of `Canon.QuantumGroup.NormalizedPBW.Sanity` are stated for the pair
`UhB.normalizedMonomials`; here its members `UhB.normalizedPosMonomial` and
`UhB.normalizedNegMonomial` are computed one at a time: the second forms as products, the
divisibility by powers of `h`, the terms of the quasi-R-matrix, the values in rank one and in
type `A₂`, the weights for the adjoint action, and the form with the braid automorphisms.
-/

namespace QuantumGroup

namespace UhB

namespace NormalizedPBWParts

open PowerSeries Kronecker

section General

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)
  (t : k⟦X⟧)

/-- The factorial `{m}! = {1} {2} ⋯ {m}` of the numbers `{l} = v^l - v^{-l}` is
`(v - v⁻¹)^m [m]!`, for a unit `v` of a commutative ring. -/
theorem prod_Icc_pow_sub_inv {R : Type*} [CommRing R] (v : Rˣ) (m : ℕ) :
    ∏ l ∈ Finset.Icc 1 m, (((v ^ l : Rˣ) : R) - (((v ^ l)⁻¹ : Rˣ) : R)) =
      ((v : R) - ((v⁻¹ : Rˣ) : R)) ^ m * qFactorial v m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m)), ih, qFactorial_succ,
      pow_succ ((v : R) - ((v⁻¹ : Rˣ) : R)) m]
    have h := sub_inv_mul_qInt v ((m : ℤ) + 1)
    have e1 : (v ^ ((m : ℤ) + 1) : Rˣ) = v ^ (m + 1) := by
      rw [← zpow_natCast]; push_cast; rfl
    have e2 : (v ^ (-((m : ℤ) + 1)) : Rˣ) = (v ^ (m + 1))⁻¹ := by
      rw [zpow_neg, e1]
    rw [e1, e2] at h
    rw [← h]
    ring

/-- **The source's second form of `E_n`.**  The monomial `E_n` is the product, in decreasing
order of the position `r`, of the elements `(v_r - v_r⁻¹)^{n_r} E_r^{n_r}`. -/
theorem normalizedPosMonomial_eq_prod (w : List I) (n : Fin w.length → ℕ) :
    normalizedPosMonomial k C t w n =
      (List.ofFn fun r : Fin w.length =>
        ((((q k t ^ C.d (w.get r) : k⟦X⟧ˣ) : k⟦X⟧) -
            (((q k t ^ C.d (w.get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ n r) •
          posRootVector k C t w r ^ n r).reverse.prod := by
  rw [normalizedPosMonomial, posDividedMonomial]
  simp only [dividedPowerB]
  rw [prod_reverse_ofFn_smul, prod_reverse_ofFn_smul, smul_smul, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [prod_Icc_pow_sub_inv, mul_assoc,
    Ring.mul_inverse_cancel _ (isUnit_qFactorial_q_pow k t (C.d (w.get r)) (n r)), mul_one]

/-- **The source's second form of `F_n`.**  The monomial `F_n` is the product, in decreasing
order of the position `r`, of the elements `(-1)^{n_r} v_r^{-n_r (n_r - 1)/2} F_r^(n_r)`. -/
theorem normalizedNegMonomial_eq_prod (w : List I) (n : Fin w.length → ℕ) :
    normalizedNegMonomial k C t w n =
      (List.ofFn fun r : Fin w.length =>
        ((-1) ^ n r * (((q k t ^ C.d (w.get r)) ^ (-((n r).choose 2 : ℤ)) : k⟦X⟧ˣ) : k⟦X⟧)) •
          dividedPowerB (q k t ^ C.d (w.get r)) (negRootVector k C t w r) (n r)).reverse.prod := by
  rw [normalizedNegMonomial, negDividedMonomial, prod_reverse_ofFn_smul]

/-- The monomials of the family `0` are `1`. -/
theorem normalizedPosMonomial_zero (w : List I) : normalizedPosMonomial k C t w 0 = 1 := by
  simp [normalizedPosMonomial_eq_prod]

/-- The monomials of the family `0` are `1`. -/
theorem normalizedNegMonomial_zero (w : List I) : normalizedNegMonomial k C t w 0 = 1 := by
  simp [normalizedNegMonomial_eq_prod]

/-- **The purpose of the normalisation of `E_n`.**  The monomial `E_n` is divisible by
`h ^ (∑ r, n r)`: each factor `v_r - v_r⁻¹` is a multiple of `h`. -/
theorem exists_normalizedPosMonomial_eq_smul (w : List I) (n : Fin w.length → ℕ) :
    ∃ y : UhB k C t, normalizedPosMonomial k C t w n = (X ^ (∑ r, n r) : k⟦X⟧) • y := by
  choose c hc using fun r : Fin w.length => exists_q_pow_sub_inv_eq k t (C.d (w.get r))
  rw [normalizedPosMonomial_eq_prod, prod_reverse_ofFn_smul]
  have h : (∏ r, (((q k t ^ C.d (w.get r) : k⟦X⟧ˣ) : k⟦X⟧) -
      (((q k t ^ C.d (w.get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ n r) =
      X ^ (∑ r, n r) * ∏ r, c r ^ n r := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ => by rw [hc r, mul_pow]
  rw [h, mul_smul]
  exact ⟨_, rfl⟩

/-- **The quasi-R-matrix in the normalized monomials.**  The term of index `n` of the
quasi-R-matrix of `U_h(𝔤)` along `w` is `F_n ⊗̂ E_n`. -/
theorem term_eq_tmul (w : List I) (n : Fin w.length → ℕ) :
    quasiRMatrixOp.term k C t w n =
      Hadic.tmul k (normalizedNegMonomial k C t w n) (normalizedPosMonomial k C t w n) := by
  rw [normalizedNegMonomial_eq_prod, normalizedPosMonomial_eq_prod]
  rfl

/-- **The quasi-R-matrix is the sum of the `F_n ⊗̂ E_n`.**  Along every word the quasi-R-matrix
`Θ` of `U_h(𝔤)` is the sum, in the `h`-adic topology, of the elements `F_n ⊗̂ E_n` over all
families `n`: the normalisations of `E_n` and `F_n` are the coefficients of `Θ`. -/
theorem hasSum_tmul_normalized (w : List I) :
    Hadic.HasSum k
      (fun n : Fin w.length → ℕ =>
        Hadic.tmul k (normalizedNegMonomial k C t w n) (normalizedPosMonomial k C t w n))
      (quasiRMatrixOp k C t w) := by
  have hterm : quasiRMatrixOp.term k C t w = fun n : Fin w.length → ℕ =>
      Hadic.tmul k (normalizedNegMonomial k C t w n) (normalizedPosMonomial k C t w n) :=
    funext (term_eq_tmul k C t w)
  have hconv : Hadic.IsZeroConvergent k (quasiRMatrixOp.term k C t w) := by
    rw [hterm]
    refine Hadic.isZeroConvergent_of_X_pow_sum_smul k fun n => ?_
    obtain ⟨y, hy⟩ := exists_normalizedPosMonomial_eq_smul k C t w n
    exact ⟨Hadic.tmul k (normalizedNegMonomial k C t w n) y, by rw [hy, Hadic.tmul_smul]⟩
  rw [← hterm]
  exact hconv.hasSum_tsum k

end General

section OneLetter

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)
  (t : k⟦X⟧)

/-- **Rank one.**  Along a one-letter word, the longest word of `𝔰𝔩₂`, the monomial `E_n` is
`(v_i - v_i⁻¹)^n E_i^n`. -/
theorem normalizedPosMonomial_singleton (i : I) (n : Fin 1 → ℕ) :
    normalizedPosMonomial k C t [i] n =
      ((((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ n 0) •
        E k C t i ^ n 0 := by
  have h : normalizedPosMonomial k C t [i] n =
      ((((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ n 0) •
        rootVectorE (q k t) C (E k C t) (F k C t)
          (fun i => ((K k C t i : (UhB k C t)ˣ) : UhB k C t))
          (fun i => (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) [i] ⟨0, Nat.succ_pos _⟩ ^
            n 0 * 1 := by
    rw [normalizedPosMonomial_eq_prod]
    rfl
  rw [h, mul_one, rootVectorE_cons_zero]

/-- **Rank one.**  Along a one-letter word the monomial `F_n` is
`(-1)^n v_i^{-n (n - 1)/2} F_i^(n)`. -/
theorem normalizedNegMonomial_singleton (i : I) (n : Fin 1 → ℕ) :
    normalizedNegMonomial k C t [i] n =
      ((-1) ^ n 0 * (((q k t ^ C.d i) ^ (-((n 0).choose 2 : ℤ)) : k⟦X⟧ˣ) : k⟦X⟧)) •
        dividedPowerB (q k t ^ C.d i) (F k C t i) (n 0) := by
  have h : normalizedNegMonomial k C t [i] n =
      ((-1) ^ n 0 * (((q k t ^ C.d i) ^ (-((n 0).choose 2 : ℤ)) : k⟦X⟧ˣ) : k⟦X⟧)) •
        dividedPowerB (q k t ^ C.d i)
          (rootVectorF (q k t) C (E k C t) (F k C t)
            (fun i => ((K k C t i : (UhB k C t)ˣ) : UhB k C t))
            (fun i => (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) [i] ⟨0, Nat.succ_pos _⟩)
          (n 0) * 1 := by
    rw [normalizedNegMonomial_eq_prod]
    rfl
  rw [h, mul_one, rootVectorF_cons_zero]

/-- The first values in rank one: `E_1 = (v_i - v_i⁻¹) E_i`. -/
theorem normalizedPosMonomial_singleton_one (i : I) :
    normalizedPosMonomial k C t [i] ![1] =
      (((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) • E k C t i := by
  rw [normalizedPosMonomial_singleton]
  simp

/-- The first values in rank one: `F_1 = -F_i`. -/
theorem normalizedNegMonomial_singleton_one (i : I) :
    normalizedNegMonomial k C t [i] ![1] = -F k C t i := by
  rw [normalizedNegMonomial_singleton]
  simp [dividedPower_one]

/-- The first values in rank one: `F_2 = v_i⁻¹ F_i^(2)`, that is
`(v_i + v_i⁻¹) F_2 = v_i⁻¹ F_i²`. -/
theorem normalizedNegMonomial_singleton_two (i : I) :
    ((((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) + (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧))) •
        normalizedNegMonomial k C t [i] ![2] =
      (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) • F k C t i ^ 2 := by
  rw [normalizedNegMonomial_singleton]
  have h2 : (![2] : Fin 1 → ℕ) 0 = 2 := rfl
  rw [h2, smul_smul, dividedPowerB, smul_smul, qFactorial_two]
  have hu := isUnit_q_pow_add_inv k t (C.d i)
  have hc : (-((Nat.choose 2 2 : ℕ) : ℤ)) = -1 := by norm_num
  rw [hc, zpow_neg_one]
  congr 1
  rw [mul_comm, ← mul_assoc, Ring.inverse_mul_cancel _ hu]
  ring

end OneLetter

section Triple

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)
  (t : k⟦X⟧)

/-- **Type `A₂`.**  For `a_ij = a_ji = -1` and the word `i, j, i`, the longest reduced word of
`𝔰𝔩₃`, with the roots `α_i`, `α_i + α_j`, `α_j` and the root vectors `E_i`,
`E_i E_j - v_i⁻¹ E_j E_i`, `E_j`, the monomial `E_n` is
`(u_i^{n_2} E_j^{n_2}) (u_j^{n_1} (E_i E_j - v_i⁻¹ E_j E_i)^{n_1}) (u_i^{n_0} E_i^{n_0})`, where
`u_l = v_l - v_l⁻¹`. -/
theorem normalizedPosMonomial_triple {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1)
    (h' : C.cartan j i = -1) (n : Fin 3 → ℕ) :
    normalizedPosMonomial k C t [i, j, i] n =
      ((((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ n 2 •
          E k C t j ^ n 2) *
        (((((q k t ^ C.d j : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d j)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ n 1 •
            (E k C t i * E k C t j -
              (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) • (E k C t j * E k C t i)) ^ n 1) *
          ((((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ n 0 •
            E k C t i ^ n 0)) := by
  have e0 := RootVectorSanity.uh_posRootVector_zero k C t i [j, i]
  have e1 := RootVectorSanity.uh_posRootVector_one k C t hij h [i]
  have e2 := RootVectorSanity.uh_posRootVector_two_of_cartan_eq_neg_one k C t hij h h'
  have hn : normalizedPosMonomial k C t [i, j, i] n =
      ((((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ n 2 •
          posRootVector k C t [i, j, i] ⟨2, by simp⟩ ^ n 2) *
        (((((q k t ^ C.d j : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d j)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ n 1 •
            posRootVector k C t [i, j, i] ⟨1, by simp⟩ ^ n 1) *
          ((((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ n 0 •
            posRootVector k C t [i, j, i] ⟨0, by simp⟩ ^ n 0)) := by
    rw [normalizedPosMonomial_eq_prod]
    simp [List.ofFn_succ]
  rw [hn, e0, e1, e2]

/-- **Type `A₂`.**  For `a_ij = a_ji = -1` and the word `i, j, i`, with the root vectors `F_i`,
`F_j F_i - v_i F_i F_j`, `F_j`, the monomial `F_n` is the product of the three elements
`(-1)^m v_l^{-m (m - 1)/2} F^(m)` for `F = F_j`, `F = F_j F_i - v_i F_i F_j`, `F = F_i` and
`m = n_2`, `n_1`, `n_0`, in this order. -/
theorem normalizedNegMonomial_triple {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1)
    (h' : C.cartan j i = -1) (n : Fin 3 → ℕ) :
    normalizedNegMonomial k C t [i, j, i] n =
      (((-1) ^ n 2 * (((q k t ^ C.d i) ^ (-((n 2).choose 2 : ℤ)) : k⟦X⟧ˣ) : k⟦X⟧)) •
          dividedPowerB (q k t ^ C.d i) (F k C t j) (n 2)) *
        ((((-1) ^ n 1 * (((q k t ^ C.d j) ^ (-((n 1).choose 2 : ℤ)) : k⟦X⟧ˣ) : k⟦X⟧)) •
            dividedPowerB (q k t ^ C.d j)
              (F k C t j * F k C t i -
                ((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) • (F k C t i * F k C t j)) (n 1)) *
          (((-1) ^ n 0 * (((q k t ^ C.d i) ^ (-((n 0).choose 2 : ℤ)) : k⟦X⟧ˣ) : k⟦X⟧)) •
            dividedPowerB (q k t ^ C.d i) (F k C t i) (n 0))) := by
  have e0 := RootVectorSanity.uh_negRootVector_zero k C t i [j, i]
  have e1 := RootVectorSanity.uh_negRootVector_one k C t hij h [i]
  have e2 := RootVectorSanity.uh_negRootVector_two_of_cartan_eq_neg_one k C t hij h h'
  have hn : normalizedNegMonomial k C t [i, j, i] n =
      (((-1) ^ n 2 * (((q k t ^ C.d i) ^ (-((n 2).choose 2 : ℤ)) : k⟦X⟧ˣ) : k⟦X⟧)) •
          dividedPowerB (q k t ^ C.d i) (negRootVector k C t [i, j, i] ⟨2, by simp⟩) (n 2)) *
        ((((-1) ^ n 1 * (((q k t ^ C.d j) ^ (-((n 1).choose 2 : ℤ)) : k⟦X⟧ˣ) : k⟦X⟧)) •
            dividedPowerB (q k t ^ C.d j) (negRootVector k C t [i, j, i] ⟨1, by simp⟩) (n 1)) *
          (((-1) ^ n 0 * (((q k t ^ C.d i) ^ (-((n 0).choose 2 : ℤ)) : k⟦X⟧ˣ) : k⟦X⟧)) •
            dividedPowerB (q k t ^ C.d i) (negRootVector k C t [i, j, i] ⟨0, by simp⟩) (n 0))) := by
    rw [normalizedNegMonomial_eq_prod]
    simp [List.ofFn_succ]
  rw [hn, e0, e1, e2]

end Triple

section VectorRep

variable (k : Type*) [CommRing k] [Algebra ℚ k] (t : k⟦X⟧)

/-- The Cartan integers of type `A₂`. -/
theorem typeA_two_cartan :
    (CartanDatum.typeA 2).cartan 0 1 = -1 ∧ (CartanDatum.typeA 2).cartan 1 0 = -1 := by
  constructor <;> simp [CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A]

/-- The vector representation of `U_h(𝔰𝔩₃)` on `k⟦X⟧³` exists: an algebra map to the `3 × 3`
matrices with `E_0 ↦ e_01`, `E_1 ↦ e_12`, `F_0 ↦ e_10`, `F_1 ↦ e_21`. -/
theorem exists_vectorRep :
    ∃ ρ : UhB k (CartanDatum.typeA 2) t →ₐ[k⟦X⟧] Matrix (Fin 3) (Fin 3) k⟦X⟧,
      ρ (E k (CartanDatum.typeA 2) t 0) = Matrix.single 0 1 1 ∧
        ρ (E k (CartanDatum.typeA 2) t 1) = Matrix.single 1 2 1 ∧
        ρ (F k (CartanDatum.typeA 2) t 0) = Matrix.single 1 0 1 ∧
        ρ (F k (CartanDatum.typeA 2) t 1) = Matrix.single 2 1 1 :=
  ⟨vectorRepA2 k t, vectorRepA2_E_zero k t, vectorRepA2_E_one k t, vectorRepA2_F_zero k t,
    vectorRepA2_F_one k t⟩

/-- **The order of the factors of `E_n`.**  In the vector representation of `U_h(𝔰𝔩₃)` the
monomial `E_n` of the longest word `0, 1, 0` at `n = (1, 0, 1)`, the product
`(v - v⁻¹)² E_1 E_0` in decreasing order of the positions, acts by `0`, as `e_12 e_01 = 0`; the
product `E_0 E_1` in the other order acts by `e_02`.  At `n = (0, 1, 0)` it acts by
`(v - v⁻¹) e_02`. -/
theorem map_normalizedPosMonomial_typeA2
    (ρ : UhB k (CartanDatum.typeA 2) t →ₐ[k⟦X⟧] Matrix (Fin 3) (Fin 3) k⟦X⟧)
    (hE0 : ρ (E k (CartanDatum.typeA 2) t 0) = Matrix.single 0 1 1)
    (hE1 : ρ (E k (CartanDatum.typeA 2) t 1) = Matrix.single 1 2 1) :
    ρ (normalizedPosMonomial k (CartanDatum.typeA 2) t [0, 1, 0] ![1, 0, 1]) = 0 ∧
      ρ (normalizedPosMonomial k (CartanDatum.typeA 2) t [0, 1, 0] ![0, 1, 0]) =
        (((q k t : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
          (Matrix.single 0 2 1 : Matrix (Fin 3) (Fin 3) k⟦X⟧) := by
  have hd : ∀ i, (CartanDatum.typeA 2).d i = 1 := fun _ => rfl
  constructor
  · rw [normalizedPosMonomial_triple k _ t (by decide) (typeA_two_cartan).1 (typeA_two_cartan).2]
    simp [hd, hE0, hE1]
  · rw [normalizedPosMonomial_triple k _ t (by decide) (typeA_two_cartan).1 (typeA_two_cartan).2]
    simp [hd, hE0, hE1]

/-- **The order of the factors of `F_n`.**  In the vector representation of `U_h(𝔰𝔩₃)` the
monomial `F_n` of the longest word `0, 1, 0` at `n = (1, 0, 1)`, the product `F_1 F_0` in
decreasing order of the positions, acts by `e_21 e_10 = e_20`; the product `F_0 F_1` in the
other order acts by `0`.  At `n = (0, 1, 0)` it acts by `-e_20`. -/
theorem map_normalizedNegMonomial_typeA2
    (ρ : UhB k (CartanDatum.typeA 2) t →ₐ[k⟦X⟧] Matrix (Fin 3) (Fin 3) k⟦X⟧)
    (hF0 : ρ (F k (CartanDatum.typeA 2) t 0) = Matrix.single 1 0 1)
    (hF1 : ρ (F k (CartanDatum.typeA 2) t 1) = Matrix.single 2 1 1) :
    ρ (normalizedNegMonomial k (CartanDatum.typeA 2) t [0, 1, 0] ![1, 0, 1]) =
        Matrix.single 2 0 1 ∧
      ρ (normalizedNegMonomial k (CartanDatum.typeA 2) t [0, 1, 0] ![0, 1, 0]) =
        -Matrix.single 2 0 1 := by
  have hd : ∀ i, (CartanDatum.typeA 2).d i = 1 := fun _ => rfl
  constructor
  · rw [normalizedNegMonomial_triple k _ t (by decide) (typeA_two_cartan).1 (typeA_two_cartan).2]
    simp [hd, hF0, hF1, dividedPower_one, dividedPower_zero]
  · rw [normalizedNegMonomial_triple k _ t (by decide) (typeA_two_cartan).1 (typeA_two_cartan).2]
    simp [hd, hF0, hF1, dividedPower_one, dividedPower_zero]

end VectorRep

section Weight

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)
  (t : k⟦X⟧)

omit [DecidableEq I] in
/-- A product in decreasing order of elements of `U_h(𝔤)` of weights `μ_r`, for the adjoint
action of the Cartan generators, has weight `∑ r, μ_r`. -/
theorem prod_reverse_ofFn_mem_uhWeightSpace {l : ℕ} (μ : Fin l → I →₀ ℤ) (x : Fin l → UhB k C t)
    (hx : ∀ r, x r ∈ RootVectorSanity.uhWeightSpace k C t (μ r)) :
    (List.ofFn x).reverse.prod ∈ RootVectorSanity.uhWeightSpace k C t (∑ r, μ r) := by
  have h := SetLike.list_prod_map_mem_graded (A := RootVectorSanity.uhWeightSpace k C t)
    (List.finRange l).reverse μ x (fun j _ => hx j)
  rw [List.map_reverse, List.map_reverse, ← List.ofFn_eq_map, ← List.ofFn_eq_map,
    List.sum_reverse, List.sum_ofFn] at h
  exact h

/-- **The degree of `E_n`.**  For the grading of `U_h(𝔤)` by the root lattice, the monomial `E_n`
has the degree `∑ r, n_r γ_r`, where `γ_r` is the root of `w` at position `r`: for every `i`,
`H_i E_n - E_n H_i = ⟨α_i^∨, ∑ r, n_r γ_r⟩ E_n`, with `⟨α_i^∨, γ⟩ = ∑_j γ_j a_ij`. -/
theorem H_mul_normalizedPosMonomial_sub (w : List I) (n : Fin w.length → ℕ) (i : I) :
    H k C t i * normalizedPosMonomial k C t w n - normalizedPosMonomial k C t w n * H k C t i =
      ((∑ r, n r • C.wordRoot w r).sum fun j m => m * C.cartan i j) •
        normalizedPosMonomial k C t w n := by
  have h : normalizedPosMonomial k C t w n ∈
      RootVectorSanity.uhWeightSpace k C t (∑ r, n r • C.wordRoot w r) := by
    rw [normalizedPosMonomial_eq_prod]
    exact prod_reverse_ofFn_mem_uhWeightSpace k C t _ _ fun r =>
      Submodule.smul_mem _ _ (SetLike.pow_mem_graded (n r)
        (fun i => RootVectorSanity.uh_posRootVector_weight k C t w r i))
  exact h i

/-- **The degree of `F_n`.**  The monomial `F_n` has the degree `-∑ r, n_r γ_r`: for every `i`,
`H_i F_n - F_n H_i = -⟨α_i^∨, ∑ r, n_r γ_r⟩ F_n`. -/
theorem H_mul_normalizedNegMonomial_sub (w : List I) (n : Fin w.length → ℕ) (i : I) :
    H k C t i * normalizedNegMonomial k C t w n - normalizedNegMonomial k C t w n * H k C t i =
      ((-∑ r, n r • C.wordRoot w r).sum fun j m => m * C.cartan i j) •
        normalizedNegMonomial k C t w n := by
  have hF : ∀ r, negRootVector k C t w r ∈
      RootVectorSanity.uhWeightSpace k C t (-C.wordRoot w r) := fun r i => by
    rw [RootVectorSanity.uh_negRootVector_weight, Finsupp.sum_neg_index (fun _ => by simp)]
    congr 1
    simp [Finsupp.sum]
  have h : normalizedNegMonomial k C t w n ∈
      RootVectorSanity.uhWeightSpace k C t (-∑ r, n r • C.wordRoot w r) := by
    rw [normalizedNegMonomial_eq_prod, ← Finset.sum_neg_distrib]
    refine prod_reverse_ofFn_mem_uhWeightSpace k C t _ _ fun r => ?_
    rw [← smul_neg, dividedPowerB]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (SetLike.pow_mem_graded (n r) (hF r)))
  exact h i

end Weight

section Source

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [Field k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧)

/-- **The source's own form.**  Over a field of characteristic zero, for a Cartan datum of
finite type and a parameter `t` with nonzero constant coefficient, as `t = 1/2`, there are
automorphisms `T_i` of the algebra `U_h(𝔤)` with Lusztig's values on the generators, and for
every word `w` the monomials are formed with the root vectors
`T_{w_0} ⋯ T_{w_{r-1}} (E_{w_r})`, `T_{w_0} ⋯ T_{w_{r-1}} (F_{w_r})` of the source: `E_n` is the
product in decreasing order of `r` of the
`(v_r - v_r⁻¹)^{n_r} (T_{w_0} ⋯ T_{w_{r-1}} (E_{w_r}))^{n_r}` and `F_n` that of the
`(-1)^{n_r} v_r^{-n_r (n_r - 1)/2} (T_{w_0} ⋯ T_{w_{r-1}} (F_{w_r}))^(n_r)`. -/
theorem exists_isUhBraidFamily_normalized_eq_prod (hC : C.IsFiniteType)
    (ht : constantCoeff t ≠ 0) :
    ∃ T : I → UhB k C t ≃ₐ[k⟦X⟧] UhB k C t,
      RootVectorSanity.IsUhBraidFamily k C t
          (fun i => (T i : UhB k C t →ₐ[k⟦X⟧] UhB k C t)) ∧
        ∀ (w : List I) (n : Fin w.length → ℕ),
          normalizedPosMonomial k C t w n =
              (List.ofFn fun r : Fin w.length =>
                ((((q k t ^ C.d (w.get r) : k⟦X⟧ˣ) : k⟦X⟧) -
                    (((q k t ^ C.d (w.get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ n r) •
                  (w.take r).foldr (fun i x => T i x) (E k C t (w.get r)) ^ n r).reverse.prod ∧
            normalizedNegMonomial k C t w n =
              (List.ofFn fun r : Fin w.length =>
                ((-1) ^ n r *
                    (((q k t ^ C.d (w.get r)) ^ (-((n r).choose 2 : ℤ)) : k⟦X⟧ˣ) : k⟦X⟧)) •
                  dividedPowerB (q k t ^ C.d (w.get r))
                    ((w.take r).foldr (fun i x => T i x) (F k C t (w.get r)))
                    (n r)).reverse.prod := by
  obtain ⟨T, hT, -, hw⟩ :=
    RootVectorSanity.exists_isUhBraidFamily_uh_rootVector_eq_foldr k C t hC ht
  refine ⟨T, hT, fun w n => ⟨?_, ?_⟩⟩
  · rw [normalizedPosMonomial_eq_prod]
    congr 3
    funext r
    rw [(hw w r).1]
  · rw [normalizedNegMonomial_eq_prod]
    congr 3
    funext r
    rw [(hw w r).2]

end Source

section NonExamples

/-- **The normalisation of `E_n` matters.**  In rank one over `ℚ`, for every parameter, the
monomial `E_n` at `n = 1`, which is `(v - v⁻¹) E`, is not the monomial `E^(n) = E` in the divided
powers: in the vector representation `E` acts by a matrix with an entry `1`, and
`v - v⁻¹` is a multiple of `h`. -/
theorem normalizedPosMonomial_ne_posDividedMonomial (C : CartanDatum Unit) (t : ℚ⟦X⟧) :
    normalizedPosMonomial ℚ C t [()] ![1] ≠ posDividedMonomial ℚ C t [()] ![1] := by
  intro h
  have h1 : posDividedMonomial ℚ C t [()] ![1] = E ℚ C t () := by
    have h' : posDividedMonomial ℚ C t [()] ![1] =
        dividedPowerB (q ℚ t ^ C.d ())
          (rootVectorE (q ℚ t) C (E ℚ C t) (F ℚ C t)
            (fun i => ((K ℚ C t i : (UhB ℚ C t)ˣ) : UhB ℚ C t))
            (fun i => (((K ℚ C t i)⁻¹ : (UhB ℚ C t)ˣ) : UhB ℚ C t)) [()] ⟨0, Nat.succ_pos _⟩) 1 *
          1 := rfl
    rw [h', mul_one, rootVectorE_cons_zero, dividedPower_one]
  rw [normalizedPosMonomial_singleton_one, h1] at h
  have h2 := congrArg (fun x => rankOneRep ℚ C t x 0 1) h
  simp only [map_smul, rankOneRep_E, Matrix.smul_apply, smul_eq_mul] at h2
  have h4 : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧) 0 1 = 1 := rfl
  rw [h4, mul_one] at h2
  have h5 := congrArg constantCoeff h2
  rw [constantCoeff_q_pow_sub_inv ℚ t (C.d ()), map_one] at h5
  exact zero_ne_one h5

/-- **The normalisation of `F_n` matters.**  In rank one over `ℚ` the monomial `F_n` at `n = 1`,
which is `-F`, is not the monomial `F^(n) = F` in the divided powers. -/
theorem normalizedNegMonomial_ne_negDividedMonomial (C : CartanDatum Unit) (t : ℚ⟦X⟧) :
    normalizedNegMonomial ℚ C t [()] ![1] ≠ negDividedMonomial ℚ C t [()] ![1] := by
  intro h
  have h1 : negDividedMonomial ℚ C t [()] ![1] = F ℚ C t () := by
    have h' : negDividedMonomial ℚ C t [()] ![1] =
        dividedPowerB (q ℚ t ^ C.d ())
          (rootVectorF (q ℚ t) C (E ℚ C t) (F ℚ C t)
            (fun i => ((K ℚ C t i : (UhB ℚ C t)ˣ) : UhB ℚ C t))
            (fun i => (((K ℚ C t i)⁻¹ : (UhB ℚ C t)ˣ) : UhB ℚ C t)) [()] ⟨0, Nat.succ_pos _⟩) 1 *
          1 := rfl
    rw [h', mul_one, rootVectorF_cons_zero, dividedPower_one]
  rw [normalizedNegMonomial_singleton_one, h1] at h
  have h2 := congrArg (fun x => constantCoeff (rankOneRep ℚ C t x 1 0)) h
  simp only [map_neg, rankOneRep_F, Matrix.neg_apply] at h2
  norm_num at h2

end NonExamples

end NormalizedPBWParts

end UhB

end QuantumGroup
