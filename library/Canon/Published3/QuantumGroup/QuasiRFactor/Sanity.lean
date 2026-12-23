/-
Tests of the factors of the quasi-R-matrix.
-/
import Canon.Published3.QuantumGroup.QuasiRFactor
import Canon.Lemmas.Crystal.Sl2String
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.FunctionAlgebra.SlTwo
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.RMatrix.QExpDivided
import Canon.Lemmas.QuantumGroup.RMatrix.RankOne
import Canon.Lemmas.QuantumGroup.RootVectorValues

/-!
# Tests of the factors of the quasi-R-matrix

* Where `E_β ⊗ F_β` acts nilpotently the factor is a finite sum with the known coefficients.
* The rank-one quasi-R-matrix intertwines two coproducts.
* On the tensor square of the vector representation of quantum `sl₂` it is `1 + (q - q⁻¹) E ⊗ F`.
-/

noncomputable section

namespace Published3.QuantumGroup.QuasiRFactorSanity

open _root_.QuantumGroup
open scoped TensorProduct

variable {k : Type*} [Field k] (q : kˣ) {I : Type*} [DecidableEq I] (C : CartanDatum I)
  {A : Type*} [Ring A] [Algebra k A] [TopologicalSpace A]
  (φ : Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C) →ₐ[k] A)

/-- Value: where `E_β ⊗ F_β` acts nilpotently and the quantum factorials do not vanish, the factor
is the finite sum of the `q_β^(n (n - 1) / 2) (q_β - q_β⁻¹)^n / [n]! E_β^n ⊗ F_β^n`. -/
theorem quasiRFactor_eq_sum (w : List I) (r : Fin w.length) {N : ℕ}
    (hN : φ (Uq.posRootVector k q C w r ⊗ₜ Uq.negRootVector k q C w r) ^ N = 0)
    (hq : ∀ n < N, qFactorial (q ^ C.d (w.get r)) n ≠ 0) :
    quasiRFactor q C w r φ = ∑ n ∈ Finset.range N,
      ((((q ^ C.d (w.get r)) ^ n.choose 2 : kˣ) : k) *
          (((q ^ C.d (w.get r) : kˣ) : k) - ((q ^ C.d (w.get r))⁻¹ : kˣ)) ^ n /
            qFactorial (q ^ C.d (w.get r)) n) •
        φ ((Uq.posRootVector k q C w r ^ n) ⊗ₜ (Uq.negRootVector k q C w r ^ n)) := by
  refine (tsum_eq_sum (s := Finset.range N) fun m hm => ?_).trans
    (Finset.sum_congr rfl fun n hn => ?_)
  · rw [smul_pow, pow_eq_zero_of_le (by simpa using hm) hN, smul_zero, mul_zero]
  · have h1 := hq n (Finset.mem_range.mp hn)
    rw [qFactorial_eq_pow_choose_mul_prod] at h1 ⊢
    have h2 : (((q ^ C.d (w.get r)) ^ 2)⁻¹ : kˣ) = (q ^ C.d (w.get r)) ^ (-2 : ℤ) := by
      rw [zpow_neg]; rfl
    have h3 : ∀ a : k, a ≠ 0 → Ring.inverse (algebraMap k A a) = algebraMap k A a⁻¹ :=
      fun a ha => Ring.inverse_unit (Units.map (algebraMap k A).toMonoidHom (Units.mk0 a ha))
    rw [h2, h3 _ (right_ne_zero_of_mul h1), ← Algebra.smul_def, smul_pow, smul_smul, ← map_pow,
      Algebra.TensorProduct.tmul_pow, mul_div_mul_left _ _ (left_ne_zero_of_mul h1),
      div_eq_inv_mul]

variable {q C}

omit [TopologicalSpace A] in
/-- The relation for a sum over `n < N` that follows from the relations of its terms. -/
private theorem intertwine_sum {x y y' : A} {t : ℕ → A} {N : ℕ} (h0 : t 0 = 1) (hN : t N = 0)
    (h : ∀ n, x * t (n + 1) + y * t n = t (n + 1) * x + t n * y') :
    (x + y) * ∑ n ∈ Finset.range N, t n = (∑ n ∈ Finset.range N, t n) * (x + y') := by
  have h1 := Finset.sum_congr (rfl : Finset.range N = _) fun n _ => h n
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at h1
  have h2 : ∑ n ∈ Finset.range N, t (n + 1) = ∑ n ∈ Finset.range N, t n - 1 := by
    rw [eq_sub_iff_add_eq, ← h0, ← Finset.sum_range_succ', Finset.sum_range_succ, hN, add_zero]
  rw [h2, mul_sub, sub_mul, mul_one, one_mul, sub_add_eq_add_sub, sub_add_eq_add_sub] at h1
  rw [add_mul, mul_add]
  exact sub_left_injective h1

/-- Property: the rank-one quasi-R-matrix `Θ` of the simple root `α_i` intertwines two coproducts,
which send `E_i` to `1 ⊗ E_i + E_i ⊗ K_i^{±1}`, `F_i` to `F_i ⊗ 1 + K_i^{∓1} ⊗ F_i` and `K_μ` to
`K_μ ⊗ K_μ`. -/
theorem quasiRFactor_intertwines (i : I) {N : ℕ}
    (hN : φ (Uq.E k q _ i ⊗ₜ Uq.F k q _ i) ^ N = 0) (hq : ∀ m : ℤ, m ≠ 0 → q ^ m ≠ 1) :
    φ (1 ⊗ₜ Uq.E k q _ i + Uq.E k q _ i ⊗ₜ Uq.K k q _ (-Finsupp.single i 1)) *
          quasiRFactor q C [i] 0 φ =
        quasiRFactor q C [i] 0 φ *
          φ (1 ⊗ₜ Uq.E k q _ i + Uq.E k q _ i ⊗ₜ Uq.K k q _ (Finsupp.single i 1)) ∧
      φ (Uq.F k q _ i ⊗ₜ 1 + Uq.K k q _ (Finsupp.single i 1) ⊗ₜ Uq.F k q _ i) *
          quasiRFactor q C [i] 0 φ =
        quasiRFactor q C [i] 0 φ *
          φ (Uq.F k q _ i ⊗ₜ 1 + Uq.K k q _ (-Finsupp.single i 1) ⊗ₜ Uq.F k q _ i) ∧
      ∀ μ, φ (Uq.K k q _ μ ⊗ₜ Uq.K k q _ μ) * quasiRFactor q C [i] 0 φ =
        quasiRFactor q C [i] 0 φ * φ (Uq.K k q _ μ ⊗ₜ Uq.K k q _ μ) := by
  set p : kˣ := q ^ C.d i with hp
  have hp1 : ∀ m : ℤ, m ≠ 0 → p ^ m ≠ 1 := fun m hm => by
    rw [hp, ← zpow_natCast, ← zpow_mul]
    exact hq _ (mul_ne_zero (by exact_mod_cast (C.d_pos i).ne') hm)
  have hp2 : (p : k) - ((p⁻¹ : kˣ) : k) ≠ 0 := by
    simpa using Crystal.sub_inv_ne_zero_of_not_root hp1
  have hf : ∀ n, qFactorial p n ≠ 0 := Crystal.qFactorial_ne_zero_of_not_root hp1
  have hE : Uq.posRootVector k q C [i] 0 = Uq.E k q _ i := rootVectorE_cons_zero ..
  have hF : Uq.negRootVector k q C [i] 0 = Uq.F k q _ i := rootVectorF_cons_zero ..
  have hΘ := quasiRFactor_eq_sum q C φ [i] 0 (N := N) (by rwa [hE, hF]) fun n _ => hf n
  rw [hE, hF] at hΘ
  let a : ℕ → k := fun n => ((p ^ n.choose 2 : kˣ) : k) * ((p : k) - ((p⁻¹ : kˣ) : k)) ^ n /
    qFactorial p n
  let t : ℕ → A := fun n => a n • φ ((Uq.E k q _ i ^ n) ⊗ₜ (Uq.F k q _ i ^ n))
  change quasiRFactor q C [i] 0 φ = ∑ n ∈ Finset.range N, t n at hΘ
  have ha0 : ∀ n, a n = ((p : k) - ((p⁻¹ : kˣ) : k)) ^ n /
      ∏ j ∈ Finset.range n, ∑ l ∈ Finset.range (j + 1), ((p ^ (-2 : ℤ) : kˣ) : k) ^ l := fun n => by
    simp only [a]
    rw [qFactorial_eq_pow_choose_mul_prod, mul_div_mul_left _ _ (Units.ne_zero _)]
  have ha : ∀ n, a n = a (n + 1) * (((p : k) - ((p⁻¹ : kˣ) : k))⁻¹ *
      ∑ l ∈ Finset.range (n + 1), ((p ^ (-2 : ℤ) : kˣ) : k) ^ l) := fun n => by
    have h1 := hf (n + 1)
    rw [qFactorial_eq_pow_choose_mul_prod, Finset.prod_range_succ] at h1
    have h2 := left_ne_zero_of_mul (right_ne_zero_of_mul h1)
    have h3 := right_ne_zero_of_mul (right_ne_zero_of_mul h1)
    rw [ha0, ha0, Finset.prod_range_succ, pow_succ]
    field_simp
  let ι₁ : Uq k q (RootDatum.rootLattice C) →ₐ[k] A := φ.comp Algebra.TensorProduct.includeLeft
  let ι₂ : Uq k q (RootDatum.rootLattice C) →ₐ[k] A := φ.comp Algebra.TensorProduct.includeRight
  have hφ : ∀ x y, φ (x ⊗ₜ y) = ι₁ x * ι₂ y := fun x y => by
    simp [ι₁, ι₂, ← map_mul]
  have hc : ∀ x y, ι₁ x * ι₂ y = ι₂ y * ι₁ x := fun x y => by
    simp [ι₁, ι₂, ← map_mul]
  have h0 : t 0 = 1 := by simp [t, a, qFactorial_zero, ← Algebra.TensorProduct.one_def]
  have htN : t N = 0 := by
    simp only [t]
    rw [← Algebra.TensorProduct.tmul_pow, map_pow, hN, smul_zero]
  have hr : (RootDatum.rootLattice C).root i = Finsupp.single i 1 := LatticeDatum.rootLattice_root ..
  have hpr : q ^ (RootDatum.rootLattice C).pairing i (Finsupp.single i 1) = p ^ (2 : ℤ) := by
    rw [← hr, LatticeDatum.pairing_root, C.cartan_diag, hp, ← zpow_natCast, ← zpow_mul]
  have hKE := Uq.K_mul_E (k := k) (q := q) (R := RootDatum.rootLattice C) (Finsupp.single i 1) i
  have hKF := Uq.K_mul_F (k := k) (q := q) (R := RootDatum.rootLattice C) (Finsupp.single i 1) i
  have hKE' := Uq.K_mul_E (k := k) (q := q) (R := RootDatum.rootLattice C) (-Finsupp.single i 1) i
  have hKF' := Uq.K_mul_F (k := k) (q := q) (R := RootDatum.rootLattice C) (-Finsupp.single i 1) i
  have hEF := Uq.E_mul_F_sub (k := k) (q := q) (R := RootDatum.rootLattice C) i
  rw [map_neg] at hKE' hKF'
  rw [neg_neg] at hKF'
  rw [zpow_neg, hpr, ← zpow_neg] at hKE' hKF
  rw [hpr] at hKE hKF'
  rw [hr, sub_eq_iff_eq_add', ← hp] at hEF
  have hpp : ((p ^ (2 : ℤ) : kˣ) : k) * ((p ^ (-2 : ℤ) : kˣ) : k) = 1 := by
    rw [← Units.val_mul, ← zpow_add]
    simp
  have hFE : Uq.F k q _ i * Uq.E k q _ i = Uq.E k q _ i * Uq.F k q _ i +
      ((p : k) - ((p⁻¹ : kˣ) : k))⁻¹ •
        (Uq.K k q (RootDatum.rootLattice C) (-Finsupp.single i 1) -
          Uq.K k q _ (Finsupp.single i 1)) := by
    rw [hEF, add_assoc, ← smul_add, sub_add_sub_cancel, sub_self, smul_zero, add_zero]
  rw [hΘ]
  refine ⟨?_, ?_, fun μ => ?_⟩
  · have h := intertwine_sum h0 htN fun n => by
      simpa only [t, hφ] using rankOne_intertwine ι₁ ι₂ hc (a := a) hpp hEF hKF hKF' ha n
    simpa only [map_add, hφ, map_one, one_mul] using h
  · have h := intertwine_sum h0 htN fun n => by
      simpa only [t, hφ, hc] using
        rankOne_intertwine ι₂ ι₁ (fun x y => (hc y x).symm) (a := a) hpp hFE hKE' hKE ha n
    simpa only [map_add, hφ, map_one, mul_one, hc] using h
  · let R := RootDatum.rootLattice C
    have h : Commute (Uq.K k q R μ ⊗ₜ[k] Uq.K k q R μ) (Uq.E k q R i ⊗ₜ[k] Uq.F k q R i) := by
      rw [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul, Uq.K_mul_E, Uq.K_mul_F,
        TensorProduct.smul_tmul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
        Units.val_one, one_smul, Algebra.TensorProduct.tmul_mul_tmul]
    refine (Commute.sum_right _ _ _ fun n _ => ?_).eq
    simp only [t]
    rw [← Algebra.TensorProduct.tmul_pow]
    exact ((h.pow_right n).map φ).smul_right (a n)

/-- Value: on the tensor square of the vector representation of quantum `sl₂` the rank-one
quasi-R-matrix is `1 + (q - q⁻¹) E ⊗ F`. -/
theorem quasiRFactor_sl2 (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    [TopologicalSpace (Matrix (Fin 2) (Fin 2) k ⊗[k] Matrix (Fin 2) (Fin 2) k)] :
    quasiRFactor q (CartanDatum.typeA 1) [0] 0
        (Algebra.TensorProduct.map (SlTwoVector.matrixRep q hq) (SlTwoVector.matrixRep q hq)) =
      1 + ((q : k) - ((q⁻¹ : kˣ) : k)) • !![0, 1; 0, 0] ⊗ₜ !![0, 0; 1, 0] := by
  have hE : Uq.posRootVector k q (CartanDatum.typeA 1) [0] 0 = Uq.E k q _ 0 :=
    rootVectorE_cons_zero ..
  have hF : Uq.negRootVector k q (CartanDatum.typeA 1) [0] 0 = Uq.F k q _ 0 :=
    rootVectorF_cons_zero ..
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  rw [quasiRFactor_eq_sum (N := 2)]
  · simp [Finset.sum_range_succ, hE, hF, hd, SlTwoVector.matrixRep_E, SlTwoVector.matrixRep_F,
      Algebra.TensorProduct.one_def]
  · rw [hE, hF, Algebra.TensorProduct.map_tmul, SlTwoVector.matrixRep_E, SlTwoVector.matrixRep_F,
      Algebra.TensorProduct.tmul_pow]
    have h : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k) ^ 2 = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [pow_two]
    rw [h, TensorProduct.zero_tmul]
  · intro n hn
    interval_cases n <;> simp

/-- Non-example: for quantum `sl₂` and `q² ≠ 1` the rank-one quasi-R-matrix is not `1`. -/
theorem quasiRFactor_sl2_ne_one (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    [TopologicalSpace (Matrix (Fin 2) (Fin 2) k ⊗[k] Matrix (Fin 2) (Fin 2) k)] :
    quasiRFactor q (CartanDatum.typeA 1) [0] 0
        (Algebra.TensorProduct.map (SlTwoVector.matrixRep q hq) (SlTwoVector.matrixRep q hq)) ≠
      1 := by
  intro h
  rw [quasiRFactor_sl2, add_eq_left, smul_eq_zero] at h
  rcases h with h | h
  · exact hq 2 two_ne_zero (Units.ext (by
      rw [Units.val_inv_eq_inv_val, sub_eq_zero] at h
      rw [pow_two, Units.val_mul]
      nth_rewrite 2 [h]
      rw [mul_inv_cancel₀ q.ne_zero, Units.val_one]))
  · have h1 := congrArg (LinearMap.mul' k (Matrix (Fin 2) (Fin 2) k)) h
    have h2 := congrFun (congrFun h1 0) 0
    simp at h2

end Published3.QuantumGroup.QuasiRFactorSanity

end
