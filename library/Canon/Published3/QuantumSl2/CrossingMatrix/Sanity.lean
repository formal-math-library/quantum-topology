/-
Tests for the crossing matrices of quantum `sl₂`.
-/
import Canon.Published3.QuantumSl2.CrossingMatrix
import Canon.Lemmas.QuantumGroup.LusztigSerre
import Canon.Lemmas.QuantumSl2.BraidingWeyl
import Canon.Lemmas.Tilting.RankOneDual
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the crossing matrices of quantum `sl₂`

* Values at the unit `A = 3` of the integers modulo `7`, where `q = 2` and `q⁻¹ = 4`: the
  coefficients of orders `0`, `1`, `2` (`coeff_values`), some Cartan exponents
  (`cartanExponent_values`), the R-matrix on `V₁ ⊗ V₁` (`matrix_fundamental`) and two entries on
  `V₂ ⊗ V₁` and `V₂ ⊗ V₂` (`matrix_two`).
* The coefficient is that of the R-matrix of the weight modules, up to the two divided powers
  (`coeff_eq_qExpCoeff`), and the Cartan exponent is the product of the weights
  (`cartanExponent_eq_wt`).
* For `ε = 1` the matrix is that of the R-matrix `QuantumSl2.WeightModuleB.rMatrix` on the modules
  of highest weights `N` and `M`, in the basis of the divided powers (`matrix_mul_qFactorial`).
* For `ε = -1` it is the inverse matrix (`matrix_one_mul_matrix_neg_one`).
* Followed by the flip, the R-matrix on `V₁ ⊗ V₁` satisfies the skein relation
  `A σ - A⁻¹ σ⁻¹ = A² - A⁻²` (`skein`).
* Followed by the flip, the R-matrix on `V_N ⊗ V_N` is the matrix that Murakami and Murakami print,
  in the basis of the vectors `A ^ (-i ^ 2) f_{N - i}` (`murakamiEntry_eq`).
-/

namespace Published3.SlTwoCrossing.Sanity

open QuantumGroup QuantumSl2 QuantumSl2.WeightModuleB

/-- The unit `3` of the integers modulo `7`; its square is `2`, and the inverse of that is `4`. -/
def three : (ZMod 7)ˣ :=
  ⟨3, 5, by decide, by decide⟩

/-- The coefficients of orders `0`, `1` and `2`, for both signs. -/
theorem coeff_values :
    (coeff three 1 0 = 1 ∧ coeff three 1 1 = 2 - 4 ∧
      coeff three 1 2 = 2 * (2 - 4) ^ 2 * (2 + 4)) ∧
      coeff three (-1) 0 = 1 ∧ coeff three (-1) 1 = 4 - 2 ∧
        coeff three (-1) 2 = 4 * (4 - 2) ^ 2 * (2 + 4) := by
  decide

/-- The weights of `V₁` are `1` and `-1`; those of `V₂` are `2`, `0`, `-2`, those of `V₃` are `3`,
`1`, `-1`, `-3`. -/
theorem cartanExponent_values :
    (cartanExponent 1 1 1 0 0 = 1 ∧ cartanExponent 1 1 1 0 1 = -1 ∧ cartanExponent 1 1 1 1 0 = -1 ∧
      cartanExponent 1 1 1 1 1 = 1) ∧
      cartanExponent 1 2 3 0 3 = -6 ∧ cartanExponent 1 2 3 1 1 = 0 ∧
        cartanExponent (-1) 2 3 2 1 = 2 := by
  decide

/-- The R-matrix on `V₁ ⊗ V₁`: it multiplies `f₀ ⊗ f₀` and `f₁ ⊗ f₁` by `A`, multiplies `f₀ ⊗ f₁`
by `A⁻¹`, and sends `f₁ ⊗ f₀` to `A⁻¹ f₁ ⊗ f₀ + A⁻¹ (q - q⁻¹) f₀ ⊗ f₁`. -/
theorem matrix_fundamental :
    ∀ i' j' i j : Fin 2, matrix three 1 1 1 (i', j') (i, j) =
      if i' = i ∧ j' = j then (if i = j then 3 else 5)
      else if i' = 0 ∧ j' = 1 ∧ i = 1 ∧ j = 0 then 5 * (2 - 4) else 0 := by
  decide

/-- Under the R-matrix on `V₂ ⊗ V₁` the coefficient of `f₀ ⊗ f₁` in the image of `f₁ ⊗ f₀` is
`A⁻² (q - q⁻¹) (q + q⁻¹)`; on `V₂ ⊗ V₂` the coefficient of `f₀ ⊗ f₂` in the image of `f₂ ⊗ f₀` is
`A⁻⁴ q (q - q⁻¹)² (q + q⁻¹)`. -/
theorem matrix_two :
    matrix three 1 2 1 (0, 1) (1, 0) = 4 * (2 - 4) * (2 + 4) ∧
      matrix three 1 2 2 (0, 2) (2, 0) = 2 * 2 * (2 - 4) ^ 2 * (2 + 4) := by
  decide

/-- The skein relation of the R-matrix on `V₁ ⊗ V₁`, followed by the flip. -/
theorem skein :
    ∀ p p' : Fin 2 × Fin 2,
      3 * matrix three 1 1 1 p.swap p' - 5 * matrix three (-1) 1 1 p p'.swap =
        if p = p' then 2 - 4 else 0 := by
  decide

/-- On `V₂ ⊗ V₂` the two matrices are inverse to each other. -/
theorem inverse_two :
    ∀ p p' : Fin 3 × Fin 3, (matrix three 1 2 2 * matrix three (-1) 2 2) p p' =
      if p = p' then 1 else 0 := by
  decide

section Field

variable {k : Type*} [Field k]

/-- The coefficient of `E^(k) ⊗ F^(k)` comes from that of `E ^ k ⊗ F ^ k`. -/
theorem coeff_eq_qExpCoeff (s : kˣ) {r : ℕ} (h : qFactorial (s ^ 2) r ≠ 0) :
    coeff s 1 r = qExpCoeff (s ^ 2) r * lam (s ^ 2) ^ r * qFactorial (s ^ 2) r ^ 2 := by
  rw [qExpCoeff_eq]
  simp only [coeff, lam, Units.val_one, zpow_one, zpow_neg]
  field_simp

/-- The Cartan exponent is the product of the weights. -/
theorem cartanExponent_eq_wt (v : kˣ) (N M : ℕ) (i : Fin (N + 1)) (j : Fin (M + 1)) :
    cartanExponent 1 N M i j = (weylModule v N).wt i * (weylModule v M).wt j := by
  simp [cartanExponent, weylModule]

/-- The product of the quantum integers of `m + r, m + r - 1, …, m + 1`. -/
theorem prod_qInt_mul_qFactorial (v : kˣ) (m r : ℕ) :
    (∏ t ∈ Finset.range r, qInt v ((m + (r - (t + 1)) : ℕ) + 1 : ℤ)) * qFactorial v m =
      qFactorial v (m + r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ', ← add_assoc, qFactorial_succ, ← ih]
    simp
    ring

/-- The powers of `E` on the module of highest weight `N`, in the basis of the
`F ^ i v₀ / [i]!`. -/
theorem E_pow_apply (v : kˣ) {N r : ℕ} (i' i : Fin (N + 1)) (h : (i : ℕ) = i' + r) :
    ((weylModule v N).E ^ r) i' i * qFactorial v (N - i) = qFactorial v (N - i') := by
  have hi := i.is_le
  rw [weylModule_E_pow_apply, if_pos h]
  have hb := qBinomial_mul_qFactorial v (show r ≤ N - i' by omega)
  rw [show N - (i' : ℕ) - r = N - i by omega] at hb
  linear_combination hb

/-- The entries of the R-matrix on two modules given by their highest weights. -/
theorem rMatrix_weylModule_apply (s : kˣ) (N M : ℕ) (i' i : Fin (N + 1)) (j' j : Fin (M + 1)) :
    rMatrix (weylModule (s ^ 2) N) (weylModule (s ^ 2) M) (i', j') (i, j) =
      ((s ^ (((N : ℤ) - 2 * (i' : ℕ)) * ((M : ℤ) - 2 * (j' : ℕ))) : kˣ) : k) *
        ∑ r ∈ Finset.range (N + 1), qExpCoeff (s ^ 2) r * lam (s ^ 2) ^ r *
          (((weylModule (s ^ 2) N).E ^ r) i' i *
            if (j' : ℕ) = j + r then qFactorial (s ^ 2) r * qBinomial (s ^ 2) j' r else 0) := by
  refine (rMatrix_apply _ _ _ _).trans (congrArg₂ (· * ·) rfl ?_)
  have hcard : Fintype.card (weylModule (s ^ 2) N).ι = N + 1 := Fintype.card_fin (N + 1)
  rw [theta_def, qExp_smul_kronecker, Matrix.sum_apply, hcard]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
  exact congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) rfl (weylModule_F_pow_apply _ _ _ _ _))

/-- The matrix for `ε = 1` is the matrix of the R-matrix in the basis of the vectors
`F ^ i v₀ / [i]!`, which is the basis of `weylModule`. -/
theorem matrix_mul_qFactorial (s : kˣ) {N M : ℕ} (hN : qFactorial (s ^ 2) N ≠ 0)
    (i' i : Fin (N + 1)) (j' j : Fin (M + 1)) :
    matrix s 1 N M (i', j') (i, j) =
      rMatrix (weylModule (s ^ 2) N) (weylModule (s ^ 2) M) (i', j') (i, j) := by
  rw [rMatrix_weylModule_apply]
  by_cases h : (i' : ℕ) ≤ i ∧ (i' : ℕ) + j' = i + j
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h.1
    have hj : (j' : ℕ) = j + r := by omega
    have hi := i.is_le
    have hr0 := qFactorial_ne_zero_of_le (s ^ 2) (show r ≤ N by omega) hN
    rw [Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr (by omega))]
    · rw [matrix, if_pos ⟨Fin.le_def.mpr h.1, h.2⟩, if_pos hj,
        show (i : ℕ) - i' = r by omega, coeff_eq_qExpCoeff s hr0, weylModule_E_pow_apply,
        if_pos hr, if_pos rfl, cartanExponent]
      simp only [Units.val_one, one_mul]
      ring
    · intro r' _ hr'
      rw [if_neg (by omega), mul_zero, mul_zero]
  · rw [matrix, if_neg (fun h' => h ⟨Fin.le_def.mp h'.1, h'.2⟩), Finset.sum_eq_zero, mul_zero]
    intro r _
    by_cases hj : (j' : ℕ) = j + r
    · rw [weylModule_E_pow_apply, if_neg (by omega), zero_mul, mul_zero]
    · rw [if_neg hj, mul_zero, mul_zero]

end Field

section Inverse

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The product of the coefficient for `ε = 1` with that for `ε = -1`, of orders `k` and `m`. -/
theorem coeff_mul_coeff {k m n : ℕ} (h : k + m = n + 1) :
    coeff A 1 k * coeff A (-1) m * qBinomial (A ^ 2) (n + 1) k ^ 2 =
      (((A ^ 2)⁻¹ : Rˣ) - ((A ^ 2 : Rˣ) : R)) ^ (n + 1) * qFactorial (A ^ 2) (n + 1) *
        (((A ^ 2)⁻¹ : Rˣ) : R) ^ (n + 1).choose 2 *
          (qBinomial (A ^ 2) (n + 1) k * (-(((A ^ 2 : Rˣ) : R) ^ n)) ^ k) := by
  have hf := qBinomial_mul_qFactorial (A ^ 2) (show k ≤ n + 1 by omega)
  rw [show n + 1 - k = m by omega] at hf
  have hu : ((A ^ 2 : Rˣ) : R) * (((A ^ 2)⁻¹ : Rˣ) : R) = 1 := Units.mul_inv _
  have hc : k.choose 2 + (n + 1).choose 2 = n * k + m.choose 2 := by
    have h₂ : 2 * k.choose 2 = k * (k - 1) := by
      rw [Nat.choose_two_right, Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self k)]
    rw [← h, choose_two_add]
    rcases k with _ | k
    · simp
    · obtain rfl : n = k + m := by omega
      rw [Nat.add_sub_cancel] at h₂
      linarith [h₂, add_mul k m (k + 1), add_mul k 1 m, mul_comm m (k + 1), mul_comm k (k + 1)]
  have e₁ : coeff A 1 k = ((A ^ 2 : Rˣ) : R) ^ k.choose 2 *
      (((A ^ 2 : Rˣ) : R) - (((A ^ 2)⁻¹ : Rˣ) : R)) ^ k * qFactorial (A ^ 2) k := by
    simp [coeff]
  have e₂ : coeff A (-1) m = (((A ^ 2)⁻¹ : Rˣ) : R) ^ m.choose 2 *
      ((((A ^ 2)⁻¹ : Rˣ) : R) - ((A ^ 2 : Rˣ) : R)) ^ m * qFactorial (A ^ 2) m := by
    simp [coeff]
  rw [e₁, e₂, ← hf]
  generalize ((A ^ 2 : Rˣ) : R) = u at *
  generalize (((A ^ 2)⁻¹ : Rˣ) : R) = w at *
  have hp : u ^ k.choose 2 * w ^ m.choose 2 = w ^ (n + 1).choose 2 * u ^ (n * k) := by
    calc u ^ k.choose 2 * w ^ m.choose 2
        = u ^ k.choose 2 * w ^ m.choose 2 * (u * w) ^ (n + 1).choose 2 := by
          rw [hu, one_pow, mul_one]
      _ = u ^ (k.choose 2 + (n + 1).choose 2) * w ^ m.choose 2 * w ^ (n + 1).choose 2 := by ring
      _ = w ^ (n + 1).choose 2 * u ^ (n * k) * (u * w) ^ m.choose 2 := by rw [hc]; ring
      _ = w ^ (n + 1).choose 2 * u ^ (n * k) := by rw [hu, one_pow, mul_one]
  have hk : (u - w) ^ k = (-1) ^ k * (w - u) ^ k := by rw [← mul_pow]; ring
  rw [hk, ← h, neg_pow (u ^ n), ← pow_mul, pow_add]
  rw [h]
  linear_combination (-1) ^ k * (w - u) ^ k * (w - u) ^ m * qFactorial (A ^ 2) k *
    qFactorial (A ^ 2) m * qBinomial (A ^ 2) (n + 1) k ^ 2 * hp

/-- The two series of coefficients are inverse to each other. -/
theorem sum_coeff_mul_coeff (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), coeff A 1 k * coeff A (-1) (n - k) * qBinomial (A ^ 2) n k ^ 2 =
      if n = 0 then 1 else 0 := by
  rcases n with _ | n
  · simp [coeff]
  · have h := sum_qBinomial_mul_neg_pow_eq_zero (A ^ 2)⁻¹ n
    simp only [qBinomial_inv, inv_zpow', neg_neg, zpow_natCast, Units.val_pow_eq_pow_val _ n] at h
    rw [if_neg (Nat.succ_ne_zero n), Finset.sum_congr rfl fun k hk =>
      coeff_mul_coeff A (show k + (n + 1 - k) = n + 1 by have := Finset.mem_range.mp hk; omega),
      ← Finset.mul_sum, h, mul_zero]

/-- Two successive steps of orders `k` and `m` in a chain of `a` steps. -/
theorem qBinomial_mul_qBinomial_step (v : Rˣ) {a k m : ℕ} (h : k + m ≤ a) :
    qBinomial v a k * qBinomial v (a - k) m = qBinomial v a (k + m) * qBinomial v (k + m) k := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h
  have h₁ := qBinomial_mul_qBinomial_add v k m b
  have h₂ := qBinomial_symm v (show k ≤ k + m by omega)
  rw [Nat.add_sub_cancel_left] at h₂
  rw [show k + m + b - k = m + b by omega]
  rw [h₂] at h₁
  linear_combination -h₁

/-- The entries of the R-matrix where `i' = i - k` and `j' = j + k`. -/
theorem matrix_one_apply {N M k : ℕ} {i' i : Fin (N + 1)} {j' j : Fin (M + 1)}
    (hi : (i : ℕ) = i' + k) (hj : (j' : ℕ) = j + k) :
    matrix A 1 N M (i', j') (i, j) =
      ((A ^ cartanExponent 1 N M i' j' : Rˣ) : R) * coeff A 1 k *
        qBinomial (A ^ 2) (N - i') k * qBinomial (A ^ 2) j' k := by
  rw [matrix, if_pos ⟨Fin.le_def.mpr (by simp only []; omega), by simp only []; omega⟩, if_pos rfl]
  simp only [hi, Nat.add_sub_cancel_left]

/-- The entries of the inverse of the R-matrix where `i' = i - k` and `j' = j + k`. -/
theorem matrix_neg_one_apply {N M k : ℕ} {i' i : Fin (N + 1)} {j' j : Fin (M + 1)}
    (hi : (i : ℕ) = i' + k) (hj : (j' : ℕ) = j + k) :
    matrix A (-1) N M (i', j') (i, j) =
      ((A ^ cartanExponent (-1) N M i j : Rˣ) : R) * coeff A (-1) k *
        qBinomial (A ^ 2) (N - i') k * qBinomial (A ^ 2) j' k := by
  rw [matrix, if_pos ⟨Fin.le_def.mpr (by simp only []; omega), by simp only []; omega⟩,
    if_neg (by decide)]
  simp only [hi, Nat.add_sub_cancel_left]

/-- The matrix for `ε = -1` is the inverse of the matrix for `ε = 1`. -/
theorem matrix_one_mul_matrix_neg_one (N M : ℕ) :
    matrix A 1 N M * matrix A (-1) N M = 1 := by
  ext ⟨i', j'⟩ ⟨i, j⟩
  rw [Matrix.mul_apply]
  by_cases h : (i' : ℕ) ≤ i ∧ (i' : ℕ) + j' = i + j
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h.1
    have hj : (j' : ℕ) = j + n := by omega
    have hi := i.is_le
    have hj' := j'.is_le
    have hsum := sum_coeff_mul_coeff A n
    have key : ∑ k ∈ Finset.range (n + 1),
        ((A ^ (cartanExponent 1 N M i' j' + cartanExponent (-1) N M i j) : Rˣ) : R) *
          (qBinomial (A ^ 2) (N - i') n * qBinomial (A ^ 2) j' n) *
          (coeff A 1 k * coeff A (-1) (n - k) * qBinomial (A ^ 2) n k ^ 2) =
        ∑ x, matrix A 1 N M (i', j') x * matrix A (-1) N M x (i, j) := by
      refine Finset.sum_of_injOn (fun k => (⟨min (i' + k) N, by omega⟩, ⟨j' - k, by omega⟩)) ?_ ?_
        ?_ ?_
      · intro k hk l hl hkl
        have hk' : k < n + 1 := by simpa using hk
        have hl' : l < n + 1 := by simpa using hl
        have := congrArg (fun x : Fin (N + 1) × Fin (M + 1) => (x.1 : ℕ)) hkl
        simp only [] at this
        omega
      · exact fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)
      · rintro ⟨x, y⟩ - hx
        by_cases h₁ : i' ≤ x ∧ (i' : ℕ) + j' = x + y
        · by_cases h₂ : x ≤ i ∧ (x : ℕ) + y = i + j
          · have h₃ := Fin.le_def.mp h₁.1
            have h₄ := Fin.le_def.mp h₂.1
            refine absurd ⟨(x : ℕ) - i', ?_, ?_⟩ hx
            · simp only [Finset.coe_range, Set.mem_Iio]
              omega
            · ext <;> simp only [] <;> omega
          · rw [matrix, matrix, if_neg h₂, mul_zero]
        · rw [matrix, if_neg h₁, zero_mul]
      · intro k hk
        have hk' : k < n + 1 := Finset.mem_range.mp hk
        have h₁ := qBinomial_mul_qBinomial_step (A ^ 2) (show k + (n - k) ≤ N - i' by omega)
        have h₂ := qBinomial_mul_qBinomial_step (A ^ 2) (show k + (n - k) ≤ j' by omega)
        rw [show k + (n - k) = n by omega] at h₁ h₂
        rw [matrix_one_apply A (k := k) (by simp only []; omega) (by simp only []; omega),
          matrix_neg_one_apply A (k := n - k) (by simp only []; omega) (by simp only []; omega),
          val_zpow_add]
        simp only [show N - min ((i' : ℕ) + k) N = N - i' - k by omega]
        linear_combination
          -((A ^ cartanExponent 1 N M i' j' : Rˣ) : R) *
            ((A ^ cartanExponent (-1) N M i j : Rˣ) : R) * coeff A 1 k * coeff A (-1) (n - k) *
              (qBinomial (A ^ 2) j' k * qBinomial (A ^ 2) (j' - k) (n - k) * h₁ +
                qBinomial (A ^ 2) (N - i') n * qBinomial (A ^ 2) n k * h₂)
    rw [← key, ← Finset.mul_sum, hsum]
    by_cases hn0 : n = 0
    · subst hn0
      obtain rfl : i = i' := Fin.ext (by omega)
      obtain rfl : j' = j := Fin.ext (by omega)
      simp [cartanExponent]
    · rw [if_neg hn0, mul_zero, Matrix.one_apply_ne]
      intro h'
      have := congrArg (fun x : Fin (N + 1) × Fin (M + 1) => (x.1 : ℕ)) h'
      simp only [] at this
      omega
  · rw [Finset.sum_eq_zero, Matrix.one_apply_ne]
    · rintro h'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
      exact h ⟨le_rfl, rfl⟩
    · rintro ⟨x, y⟩ -
      by_cases h₁ : i' ≤ x ∧ (i' : ℕ) + j' = x + y
      · by_cases h₂ : x ≤ i ∧ (x : ℕ) + y = i + j
        · exact absurd ⟨(Fin.le_def.mp h₁.1).trans (Fin.le_def.mp h₂.1), h₁.2.trans h₂.2⟩ h
        · rw [matrix, matrix, if_neg h₂, mul_zero]
      · rw [matrix, if_neg h₁, zero_mul]

end Inverse

section Murakami

variable {k : Type*} [Field k]

/-- The entry with the upper indices `i`, `j` and the lower indices `a`, `b` of the matrix `R_J` of
Murakami and Murakami for the representation of dimension `N + 1`, as they print it; their parameter
is `s = A ^ 2`. -/
def murakamiEntry (A : kˣ) (N i j a b : ℕ) : k :=
  ∑ n ∈ Finset.range (min (N - i) j + 1), if b = i + n ∧ a + n = j then
    (((A ^ 2 : kˣ) : k) - (((A ^ 2)⁻¹ : kˣ) : k)) ^ n / qFactorial (A ^ 2) n *
      (qFactorial (A ^ 2) (i + n) / qFactorial (A ^ 2) i) *
      (qFactorial (A ^ 2) (N + n - j) / qFactorial (A ^ 2) (N - j)) *
      ((A ^ ((2 * i - N : ℤ) * (2 * j - N) - 2 * n * (i - j) - n * (n + 1)) : kˣ) : k)
  else 0

/-- The matrix of Murakami and Murakami is the R-matrix followed by the flip, in the basis of the
vectors `A ^ (-i ^ 2) f_{N - i}`. -/
theorem murakamiEntry_eq (A : kˣ) {N : ℕ} (hN : qFactorial (A ^ 2) N ≠ 0)
    (i j a b : Fin (N + 1)) :
    murakamiEntry A N i j a b =
      ((A ^ ((b : ℤ) ^ 2 + (a : ℤ) ^ 2 - (i : ℤ) ^ 2 - (j : ℤ) ^ 2) : kˣ) : k) *
        matrix A 1 N N (b.rev, a.rev) (i.rev, j.rev) := by
  have hi := i.is_le
  have hj := j.is_le
  have ha := a.is_le
  have hb := b.is_le
  by_cases h : (i : ℕ) ≤ b ∧ (a : ℕ) + b = i + j
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h.1
    have hj' : (j : ℕ) = a + n := by omega
    have h0 : ∀ {m : ℕ}, m ≤ N → qFactorial (A ^ 2) m ≠ 0 := fun hm =>
      qFactorial_ne_zero_of_le (A ^ 2) hm hN
    have h₁ := qBinomial_mul_qFactorial (A ^ 2) (show n ≤ (b : ℕ) by omega)
    have h₂ := qBinomial_mul_qFactorial (A ^ 2) (show n ≤ N - (a : ℕ) by omega)
    rw [show (b : ℕ) - n = i by omega] at h₁
    rw [show N - (a : ℕ) - n = N - j by omega] at h₂
    rw [murakamiEntry, Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (by omega)),
      if_pos ⟨hn, hj'.symm⟩, matrix_one_apply A (k := n) (by simp only [Fin.val_rev]; omega)
        (by simp only [Fin.val_rev]; omega)]
    · have hc : coeff A 1 n = ((A ^ ((n : ℤ) * (n - 1)) : kˣ) : k) *
          (((A ^ 2 : kˣ) : k) - (((A ^ 2)⁻¹ : kˣ) : k)) ^ n * qFactorial (A ^ 2) n := by
        have h₃ : 2 * n.choose 2 = n * (n - 1) := by
          rw [Nat.choose_two_right, Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self n)]
        have h₄ : ((n : ℤ) * (n - 1)) = (2 * n.choose 2 : ℕ) := by
          rw [h₃]
          rcases n with _ | n
          · simp
          · push_cast [Nat.add_sub_cancel]
            ring
        rw [h₄, zpow_natCast, pow_mul]
        simp [coeff]
      have he : ((A ^ ((2 * (i : ℕ) - N : ℤ) * (2 * (j : ℕ) - N) - 2 * n * ((i : ℕ) - (j : ℕ)) -
          n * (n + 1)) : kˣ) : k) =
          ((A ^ ((b : ℤ) ^ 2 + (a : ℤ) ^ 2 - (i : ℤ) ^ 2 - (j : ℤ) ^ 2) : kˣ) : k) *
            ((A ^ cartanExponent 1 N N b.rev a.rev : kˣ) : k) *
              ((A ^ ((n : ℤ) * (n - 1)) : kˣ) : k) := by
        rw [← val_zpow_add, ← val_zpow_add]
        congr 2
        have hb' : ((b.rev : ℕ) : ℤ) = N - b := by rw [Fin.val_rev]; omega
        have ha' : ((a.rev : ℕ) : ℤ) = N - a := by rw [Fin.val_rev]; omega
        rw [cartanExponent, hb', ha', hn, hj']
        push_cast
        ring
      rw [he, hc, show N - (b.rev : ℕ) = b by rw [Fin.val_rev]; omega,
        show (a.rev : ℕ) = N - a by rw [Fin.val_rev]; omega, ← hn,
        show N + n - (j : ℕ) = N - a by omega, ← h₁, ← h₂]
      have e₁ := h0 (show n ≤ N by omega)
      have e₂ := h0 hi
      have e₃ := h0 (show N - (j : ℕ) ≤ N by omega)
      field_simp
    · intro m _ hm
      rw [if_neg (by omega)]
  · rw [murakamiEntry, Finset.sum_eq_zero, matrix, if_neg, mul_zero]
    · simp only [Fin.le_def, Fin.val_rev]
      omega
    · intro n _
      rw [if_neg (by omega)]

end Murakami

end Published3.SlTwoCrossing.Sanity
