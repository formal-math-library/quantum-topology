import Canon.Lemmas.QuantumSl2.Semisimple
import Canon.Published3.QuantumSl2.ClebschGordan
import Mathlib

/-!
# Tests for the quantum Clebsch–Gordan coefficients

* The highest weight vectors: their weight, `E` kills them, their coefficients in terms of quantum
  factorials.
* If `q` is not a root of unity, the coefficients are the matrices of maps of modules
  `V_{n+m-2p} → V_n ⊗ V_m`, and together they are an isomorphism.
* The same in the bases of divided powers `F ^ a v₀ / [a]!`, with the highest weight vectors of the
  source.
* The coefficients for `V_1 ⊗ V_1`.
* For `q` the imaginary unit they are no isomorphism for `n = m = 1`.
-/

namespace Published3.ClebschGordanTest

open QuantumSl2 QuantumGroup

variable {k : Type*} [Field k] {q : kˣ} {n m p : ℕ}

/-- The module `V_n ⊗ V_m`, with the bases `F ^ a v₀` of `V_n` and `V_m`. -/
abbrev tensor (q : kˣ) (n m : ℕ) : WeightModuleB q :=
  WeightModuleB.tensorObj (vermaQuotient q n) (vermaQuotient q m)

/-- The highest weight vector has weight `n + m - 2 p`. -/
theorem isWt_clebschGordanVector :
    (tensor q n m).IsWt (n + m - 2 * p) (clebschGordanVector q n m p) := by
  rintro ⟨(i : Fin (n + 1)), (j : Fin (m + 1))⟩ h
  have h1 : (i : ℕ) + j = p := by
    by_contra h2
    exact h (if_neg h2)
  have h2 : (tensor q n m).wt (i, j) = (n - 2 * (i : ℕ)) + (m - 2 * (j : ℕ)) := rfl
  rw [h2]
  omega

/-- The coordinates of `E x`. -/
theorem E_mulVec_apply (x : ℕ → ℕ → k) (i : Fin (n + 1)) (j : Fin (m + 1)) :
    (tensor q n m).E.mulVec (fun y : Fin (n + 1) × Fin (m + 1) => x y.1 y.2) (i, j) =
      qInt q ((i : ℤ) + 1) * qInt q ((n : ℤ) - i) * ((q ^ ((m : ℤ) - 2 * j) : kˣ) : k) *
          x (i + 1) j +
        qInt q ((j : ℤ) + 1) * qInt q ((m : ℤ) - j) * x i (j + 1) := by
  have hE (i i' : Fin (n + 1)) (j j' : Fin (m + 1)) : (tensor q n m).E (i, j) (i', j') =
      (if (i' : ℕ) = i + 1 then qInt q ((i : ℤ) + 1) * qInt q ((n : ℤ) - i) else 0) *
          (if j = j' then ((q ^ ((m : ℤ) - 2 * j) : kˣ) : k) else 0) +
        (if i = i' then 1 else 0) *
          (if (j' : ℕ) = j + 1 then qInt q ((j : ℤ) + 1) * qInt q ((m : ℤ) - j) else 0) := by
    have h1 : (vermaQuotient q m).K j j' =
        if j = j' then ((q ^ ((m : ℤ) - 2 * j) : kˣ) : k) else 0 :=
      WeightModuleB.K_apply (vermaQuotient q m) j j'
    rw [← h1]
    rfl
  have hs (l : ℕ) (a : Fin (l + 1)) (f : ℕ → k) : ∑ b : Fin (l + 1),
      (if (b : ℕ) = a + 1 then qInt q ((a : ℤ) + 1) * qInt q ((l : ℤ) - a) else 0) * f b =
        qInt q ((a : ℤ) + 1) * qInt q ((l : ℤ) - a) * f (a + 1) := by
    by_cases ha : (a : ℕ) + 1 < l + 1
    · rw [Finset.sum_eq_single (⟨a + 1, ha⟩ : Fin (l + 1)) (fun b _ hb => ?_) (by simp), if_pos rfl]
      rw [if_neg fun h => hb (Fin.ext h), zero_mul]
    · have h1 : (l : ℤ) - a = 0 := by omega
      rw [h1, qInt_zero, mul_zero, zero_mul]
      exact Finset.sum_eq_zero fun b _ => by rw [if_neg (by omega), zero_mul]
  refine (Fintype.sum_prod_type fun y : Fin (n + 1) × Fin (m + 1) =>
    (tensor q n m).E (i, j) y * x y.1 y.2).trans ((Fintype.sum_congr _ _ fun i' : Fin (n + 1) =>
      Fintype.sum_congr _ _ fun j' : Fin (m + 1) =>
        congrArg (· * x i' j') (hE i i' j j')).trans ?_)
  simp only [add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [mul_right_comm, ← hs n i fun b => x b j, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.sum_eq_single j (fun b _ hb => ?_) (by simp), if_pos rfl]
    · ring
    · rw [if_neg hb.symm, mul_zero, zero_mul]
  · rw [Finset.sum_eq_single i (fun b _ hb => ?_) (by simp)]
    · simp only [if_true, one_mul]
      exact hs m j fun b => x i b
    · simp [hb.symm]

/-- `E` kills it. -/
theorem E_mulVec_clebschGordanVector :
    (tensor q n m).E.mulVec (clebschGordanVector q n m p) = 0 := by
  let x (i j : ℕ) : k := if i + j = p then
    (-1) ^ i * ((q ^ (-(i * (m - 2 * p + i + 1)) : ℤ) : kˣ) : k) *
      qBinomial q p i * (∏ j ∈ Finset.range i, qInt q (m - p + 1 + j)) *
        ∏ j ∈ Finset.Ico i p, qInt q (n - j) else 0
  ext ⟨(i : Fin (n + 1)), (j : Fin (m + 1))⟩
  refine (E_mulVec_apply x i j).trans ?_
  by_cases h : (i : ℕ) + 1 + j = p
  · have h1 := qInt_mul_qBinomial_succ q p i
    have h2 : ((q ^ (-((i + 1 : ℕ) * (m - 2 * p + (i + 1 : ℕ) + 1)) : ℤ) : kˣ) : k) *
        ((q ^ ((m : ℤ) - 2 * j) : kˣ) : k) = ((q ^ (-(i * (m - 2 * p + i + 1)) : ℤ) : kˣ) : k) := by
      rw [← Units.val_mul, ← zpow_add, ← h]
      congr 2
      push_cast
      ring
    have h3 : (j : ℤ) + 1 = p - i := by omega
    have h4 : (m : ℤ) - j = m - p + 1 + i := by omega
    simp only [x, if_pos h, if_pos (show (i : ℕ) + (j + 1) = p by omega), Finset.prod_range_succ,
      Finset.prod_eq_prod_Ico_succ_bot (show (i : ℕ) < p by omega)]
    rw [h3, h4, ← h2, pow_succ]
    simp only [Pi.zero_apply]
    linear_combination (-(qInt q ((n : ℤ) - i) * ((q ^ ((m : ℤ) - 2 * j) : kˣ) : k) *
      (-1) ^ (i : ℕ) * ((q ^ (-((i + 1 : ℕ) * (m - 2 * p + (i + 1 : ℕ) + 1)) : ℤ) : kˣ) : k) *
      (∏ j ∈ Finset.range i, qInt q ((m : ℤ) - p + 1 + j)) * qInt q ((m : ℤ) - p + 1 + i) *
      ∏ j ∈ Finset.Ico (i + 1 : ℕ) p, qInt q ((n : ℤ) - j))) * h1
  · simp [x, h, show (i : ℕ) + (j + 1) ≠ p by omega]

/-- Its coefficient at `v₀ ⊗ w_p` is `[n] [n - 1] ⋯ [n - p + 1]`. -/
theorem clebschGordanVector_zero (hm : p < m + 1) :
    clebschGordanVector q n m p (0, ⟨p, hm⟩) = ∏ j ∈ Finset.range p, qInt q ((n : ℤ) - j) := by
  simp [clebschGordanVector]

/-- Up to a factor that does not depend on `i`, its coefficient at
`v_i / [i]! ⊗ w_{p-i} / [p-i]!` is `(-1) ^ i q ^ (-i (m - 2p + i + 1)) [m - p + i]! [n - i]!`, as in
the source. -/
theorem clebschGordanVector_mul_qFactorial (hn : p ≤ n) (hm : p ≤ m) {i j : ℕ} (h : i + j = p) :
    clebschGordanVector q n m p (⟨i, by omega⟩, ⟨j, by omega⟩) *
        (qFactorial q i * qFactorial q j) * (qFactorial q (n - p) * qFactorial q (m - p)) =
      qFactorial q p * ((-1) ^ i * ((q ^ (-(i * (m - 2 * p + i + 1)) : ℤ) : kˣ) : k) *
        qFactorial q (m - p + i) * qFactorial q (n - i)) := by
  have h1 (a i : ℕ) : (∏ j ∈ Finset.range i, qInt q ((a : ℤ) + 1 + j)) * qFactorial q a =
      qFactorial q (a + i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Finset.prod_range_succ, mul_right_comm, ih, ← add_assoc, qFactorial_succ]
      congr 2
      push_cast
      ring
  have h2 (a c : ℕ) : (∏ j ∈ Finset.range c, qInt q ((a : ℤ) + c - j)) * qFactorial q a =
      qFactorial q (a + c) := by
    induction c with
    | zero => simp
    | succ c ih =>
      rw [Finset.prod_range_succ', mul_right_comm, ← add_assoc, qFactorial_succ, ← ih]
      refine congrArg₂ (fun x y : k => x * qFactorial q a * y)
        (Finset.prod_congr rfl fun j _ => congrArg _ ?_) (congrArg _ ?_) <;>
      · push_cast
        ring
  have h3 := qBinomial_mul_qFactorial q (show i ≤ p by omega)
  have h4 := h1 (m - p) i
  have h5 := h2 (n - p) j
  rw [show p - i = j by omega] at h3
  rw [Nat.cast_sub hm] at h4
  rw [Nat.cast_sub hn, show n - p + j = n - i by omega] at h5
  have h6 : ∏ l ∈ Finset.Ico i p, qInt q ((n : ℤ) - l) =
      ∏ l ∈ Finset.range j, qInt q ((n : ℤ) - p + j - l) := by
    rw [Finset.prod_Ico_eq_prod_range, show p - i = j by omega]
    refine Finset.prod_congr rfl fun l _ => congrArg _ ?_
    push_cast
    omega
  rw [clebschGordanVector, if_pos h, h6, ← h3, ← h4, ← h5]
  ring

/-- For `q` not a root of unity it does not vanish. -/
theorem clebschGordanVector_zero_ne_zero (hq : ∀ n : ℕ, n ≠ 0 → qInt q (n : ℤ) ≠ 0) (hn : p ≤ n)
    (hm : p < m + 1) : clebschGordanVector q n m p (0, ⟨p, hm⟩) ≠ 0 := by
  rw [clebschGordanVector_zero]
  refine Finset.prod_ne_zero_iff.2 fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  have h1 := hq (n - j) (by omega)
  rwa [Nat.cast_sub (by omega)] at h1

/-- For `q` not a root of unity the highest weight vector generates a copy of `V_l`, where
`l = n + m - 2 p`: the images `F ^ a v / [a]!` are the columns of a map of modules. -/
theorem chainMatrix_clebschGordanVector_mem (hq : ∀ n : ℕ, n ≠ 0 → qInt q (n : ℤ) ≠ 0)
    (hn : p ≤ n) (hm : p ≤ m) {l : ℕ} (hl : l + 1 = n + m + 1 - 2 * p) :
    WeightModuleB.chainMatrix (tensor q n m) l (clebschGordanVector q n m p) ∈
      WeightModuleB.homSubmodule (weylModule q l) (tensor q n m) := by
  have h1 : (tensor q n m).IsWt l (clebschGordanVector q n m p) := by
    have h2 : (l : ℤ) = n + m - 2 * p := by omega
    rw [h2]
    exact isWt_clebschGordanVector
  have h0 : clebschGordanVector q n m p ≠ 0 := fun h => clebschGordanVector_zero_ne_zero hq hn
    (Nat.lt_succ_of_le hm) (congrFun h _)
  obtain ⟨l', hl', h3⟩ := h1.exists_eq_natCast hq E_mulVec_clebschGordanVector h0
  obtain rfl : l = l' := by exact_mod_cast hl'
  exact WeightModuleB.chainMatrix_mem hq h1 E_mulVec_clebschGordanVector h3

/-- The Clebsch–Gordan coefficients are the matrix of a map of modules `V_l → V_n ⊗ V_m`, where
`l = n + m - 2 p`. -/
theorem clebschGordan_mem_homSubmodule (hq : ∀ n : ℕ, n ≠ 0 → qInt q (n : ℤ) ≠ 0) (hn : p ≤ n)
    (hm : p ≤ m) {l : ℕ} (hl : l + 1 = n + m + 1 - 2 * p) :
    (Matrix.of fun x (a : Fin (l + 1)) => clebschGordan q n m p x (Fin.cast hl a)) ∈
      WeightModuleB.homSubmodule (vermaQuotient q l) (tensor q n m) := by
  let g : weylModule q l ⟶ tensor q n m := ⟨_, chainMatrix_clebschGordanVector_mem hq hn hm hl⟩
  let f : vermaQuotient q l ⟶ tensor q n m :=
    CategoryTheory.CategoryStruct.comp (vermaQuotientHom q l) g
  have h4 (M : Matrix (tensor q n m).ι (vermaQuotient q l).ι k) (h : f.1 = M) :
      M ∈ WeightModuleB.homSubmodule (vermaQuotient q l) (tensor q n m) := by
    subst h
    exact f.2
  refine h4 _ (Matrix.ext fun x (a : Fin (l + 1)) => ?_)
  have h5 : qFactorial q (a : ℕ) ≠ 0 :=
    qFactorial_ne_zero_of_qInt_ne_zero q (fun i hi _ => hq i (by omega)) le_rfl
  refine (Matrix.mul_diagonal (fun a : Fin (l + 1) => qFactorial q a) g.1 x a).trans ?_
  change (qFactorial q a)⁻¹ *
    ((tensor q n m).F ^ (a : ℕ)).mulVec (clebschGordanVector q n m p) x * qFactorial q a =
      ((tensor q n m).F ^ (a : ℕ)).mulVec (clebschGordanVector q n m p) x
  rw [mul_right_comm, inv_mul_cancel₀ h5, one_mul]

/-- The coefficients in the scaling of the source: the bases consist of the divided powers
`F ^ a v₀ / [a]!`, and the highest weight vector is the one with coefficient `1` at
`v₀ ⊗ w_p / [p]!`. -/
def dividedClebschGordan (q : kˣ) (n m p : ℕ) :
    Matrix (Fin (n + 1) × Fin (m + 1)) (Fin (n + m + 1 - 2 * p)) k :=
  Matrix.of fun x a => qFactorial q (n - p) / (qFactorial q p * qFactorial q n) *
    (qFactorial q x.1 * qFactorial q x.2 * clebschGordan q n m p x a / qFactorial q a)

/-- The first column is the highest weight vector of the source, with the coefficient
`(-1) ^ i q ^ (-i (m - 2p + i + 1)) [m - p + i]! [n - i]! / ([m - p]! [n]!)` at `v_i ⊗ w_{p-i}`. -/
theorem dividedClebschGordan_apply_zero (hq : ∀ n : ℕ, n ≠ 0 → qInt q (n : ℤ) ≠ 0) (hn : p ≤ n)
    (hm : p ≤ m) {i j : ℕ} (h : i + j = p) :
    dividedClebschGordan q n m p (⟨i, by omega⟩, ⟨j, by omega⟩) ⟨0, by omega⟩ =
      (-1) ^ i * ((q ^ (-(i * (m - 2 * p + i + 1)) : ℤ) : kˣ) : k) *
        (qFactorial q (m - p + i) * qFactorial q (n - i) /
          (qFactorial q (m - p) * qFactorial q n)) := by
  have h0 (r : ℕ) : qFactorial q r ≠ 0 :=
    qFactorial_ne_zero_of_qInt_ne_zero q (fun i hi _ => hq i (by omega)) le_rfl
  have h1 := clebschGordanVector_mul_qFactorial (q := q) hn hm h
  have h2 : clebschGordan q n m p (⟨i, by omega⟩, ⟨j, by omega⟩) ⟨0, by omega⟩ =
      clebschGordanVector q n m p (⟨i, by omega⟩, ⟨j, by omega⟩) :=
    congrFun (Matrix.one_mulVec (clebschGordanVector q n m p)) _
  rw [dividedClebschGordan, Matrix.of_apply, h2, qFactorial_zero, div_one]
  have h3 := h0 p
  have h4 := h0 n
  have h5 := h0 (m - p)
  field_simp
  linear_combination h1

/-- With these bases too the coefficients are the matrix of a map of modules `V_l → V_n ⊗ V_m`. -/
theorem dividedClebschGordan_mem_homSubmodule (hq : ∀ n : ℕ, n ≠ 0 → qInt q (n : ℤ) ≠ 0)
    (hn : p ≤ n) (hm : p ≤ m) {l : ℕ} (hl : l + 1 = n + m + 1 - 2 * p) :
    (Matrix.of fun x (a : Fin (l + 1)) => dividedClebschGordan q n m p x (Fin.cast hl a)) ∈
      WeightModuleB.homSubmodule (weylModule q l)
        (WeightModuleB.tensorObj (weylModule q n) (weylModule q m)) := by
  let g : weylModule q l ⟶ tensor q n m := ⟨_, chainMatrix_clebschGordanVector_mem hq hn hm hl⟩
  let f : weylModule q l ⟶ WeightModuleB.tensorObj (weylModule q n) (weylModule q m) :=
    CategoryTheory.CategoryStruct.comp g
      (WeightModuleB.tensorHom (vermaQuotientHom q n) (vermaQuotientHom q m))
  have h4 (M : Matrix (Fin (n + 1) × Fin (m + 1)) (Fin (l + 1)) k)
      (h : (qFactorial q (n - p) / (qFactorial q p * qFactorial q n)) • f.1 = M) :
      M ∈ WeightModuleB.homSubmodule (weylModule q l)
        (WeightModuleB.tensorObj (weylModule q n) (weylModule q m)) := by
    subst h
    exact Submodule.smul_mem _ _ f.2
  let G : Matrix (Fin (n + 1) × Fin (m + 1)) (Fin (l + 1)) k := g.1
  have h5 : f.1 = Matrix.diagonal (fun x : Fin (n + 1) × Fin (m + 1) =>
      qFactorial q x.1 * qFactorial q x.2) * G :=
    congrArg (fun D : Matrix (Fin (n + 1) × Fin (m + 1)) (Fin (n + 1) × Fin (m + 1)) k => D * G)
      (Matrix.diagonal_kronecker_diagonal _ _)
  refine h4 _ ?_
  rw [h5]
  refine Matrix.ext fun (x : Fin (n + 1) × Fin (m + 1)) (a : Fin (l + 1)) => ?_
  refine (congrArg (_ * ·) (Matrix.diagonal_mul _ G x a)).trans (congrArg (_ * ·) ?_)
  change _ * ((qFactorial q a)⁻¹ * clebschGordan q n m p x (Fin.cast hl a)) =
    _ * clebschGordan q n m p x (Fin.cast hl a) / qFactorial q a
  rw [mul_left_comm, mul_comm, div_eq_mul_inv]

/-- The powers of `E` on the images of a highest weight vector under the powers of `F`. -/
theorem E_pow_mulVec_F_pow {X : WeightModuleB q} {μ : ℤ} {x : X.ι → k} (h : X.IsWt μ x)
    (hE : X.E.mulVec x = 0) (a b : ℕ) : (X.E ^ a).mulVec ((X.F ^ (a + b)).mulVec x) =
      (∏ j ∈ Finset.range a, qInt q ((b + j : ℕ) + 1) * qInt q (μ - (b + j : ℕ))) •
        (X.F ^ b).mulVec x := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, show a + 1 + b = a + b + 1 by ring,
      h.E_mulVec_F_pow_succ hE, Matrix.mulVec_smul, ih, smul_smul, Finset.prod_range_succ, mul_comm,
      add_comm a b]

/-- As many powers of `E` as of `F` lead back to a multiple of the vector. -/
theorem E_pow_mulVec_F_pow_self {X : WeightModuleB q} {μ : ℤ} {x : X.ι → k} (h : X.IsWt μ x)
    (hE : X.E.mulVec x = 0) (a : ℕ) : (X.E ^ a).mulVec ((X.F ^ a).mulVec x) =
      (∏ j ∈ Finset.range a, qInt q ((j : ℤ) + 1) * qInt q (μ - j)) • x := by
  have h1 := E_pow_mulVec_F_pow h hE a 0
  simpa using h1

/-- Too many powers of `E` give zero. -/
theorem E_pow_mulVec_F_pow_of_lt {X : WeightModuleB q} {μ : ℤ} {x : X.ι → k} (h : X.IsWt μ x)
    (hE : X.E.mulVec x = 0) {a b : ℕ} (hab : b < a) :
    (X.E ^ a).mulVec ((X.F ^ b).mulVec x) = 0 := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hab
  have h1 := E_pow_mulVec_F_pow h hE b 0
  rw [add_zero, pow_zero, Matrix.one_mulVec] at h1
  rw [show b + c + 1 = c + 1 + b by ring, pow_add, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul,
    pow_succ, ← Matrix.mulVec_mulVec, hE, Matrix.mulVec_zero, smul_zero]

/-- The matrix of the map `⨁ V_{n+m-2p} → V_n ⊗ V_m`, where `0 ≤ p ≤ min n m`. -/
def total (q : kˣ) (n m : ℕ) : Matrix (Fin (n + 1) × Fin (m + 1))
    (Σ p : Fin (min n m + 1), Fin (n + m + 1 - 2 * p)) k :=
  Matrix.of fun x y => clebschGordan q n m y.1 x y.2

/-- For `q` not a root of unity its kernel is zero. -/
theorem eq_zero_of_total_mulVec (hq : ∀ n : ℕ, n ≠ 0 → qInt q (n : ℤ) ≠ 0)
    {y : (Σ p : Fin (min n m + 1), Fin (n + m + 1 - 2 * p)) → k}
    (hy : (total q n m).mulVec y = 0) : y = 0 := by
  let u (z : Σ p : Fin (min n m + 1), Fin (n + m + 1 - 2 * p)) : (tensor q n m).ι → k :=
    ((tensor q n m).F ^ (z.2 : ℕ)).mulVec (clebschGordanVector q n m z.1)
  have h1 : ∑ z, y z • u z = 0 := by
    refine Eq.trans (funext fun x => ?_) hy
    exact (Finset.sum_apply (M := fun _ : (tensor q n m).ι => k) x Finset.univ
      fun z => y z • u z).trans (Finset.sum_congr rfl fun z _ => mul_comm _ _)
  have key : ∀ (p : ℕ) (hp : p < min n m + 1) (a : Fin (n + m + 1 - 2 * p)),
      y ⟨⟨p, hp⟩, a⟩ = 0 := by
    intro p
    induction p using Nat.strong_induction_on with
    | _ p ih =>
      intro hp a
      have hm : p < m + 1 := by omega
      let f : ((tensor q n m).ι → k) →ₗ[k] k :=
        LinearMap.proj ((0 : Fin (n + 1)), (⟨p, hm⟩ : Fin (m + 1))) ∘ₗ
          Matrix.mulVecLin ((tensor q n m).E ^ (a : ℕ))
      have h2 := (map_sum f (fun z => y z • u z) Finset.univ).symm.trans (congrArg f h1)
      rw [map_zero, Finset.sum_eq_single ⟨⟨p, hp⟩, a⟩ (fun z _ hz => ?_) (by simp), map_smul] at h2
      · refine (smul_eq_zero.1 h2).resolve_right fun h3 => ?_
        have h4 := congrFun (E_pow_mulVec_F_pow_self (isWt_clebschGordanVector (q := q) (n := n)
          (m := m) (p := p)) E_mulVec_clebschGordanVector a)
          ((0 : Fin (n + 1)), (⟨p, hm⟩ : Fin (m + 1)))
        have h5 : ∏ j ∈ Finset.range (a : ℕ),
            qInt q ((j : ℤ) + 1) * qInt q ((n : ℤ) + m - 2 * p - j) ≠ 0 := by
          refine Finset.prod_ne_zero_iff.2 fun j hj => ?_
          have hj' := Finset.mem_range.1 hj
          refine mul_ne_zero ?_ ?_
          · exact_mod_cast hq (j + 1) (by omega)
          · have h5 := hq (n + m - 2 * p - j) (by omega)
            rwa [show ((n + m - 2 * p - j : ℕ) : ℤ) = n + m - 2 * p - j by omega] at h5
        exact smul_ne_zero h5 (clebschGordanVector_zero_ne_zero hq (by omega) hm) (h4.symm.trans h3)
      · obtain ⟨p', a'⟩ := z
        rcases lt_or_ge (p' : ℕ) p with h | h
        · rw [ih p' h p'.2 a', zero_smul, map_zero]
        · rw [map_smul]
          refine smul_eq_zero_of_right _ ?_
          rcases lt_or_ge (a' : ℕ) a with h3 | h3
          · exact congrFun (E_pow_mulVec_F_pow_of_lt isWt_clebschGordanVector
              E_mulVec_clebschGordanVector h3) _
          · obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le h3
            by_contra h4
            have h5 := E_pow_mulVec_F_pow (isWt_clebschGordanVector (q := q) (n := n) (m := m)
              (p := p')) E_mulVec_clebschGordanVector (a : ℕ) c
            rw [← hc] at h5
            have h6 := isWt_clebschGordanVector.mulVec_F_pow c _ (right_ne_zero_of_mul fun h7 =>
              h4 ((congrFun h5 _).trans h7))
            change ((n : ℤ) - 2 * (0 : ℕ)) + (m - 2 * (p : ℕ)) = _ at h6
            refine hz ?_
            obtain rfl : c = 0 := by omega
            obtain rfl : p' = ⟨p, hp⟩ := Fin.ext (by simp only; omega)
            rw [Fin.ext (hc.trans (add_zero _))]
  funext ⟨p, a⟩
  exact key p p.2 a

/-- The dimensions of the summands add up. -/
theorem sum_dim (n m : ℕ) :
    ∑ p : Fin (min n m + 1), (n + m + 1 - 2 * p) = (n + 1) * (m + 1) := by
  have h (t : ℕ) (ht : t ≤ min n m + 1) :
      ∑ p ∈ Finset.range t, (n + m + 1 - 2 * p) = t * (n + m + 2 - t) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (show 2 * t ≤ n + m by omega)
      rw [hc, show 2 * t + c + 1 - 2 * t = c + 1 by omega,
        show 2 * t + c + 2 - t = t + c + 2 by omega,
        show 2 * t + c + 2 - (t + 1) = t + c + 1 by omega]
      ring
  rw [Fin.sum_univ_eq_sum_range fun p => n + m + 1 - 2 * p, h _ le_rfl]
  rcases le_total n m with h1 | h1
  · rw [min_eq_left h1, show n + m + 2 - (n + 1) = m + 1 by omega]
  · rw [min_eq_right h1, show n + m + 2 - (m + 1) = n + 1 by omega, mul_comm]

/-- For `q` not a root of unity `V_n ⊗ V_m` is the direct sum of the modules `V_{n+m-2p}`. -/
theorem exists_inverse (hq : ∀ n : ℕ, n ≠ 0 → qInt q (n : ℤ) ≠ 0) :
    ∃ N : Matrix (Σ p : Fin (min n m + 1), Fin (n + m + 1 - 2 * p)) (Fin (n + 1) × Fin (m + 1)) k,
      total q n m * N = 1 ∧ N * total q n m = 1 := by
  have h1 : Function.Injective (total q n m).mulVecLin :=
    (injective_iff_map_eq_zero _).2 fun y hy => eq_zero_of_total_mulVec hq hy
  have h2 : Module.finrank k ((Σ p : Fin (min n m + 1), Fin (n + m + 1 - 2 * p)) → k) =
      Module.finrank k (Fin (n + 1) × Fin (m + 1) → k) := by
    simp [sum_dim]
  let e := LinearEquiv.ofInjectiveOfFinrankEq _ h1 h2
  have h3 : LinearMap.toMatrix' e.toLinearMap = total q n m := LinearMap.toMatrix'_toLin' _
  refine ⟨LinearMap.toMatrix' e.symm.toLinearMap, ?_, ?_⟩
  · rw [← h3, ← LinearMap.toMatrix'_comp, e.comp_symm, LinearMap.toMatrix'_id]
  · rw [← h3, ← LinearMap.toMatrix'_comp, e.symm_comp, LinearMap.toMatrix'_id]

/-- The coordinates of `F x`. -/
theorem F_mulVec_apply (x : ℕ → ℕ → k) (i : Fin (n + 1)) (j : Fin (m + 1)) :
    (tensor q n m).F.mulVec (fun y : Fin (n + 1) × Fin (m + 1) => x y.1 y.2) (i, j) =
      (if (i : ℕ) = 0 then 0 else x (i - 1) j) +
        ((q ^ (2 * (i : ℤ) - n) : kˣ) : k) * if (j : ℕ) = 0 then 0 else x i (j - 1) := by
  have hF (i i' : Fin (n + 1)) (j j' : Fin (m + 1)) : (tensor q n m).F (i, j) (i', j') =
      (if (i : ℕ) = i' + 1 then 1 else 0) * (if j = j' then 1 else 0) +
        (if i = i' then ((q ^ (2 * (i : ℤ) - n) : kˣ) : k) else 0) *
          (if (j : ℕ) = j' + 1 then 1 else 0) := by
    have h1 : (vermaQuotient q n).Kinv i i' =
        if i = i' then ((q ^ (2 * (i : ℤ) - n) : kˣ) : k) else 0 := by
      refine (WeightModuleB.Kinv_apply (vermaQuotient q n) i i').trans ?_
      have h : -(vermaQuotient q n).wt i = 2 * (i : ℤ) - n := by
        change -((n : ℤ) - 2 * (i : ℕ)) = _
        ring
      rw [h]
      rfl
    rw [← h1]
    rfl
  have hs (l : ℕ) (a : Fin (l + 1)) (f : ℕ → k) : ∑ b : Fin (l + 1),
      (if (a : ℕ) = b + 1 then 1 else 0) * f b = if (a : ℕ) = 0 then 0 else f (a - 1) := by
    split_ifs with ha
    · exact Finset.sum_eq_zero fun b _ => by rw [if_neg (by omega), zero_mul]
    · rw [Finset.sum_eq_single (⟨a - 1, by omega⟩ : Fin (l + 1)) (fun b _ hb => ?_) (by simp),
        if_pos (show (a : ℕ) = a - 1 + 1 by omega), one_mul]
      rw [if_neg fun h => hb (Fin.ext (by simp only; omega)), zero_mul]
  refine (Fintype.sum_prod_type fun y : Fin (n + 1) × Fin (m + 1) =>
    (tensor q n m).F (i, j) y * x y.1 y.2).trans ((Fintype.sum_congr _ _ fun i' : Fin (n + 1) =>
      Fintype.sum_congr _ _ fun j' : Fin (m + 1) =>
        congrArg (· * x i' j') (hF i i' j j')).trans ?_)
  simp only [add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [← hs n i fun b => x b j]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.sum_eq_single j (fun b _ hb => ?_) (by simp), if_pos rfl, mul_one]
    rw [if_neg hb.symm, mul_zero, zero_mul]
  · rw [Finset.sum_eq_single i (fun b _ hb => ?_) (by simp), ← hs m j fun b => x i b,
      Finset.mul_sum]
    · simp only [if_true, mul_assoc]
    · simp [hb.symm]

/-- The entries of the column with index `a + 1`, from those of the column before. -/
theorem clebschGordan_apply_succ (x : ℕ → ℕ → k) {a : ℕ} (ha : a + 1 < n + m + 1 - 2 * p)
    (hx : ∀ (i : Fin (n + 1)) (j : Fin (m + 1)),
      clebschGordan q n m p (i, j) ⟨a, by omega⟩ = x i j) (i : Fin (n + 1)) (j : Fin (m + 1)) :
    clebschGordan q n m p (i, j) ⟨a + 1, ha⟩ = (if (i : ℕ) = 0 then 0 else x (i - 1) j) +
      ((q ^ (2 * (i : ℤ) - n) : kˣ) : k) * if (j : ℕ) = 0 then 0 else x i (j - 1) := by
  rw [← F_mulVec_apply x i j]
  let F : Matrix (Fin (n + 1) × Fin (m + 1)) (Fin (n + 1) × Fin (m + 1)) k := (tensor q n m).F
  have h : (F ^ (a + 1)).mulVec (clebschGordanVector q n m p) =
      F.mulVec ((F ^ a).mulVec (clebschGordanVector q n m p)) := by
    rw [pow_succ', Matrix.mulVec_mulVec]
  exact (congrFun h (i, j)).trans (congrFun (congrArg F.mulVec (funext fun y => hx y.1 y.2)) (i, j))

/-- The copy of `V_2` in `V_1 ⊗ V_1` has the basis `v₀ ⊗ w₀`, `v₁ ⊗ w₀ + q⁻¹ v₀ ⊗ w₁`,
`(q + q⁻¹) v₁ ⊗ w₁`. -/
theorem clebschGordan_one_one_zero (i j : Fin 2) :
    clebschGordan q 1 1 0 (i, j) 0 = (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) k) i j ∧
    clebschGordan q 1 1 0 (i, j) 1 =
      (!![0, (q : k)⁻¹; 1, 0] : Matrix (Fin 2) (Fin 2) k) i j ∧
    clebschGordan q 1 1 0 (i, j) 2 =
      (!![0, 0; 0, (q : k) + (q : k)⁻¹] : Matrix (Fin 2) (Fin 2) k) i j := by
  let x₀ (i j : ℕ) : k := if i = 0 ∧ j = 0 then 1 else 0
  let x₁ (i j : ℕ) : k := if i = 1 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then (q : k)⁻¹ else 0
  have h0 (i : Fin (1 + 1)) (j : Fin (1 + 1)) :
      clebschGordan q 1 1 0 (i, j) ⟨0, by omega⟩ = x₀ i j := by
    refine (congrFun (Matrix.one_mulVec (clebschGordanVector q 1 1 0)) (i, j)).trans ?_
    fin_cases i <;> fin_cases j <;> simp [clebschGordanVector, x₀]
  have h1 (i : Fin (1 + 1)) (j : Fin (1 + 1)) :
      clebschGordan q 1 1 0 (i, j) ⟨1, by omega⟩ = x₁ i j := by
    refine (clebschGordan_apply_succ x₀ _ h0 i j).trans ?_
    fin_cases i <;> fin_cases j <;> simp [x₀, x₁]
  have h2 := clebschGordan_apply_succ x₁ (by omega) h1 i j
  refine ⟨(h0 i j).trans ?_, (h1 i j).trans ?_, h2.trans ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [x₀]
  · fin_cases i <;> fin_cases j <;> simp [x₁]
  · fin_cases i <;> fin_cases j <;> simp [x₁, add_comm]

/-- The copy of `V_0` in `V_1 ⊗ V_1` is spanned by `v₀ ⊗ w₁ - q⁻¹ v₁ ⊗ w₀`. -/
theorem clebschGordan_one_one_one (i j : Fin 2) : clebschGordan q 1 1 1 (i, j) 0 =
    (!![0, 1; -(q : k)⁻¹, 0] : Matrix (Fin 2) (Fin 2) k) i j := by
  refine (congrFun (Matrix.one_mulVec (clebschGordanVector q 1 1 1)) (i, j)).trans ?_
  fin_cases i <;> fin_cases j <;> simp [clebschGordanVector]

/-- For `q` the imaginary unit `[2]` vanishes and `V_1 ⊗ V_1` is not the sum of `V_2` and `V_0`. -/
theorem not_exists_inverse_I :
    ¬ ∃ N : Matrix (Σ p : Fin (min 1 1 + 1), Fin (1 + 1 + 1 - 2 * p)) (Fin (1 + 1) × Fin (1 + 1)) ℂ,
      total (Units.mk0 Complex.I Complex.I_ne_zero) 1 1 * N = 1 ∧
        N * total (Units.mk0 Complex.I Complex.I_ne_zero) 1 1 = 1 := by
  rintro ⟨N, -, h⟩
  let q := Units.mk0 Complex.I Complex.I_ne_zero
  let z : Σ p : Fin (min 1 1 + 1), Fin (1 + 1 + 1 - 2 * p) := ⟨0, ⟨2, by simp⟩⟩
  have h1 := congrFun (congrFun h z) z
  rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_zero fun x _ => ?_] at h1
  · exact zero_ne_one h1
  · refine mul_eq_zero_of_right _ ?_
    let x₀ (i j : ℕ) : ℂ := if i + j = 0 then 1 else 0
    let f (x : ℕ → ℕ → ℂ) (i j : ℕ) : ℂ := (if i = 0 then 0 else x (i - 1) j) +
      ((q ^ (2 * (i : ℤ) - (1 : ℕ)) : ℂˣ) : ℂ) * if j = 0 then 0 else x i (j - 1)
    have h2 (x : ℕ → ℕ → ℂ) : (tensor q 1 1).F.mulVec
        (fun y : Fin (1 + 1) × Fin (1 + 1) => x y.1 y.2) =
          fun y : Fin (1 + 1) × Fin (1 + 1) => f x y.1 y.2 :=
      funext fun y => F_mulVec_apply x y.1 y.2
    have h3 : clebschGordanVector q 1 1 0 = fun y => x₀ y.1 y.2 := by
      ext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [clebschGordanVector, x₀]
    let F : Matrix (Fin (1 + 1) × Fin (1 + 1)) (Fin (1 + 1) × Fin (1 + 1)) ℂ := (tensor q 1 1).F
    have h4 : (F ^ 2).mulVec (clebschGordanVector q 1 1 0) = fun y => f (f x₀) y.1 y.2 := by
      rw [pow_two, ← Matrix.mulVec_mulVec, h3]
      exact (congrArg F.mulVec (h2 x₀)).trans (h2 (f x₀))
    refine (congrFun h4 x).trans ?_
    obtain ⟨i, j⟩ := x
    fin_cases i <;> fin_cases j <;> simp [f, x₀, q]

end Published3.ClebschGordanTest
