import Canon.RepresentationTheory.QuantumGroup.HabiroLe.CartanDatum.SlTwoBraiding
import Mathlib.Tactic.NoncommRing

noncomputable section

open TensorProduct

namespace QuantumGroup.SlTwoRMatrix

open DrinfeldJimbo

section Algebra

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- If `x g = c g x` then `x gⁿ = cⁿ gⁿ x`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem mul_pow_of_mul {x g : A} {c : K} (h : x * g = c • (g * x)) (n : ℕ) :
    x * g ^ n = c ^ n • (g ^ n * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h, mul_smul_comm, smul_smul,
      pow_succ, mul_assoc]

/-- The commutator of `E` with a power of `F` in a quotient of `U_q(sl₂)`:
`(w - w⁻¹)² [E, F^{n+1}] = (w^{n+1} - w^{-(n+1)}) F^n (w^{-n} K - w^n K⁻¹)`.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem comm_f_pow (x : K) (hx : x ≠ 0) (e f kp km : A)
    (hkf : kp * f = (x ^ 2)⁻¹ • (f * kp)) (hmf : km * f = x ^ 2 • (f * km))
    (hef : (x - x⁻¹) • (e * f - f * e) = kp - km) (n : ℕ) :
    (x - x⁻¹) ^ 2 • (e * f ^ (n + 1) - f ^ (n + 1) * e) =
      (x ^ (n + 1) - (x ^ (n + 1))⁻¹) • (f ^ n * ((x ^ n)⁻¹ • kp - x ^ n • km)) := by
  induction n with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, inv_one, one_smul, one_mul]
    rw [pow_two, mul_smul, hef]
  | succ n ih =>
    have split : e * f ^ (n + 1 + 1) - f ^ (n + 1 + 1) * e =
        (e * f ^ (n + 1) - f ^ (n + 1) * e) * f + f ^ (n + 1) * (e * f - f * e) := by
      rw [pow_succ f (n + 1)]
      noncomm_ring
    rw [split, smul_add, ← smul_mul_assoc, ih, pow_two, mul_smul,
      ← mul_smul_comm (x - x⁻¹) (f ^ (n + 1)) (e * f - f * e), hef]
    simp only [smul_mul_assoc, mul_sub, sub_mul, mul_smul_comm, mul_assoc, hkf, hmf]
    simp only [← mul_assoc, ← pow_succ]
    match_scalars <;> field_simp <;> ring

/-- The commutator of a power of `E` with `F` in a quotient of `U_q(sl₂)`:
`(w - w⁻¹)² [E^{n+1}, F] = (w^{n+1} - w^{-(n+1)}) E^n (w^n K - w^{-n} K⁻¹)`.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem comm_e_pow (x : K) (hx : x ≠ 0) (e f kp km : A)
    (hke : kp * e = x ^ 2 • (e * kp)) (hme : km * e = (x ^ 2)⁻¹ • (e * km))
    (hef : (x - x⁻¹) • (e * f - f * e) = kp - km) (n : ℕ) :
    (x - x⁻¹) ^ 2 • (e ^ (n + 1) * f - f * e ^ (n + 1)) =
      (x ^ (n + 1) - (x ^ (n + 1))⁻¹) • (e ^ n * (x ^ n • kp - (x ^ n)⁻¹ • km)) := by
  induction n with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, inv_one, one_smul, one_mul]
    rw [pow_two, mul_smul, hef]
  | succ n ih =>
    have split : e ^ (n + 1 + 1) * f - f * e ^ (n + 1 + 1) =
        e ^ (n + 1) * (e * f - f * e) + (e ^ (n + 1) * f - f * e ^ (n + 1)) * e := by
      rw [pow_succ e (n + 1)]
      noncomm_ring
    rw [split, smul_add, ← smul_mul_assoc _ (_ - _) e, ih, pow_two, mul_smul,
      ← mul_smul_comm (x - x⁻¹) (e ^ (n + 1)) (e * f - f * e), hef]
    simp only [smul_mul_assoc, mul_sub, sub_mul, mul_smul_comm, mul_assoc, hke, hme]
    simp only [← mul_assoc, ← pow_succ]
    match_scalars <;> field_simp <;> ring

end Algebra

section Theta

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The coefficients of the quasi-R-matrix of `U_q(sl₂)`: `c_0 = 1`,
`c_{n+1} = c_n (w - w⁻¹)² w^n / (w^{n+1} - w^{-(n+1)})`, so `c_n = w^{n(n-1)/2} (w - w⁻¹)^n / [n]!`.
Where `w = 0` or `w^{2(n+1)} = 1` the division is by zero and gives `0` (Lean's convention);
`theta_mul_E`, `theta_mul_F` assume `w ≠ 0`, `w^{n+1} ≠ w^{-(n+1)}`, true for `w = v_i` generic.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def thetaCoeff (x : K) : ℕ → K
  | 0 => 1
  | n + 1 => thetaCoeff x n * (x - x⁻¹) ^ 2 * x ^ n / (x ^ (n + 1) - (x ^ (n + 1))⁻¹)

/-- The quasi-R-matrix `Θ_N = Σ_{n < N} c_n F^n ⊗ E^n` acting on `V ⊗ V`, for operators `E`, `F`
of `V`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def theta (x : K) (N : ℕ) (e f : Module.End K V) : Module.End K (V ⊗[K] V) :=
  ∑ n ∈ Finset.range N, thetaCoeff x n • TensorProduct.map (f ^ n) (e ^ n)

/-- `map (a - b) g = map a g - map b g`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem map_sub_left' (a b g : Module.End K V) :
    TensorProduct.map (a - b) g = TensorProduct.map a g - TensorProduct.map b g := by
  rw [sub_eq_add_neg, sub_eq_add_neg, map_add_left, ← neg_one_smul K b, map_smul_left,
    neg_one_smul K (TensorProduct.map b g)]

/-- `map g (a - b) = map g a - map g b`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem map_sub_right' (a b g : Module.End K V) :
    TensorProduct.map g (a - b) = TensorProduct.map g a - TensorProduct.map g b := by
  rw [sub_eq_add_neg, sub_eq_add_neg, map_add_right, ← neg_one_smul K b, map_smul_right,
    neg_one_smul K (TensorProduct.map g b)]

/-- `Θ_N` intertwines `Δ(E) = E ⊗ 1 + K ⊗ E` with `E ⊗ 1 + K⁻¹ ⊗ E`, when `E^N = 0`:
`Θ_N (E ⊗ 1 + K ⊗ E) = (E ⊗ 1 + K⁻¹ ⊗ E) Θ_N`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem theta_mul_E (x : K) (hx : x ≠ 0) (hgen : ∀ n : ℕ, x ^ (n + 1) - (x ^ (n + 1))⁻¹ ≠ 0)
    (N : ℕ) (e f kp km : Module.End K V)
    (hkf : kp * f = (x ^ 2)⁻¹ • (f * kp)) (hmf : km * f = x ^ 2 • (f * km))
    (hef : (x - x⁻¹) • (e * f - f * e) = kp - km) (heN : e ^ N = 0) :
    theta x N e f * (TensorProduct.map e 1 + TensorProduct.map kp e) =
      (TensorProduct.map e 1 + TensorProduct.map km e) * theta x N e f := by
  have hs : (x - x⁻¹) ^ 2 ≠ 0 := pow_ne_zero 2 (by simpa using hgen 0)
  have key : ∀ n : ℕ, thetaCoeff x (n + 1) • (e * f ^ (n + 1) - f ^ (n + 1) * e) +
      thetaCoeff x n • (km * f ^ n - f ^ n * kp) = 0 := by
    intro n
    have h := comm_f_pow x hx e f kp km hkf hmf hef n
    have hm := mul_pow_of_mul hmf n
    refine (smul_eq_zero.mp ?_).resolve_left hs
    rw [smul_add, smul_comm _ (thetaCoeff x (n + 1)), h, smul_comm _ (thetaCoeff x n),
      mul_sub, hm]
    simp only [mul_smul_comm]
    have hd := hgen n
    rw [thetaCoeff]
    generalize x ^ (n + 1) - (x ^ (n + 1))⁻¹ = D at hd ⊢
    match_scalars <;> field_simp <;> ring
  let A : ℕ → Module.End K (V ⊗[K] V) := fun n =>
    thetaCoeff x n • TensorProduct.map (e * f ^ n - f ^ n * e) (e ^ n)
  let B : ℕ → Module.End K (V ⊗[K] V) := fun n =>
    thetaCoeff x n • TensorProduct.map (km * f ^ n - f ^ n * kp) (e ^ (n + 1))
  have hsum : (TensorProduct.map e 1 + TensorProduct.map km e) * theta x N e f =
      theta x N e f * (TensorProduct.map e 1 + TensorProduct.map kp e) +
        ∑ n ∈ Finset.range N, (A n + B n) := by
    simp only [theta, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [A, B, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, ← TensorProduct.map_mul,
      map_sub_left', mul_one, one_mul, ← pow_succ, ← pow_succ', smul_add, smul_sub]
    abel
  have hzero : ∑ n ∈ Finset.range N, (A n + B n) = 0 := by
    rcases N with _ | M
    · simp
    rw [Finset.sum_add_distrib, Finset.sum_range_succ' A, Finset.sum_range_succ B]
    have hA0 : A 0 = 0 := by simp [A]
    have hBM : B M = 0 := by simp [B, heN]
    rw [hA0, hBM, add_zero, add_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun n _ => ?_
    simp only [A, B]
    rw [← map_smul_left, ← map_smul_left, ← map_add_left, key, map_zero_left]
  rw [hsum, hzero, add_zero]

/-- `Θ_N` intertwines `Δ(F) = F ⊗ K⁻¹ + 1 ⊗ F` with `F ⊗ K + 1 ⊗ F`, when `F^N = 0`:
`Θ_N (F ⊗ K⁻¹ + 1 ⊗ F) = (F ⊗ K + 1 ⊗ F) Θ_N`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem theta_mul_F (x : K) (hx : x ≠ 0) (hgen : ∀ n : ℕ, x ^ (n + 1) - (x ^ (n + 1))⁻¹ ≠ 0)
    (N : ℕ) (e f kp km : Module.End K V)
    (hke : kp * e = x ^ 2 • (e * kp)) (hme : km * e = (x ^ 2)⁻¹ • (e * km))
    (hef : (x - x⁻¹) • (e * f - f * e) = kp - km) (hfN : f ^ N = 0) :
    theta x N e f * (TensorProduct.map f km + TensorProduct.map 1 f) =
      (TensorProduct.map f kp + TensorProduct.map 1 f) * theta x N e f := by
  have hs : (x - x⁻¹) ^ 2 ≠ 0 := pow_ne_zero 2 (by simpa using hgen 0)
  have key : ∀ n : ℕ, thetaCoeff x (n + 1) • (f * e ^ (n + 1) - e ^ (n + 1) * f) +
      thetaCoeff x n • (kp * e ^ n - e ^ n * km) = 0 := by
    intro n
    have h := comm_e_pow x hx e f kp km hke hme hef n
    have hk := mul_pow_of_mul hke n
    refine (smul_eq_zero.mp ?_).resolve_left hs
    rw [smul_add, smul_comm _ (thetaCoeff x (n + 1)),
      ← neg_sub (e ^ (n + 1) * f) (f * e ^ (n + 1)), smul_neg, h,
      smul_comm _ (thetaCoeff x n), hk]
    simp only [mul_sub, mul_smul_comm]
    have hd := hgen n
    rw [thetaCoeff]
    generalize x ^ (n + 1) - (x ^ (n + 1))⁻¹ = D at hd ⊢
    match_scalars <;> field_simp <;> ring
  let A : ℕ → Module.End K (V ⊗[K] V) := fun n =>
    thetaCoeff x n • TensorProduct.map (f ^ n) (f * e ^ n - e ^ n * f)
  let B : ℕ → Module.End K (V ⊗[K] V) := fun n =>
    thetaCoeff x n • TensorProduct.map (f ^ (n + 1)) (kp * e ^ n - e ^ n * km)
  have hsum : (TensorProduct.map f kp + TensorProduct.map 1 f) * theta x N e f =
      theta x N e f * (TensorProduct.map f km + TensorProduct.map 1 f) +
        ∑ n ∈ Finset.range N, (A n + B n) := by
    simp only [theta, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [A, B, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, ← TensorProduct.map_mul,
      map_sub_right', mul_one, one_mul, ← pow_succ, ← pow_succ', smul_add, smul_sub]
    abel
  have hzero : ∑ n ∈ Finset.range N, (A n + B n) = 0 := by
    rcases N with _ | M
    · simp
    rw [Finset.sum_add_distrib, Finset.sum_range_succ' A, Finset.sum_range_succ B]
    have hA0 : A 0 = 0 := by simp [A]
    have hBM : B M = 0 := by simp [B, hfN]
    rw [hA0, hBM, add_zero, add_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun n _ => ?_
    simp only [A, B]
    rw [← map_smul_right, ← map_smul_right, ← map_add_right, key, map_zero_right]
  rw [hsum, hzero, add_zero]

/-- `Θ_N` is invertible when `F^N = 0` and `N ≥ 1`: it is `1 + X g(X)` with `X = F ⊗ E` nilpotent
and `g(X)` a polynomial in `X`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem isUnit_theta (x : K) (N : ℕ) (hN : 0 < N) (e f : Module.End K V) (hfN : f ^ N = 0) :
    IsUnit (theta x N e f) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  set X := TensorProduct.map f e with hX
  have hpow : ∀ n, TensorProduct.map (f ^ n) (e ^ n) = X ^ n := fun n =>
    (TensorProduct.map_pow f e n).symm
  have hnil : IsNilpotent X := ⟨M + 1, by rw [← hpow, hfN, map_zero_left]⟩
  let g : Module.End K (V ⊗[K] V) :=
    ∑ n ∈ Finset.range M, thetaCoeff x (n + 1) • X ^ n
  have hθ : theta x (M + 1) e f = 1 + X * g := by
    simp only [theta, hpow, g, Finset.mul_sum, mul_smul_comm, ← pow_succ']
    rw [Finset.sum_range_succ', add_comm]
    simp [thetaCoeff]
  have hc : Commute X g :=
    Commute.sum_right _ _ _ fun n _ => ((Commute.refl X).pow_right n).smul_right _
  rw [hθ]
  exact (hc.isNilpotent_mul_right hnil).isUnit_one_add

end Theta

section Relations

variable {k : Type*} [Field k]

open SlTwoModule

/-- An entry of `F^n` on `V_N` at `(i, j)` is zero unless `i = j + n`.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem fMat_pow_ne_zero {N n : ℕ} {i j : Fin N} (h : (fMat (k := k) N ^ n) i j ≠ 0) :
    (i : ℕ) = j + n := by
  induction n generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply] at h
    split_ifs at h with hij
    · simp [hij]
    · exact absurd rfl h
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply] at h
    obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 := ih (left_ne_zero_of_mul hl)
    have h2 := right_ne_zero_of_mul hl
    simp only [fMat, Matrix.of_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at h2
    omega

/-- An entry of `E^n` on `V_N` at `(i, j)` is zero unless `j = i + n`.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem eMat_pow_ne_zero {w : (RatFunc k)ˣ} {N n : ℕ} {i j : Fin N}
    (h : (eMat w N ^ n) i j ≠ 0) : (j : ℕ) = i + n := by
  induction n generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply] at h
    split_ifs at h with hij
    · simp [hij]
    · exact absurd rfl h
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply] at h
    obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 := ih (left_ne_zero_of_mul hl)
    have h2 := right_ne_zero_of_mul hl
    simp only [eMat, Matrix.of_apply, ne_eq, ite_eq_right_iff, not_forall] at h2
    obtain ⟨h2, -⟩ := h2
    omega

/-- `F^N = 0` on `V_N`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem rep_F_pow (D : CartanDatum Unit) (N : ℕ) : rep k D N (F ()) ^ N = 0 := by
  have hm : fMat (k := k) N ^ N = 0 := by
    ext i j
    by_contra h
    have := fMat_pow_ne_zero h
    omega
  simp only [rep, AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom, matRep_F]
  rw [← map_pow, hm, map_zero]

/-- `E^N = 0` on `V_N`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem rep_E_pow (D : CartanDatum Unit) (N : ℕ) : rep k D N (E ()) ^ N = 0 := by
  have hm : eMat (param (k := k) D) N ^ N = 0 := by
    ext i j
    by_contra h
    have := eMat_pow_ne_zero h
    omega
  simp only [rep, AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom, matRep_E]
  rw [← map_pow, hm, map_zero]

/-- `v_i^{n+1} ≠ v_i^{-(n+1)}` in `k(v)`: the parameter is not a root of unity.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem param_pow_sub_inv_ne_zero (D : CartanDatum Unit) (n : ℕ) :
    ((param (k := k) D : RatFunc k)) ^ (n + 1) -
      (((param (k := k) D : RatFunc k)) ^ (n + 1))⁻¹ ≠ 0 := by
  obtain ⟨m, hm, hf⟩ := D.exists_form_single_self ()
  have hg : (Matrix.of D.pairing) () () / 2 = (m : ℤ) := by
    simp only [CartanDatum.pairing, Matrix.of_apply, hf]
    omega
  have hX : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  simp only [param, hg, ratParam, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_mk0,
    ← pow_mul]
  intro h
  have hXp : (RatFunc.X : RatFunc k) ^ (m * (n + 1)) ≠ 0 := pow_ne_zero _ hX
  have h1 :
      (RatFunc.X : RatFunc k) ^ (m * (n + 1)) * (RatFunc.X : RatFunc k) ^ (m * (n + 1)) = 1 := by
    rw [sub_eq_zero] at h
    have h' := mul_inv_cancel₀ hXp
    rw [← h] at h'
    exact h'
  have h2 : (RatFunc.X : RatFunc k) ^ (2 * (m * (n + 1))) - 1 = 0 := by
    rw [two_mul, pow_add, h1, sub_self]
  have hpos : 0 < 2 * (m * (n + 1)) := by
    have : 0 < m * (n + 1) := Nat.mul_pos hm n.succ_pos
    omega
  have hp : (Polynomial.X ^ (2 * (m * (n + 1))) - Polynomial.C 1 : Polynomial k) ≠ 0 :=
    Polynomial.X_pow_sub_C_ne_zero hpos 1
  apply hp
  apply RatFunc.algebraMap_injective k
  simpa [RatFunc.algebraMap_X] using h2

/-- `K_α F = v_i^{-2} F K_α` on `V_N`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem rep_Kp_mul_F (D : CartanDatum Unit) (N : ℕ) :
    rep k D N (K ((1 : Matrix Unit Unit ℤ) ())) * rep k D N (F ()) =
      (((param (k := k) D : RatFunc k)) ^ 2)⁻¹ •
        (rep k D N (F ()) * rep k D N (K ((1 : Matrix Unit Unit ℤ) ()))) := by
  simp only [rep, AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom, matRep_F,
    matRep_K, Matrix.one_apply_eq]
  rw [← map_mul, ← map_mul, ← map_smul, kMat_mul_fMat]
  congr 2
  all_goals simp [zpow_neg]

/-- `K_α⁻¹ F = v_i^{2} F K_α⁻¹` on `V_N`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem rep_Km_mul_F (D : CartanDatum Unit) (N : ℕ) :
    rep k D N (K (-(1 : Matrix Unit Unit ℤ) ())) * rep k D N (F ()) =
      ((param (k := k) D : RatFunc k)) ^ 2 •
        (rep k D N (F ()) * rep k D N (K (-(1 : Matrix Unit Unit ℤ) ()))) := by
  simp only [rep, AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom, matRep_F,
    matRep_K, Pi.neg_apply, Matrix.one_apply_eq]
  rw [← map_mul, ← map_mul, ← map_smul, kMat_mul_fMat]
  congr 2

/-- `K_α E = v_i^{2} E K_α` on `V_N`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem rep_Kp_mul_E (D : CartanDatum Unit) (N : ℕ) :
    rep k D N (K ((1 : Matrix Unit Unit ℤ) ())) * rep k D N (E ()) =
      ((param (k := k) D : RatFunc k)) ^ 2 •
        (rep k D N (E ()) * rep k D N (K ((1 : Matrix Unit Unit ℤ) ()))) := by
  simp only [rep, AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom, matRep_E,
    matRep_K, Matrix.one_apply_eq]
  rw [← map_mul, ← map_mul, ← map_smul, kMat_mul_eMat]
  congr 2

/-- `K_α⁻¹ E = v_i^{-2} E K_α⁻¹` on `V_N`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem rep_Km_mul_E (D : CartanDatum Unit) (N : ℕ) :
    rep k D N (K (-(1 : Matrix Unit Unit ℤ) ())) * rep k D N (E ()) =
      (((param (k := k) D : RatFunc k)) ^ 2)⁻¹ •
        (rep k D N (E ()) * rep k D N (K (-(1 : Matrix Unit Unit ℤ) ()))) := by
  simp only [rep, AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom, matRep_E,
    matRep_K, Pi.neg_apply, Matrix.one_apply_eq]
  rw [← map_mul, ← map_mul, ← map_smul, kMat_mul_eMat]
  congr 2
  all_goals simp [zpow_neg]

/-- `(v_i - v_i⁻¹)(E F - F E) = K_α - K_α⁻¹` on `V_N`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem rep_E_F_comm (D : CartanDatum Unit) (N : ℕ) :
    ((param (k := k) D : RatFunc k) - (param (k := k) D : RatFunc k)⁻¹) •
        (rep k D N (E ()) * rep k D N (F ()) - rep k D N (F ()) * rep k D N (E ())) =
      rep k D N (K ((1 : Matrix Unit Unit ℤ) ())) -
        rep k D N (K (-(1 : Matrix Unit Unit ℤ) ())) := by
  have hx := param_sub_inv_ne_zero (k := k) D
  simp only [Units.val_inv_eq_inv_val] at hx
  simp only [rep, AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom, matRep_E,
    matRep_F, matRep_K, Pi.neg_apply, Matrix.one_apply_eq]
  rw [← map_mul, ← map_mul, ← map_sub, ← map_smul, ← map_sub,
    eMat_fMat_commutator _ (param_sub_inv_ne_zero D)]
  congr 1
  simp only [Units.val_inv_eq_inv_val, smul_smul]
  rw [mul_inv_cancel₀ hx, one_smul]

/-- `K_μ E = v_i^{2μ} E K_μ` on `V_N`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem rep_K_mul_E (D : CartanDatum Unit) (N : ℕ) (μ : Unit → ℤ) :
    rep k D N (K μ) * rep k D N (E ()) =
      ((param D ^ (2 * μ ()) : (RatFunc k)ˣ) : RatFunc k) •
        (rep k D N (E ()) * rep k D N (K μ)) := by
  simp only [rep, AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom, matRep_E,
    matRep_K]
  rw [← map_mul, ← map_mul, ← map_smul, kMat_mul_eMat]

/-- The value of `ρ_N(x)` at `e_a` has coordinates the column `a` of the matrix of `x`.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem rep_single_apply (D : CartanDatum Unit) (N : ℕ) (x : UqRoot k (Matrix.of D.pairing)) (a i : Fin N) :
    rep k D N x (Pi.single a 1) i = matRep k D N x i a := by
  simp [rep]

end Relations

section Braiding

variable {k : Type*} [Field k]

open SlTwoModule

/-- The exponent of the Cartan part: `((N-1-2a)(N-1-2b) + (N-1)²)/2`, written without division.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def cartanExp (N : ℕ) (a b : Fin N) : ℤ :=
  ((N : ℤ) - 1) ^ 2 - ((N : ℤ) - 1) * ((a : ℤ) + b) + 2 * (a : ℤ) * b

/-- The tensor basis `e_a ⊗ e_b` of `k(v)^N ⊗ k(v)^N`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem basisFun_tensor_apply (N : ℕ) (a b : Fin N) :
    ((Pi.basisFun (RatFunc k) (Fin N)).tensorProduct (Pi.basisFun (RatFunc k) (Fin N))) (a, b) =
      Pi.single a 1 ⊗ₜ Pi.single b 1 := by
  rw [Module.Basis.tensorProduct_apply, Pi.basisFun_apply, Pi.basisFun_apply]

/-- `u ⊗ v = Σ_{i,j} u_i v_j e_i ⊗ e_j`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem tmul_eq_sum (N : ℕ) (u v : Fin N → RatFunc k) :
    u ⊗ₜ[RatFunc k] v = ∑ i, ∑ j, (u i * v j) • (Pi.single i 1 ⊗ₜ Pi.single j 1) := by
  conv_lhs => rw [← (Pi.basisFun (RatFunc k) (Fin N)).sum_repr u,
    ← (Pi.basisFun (RatFunc k) (Fin N)).sum_repr v]
  simp only [sum_tmul, tmul_sum, Pi.basisFun_repr, Pi.basisFun_apply, smul_tmul_smul]
  rw [Finset.sum_comm]

/-- The Cartan part `D_N = w^{H ⊗ H / 2}` (times the unit `w^{(N-1)²/2}`) on `V_N ⊗ V_N`:
`e_a ⊗ e_b ↦ w^{cartanExp N a b} e_a ⊗ e_b`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def cartanPart (w : (RatFunc k)ˣ) (N : ℕ) :
    Module.End (RatFunc k) ((Fin N → RatFunc k) ⊗[RatFunc k] (Fin N → RatFunc k)) :=
  ((Pi.basisFun (RatFunc k) (Fin N)).tensorProduct (Pi.basisFun (RatFunc k) (Fin N))).constr
    (RatFunc k) fun p =>
      ((w ^ cartanExp N p.1 p.2 : (RatFunc k)ˣ) : RatFunc k) • (Pi.single p.1 1 ⊗ₜ Pi.single p.2 1)

/-- `D_N (e_a ⊗ e_b) = w^{cartanExp N a b} e_a ⊗ e_b`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem cartanPart_single (w : (RatFunc k)ˣ) (N : ℕ) (a b : Fin N) :
    cartanPart w N (Pi.single a 1 ⊗ₜ Pi.single b 1) =
      ((w ^ cartanExp N a b : (RatFunc k)ˣ) : RatFunc k) • (Pi.single a 1 ⊗ₜ Pi.single b 1) := by
  rw [← basisFun_tensor_apply, cartanPart, Module.Basis.constr_basis, basisFun_tensor_apply]

/-- `D_N (u ⊗ v) = Σ_{i,j} u_i v_j w^{cartanExp N i j} e_i ⊗ e_j`.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem cartanPart_tmul (w : (RatFunc k)ˣ) (N : ℕ) (u v : Fin N → RatFunc k) :
    cartanPart w N (u ⊗ₜ v) = ∑ i, ∑ j,
      (u i * v j * ((w ^ cartanExp N i j : (RatFunc k)ˣ) : RatFunc k)) •
        (Pi.single i 1 ⊗ₜ Pi.single j 1) := by
  rw [tmul_eq_sum]
  simp only [map_sum, map_smul, cartanPart_single, smul_smul]

/-- `D_N (E ⊗ 1) = (E ⊗ K_α) D_N` on `V_N ⊗ V_N`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem cartanPart_mul_E_one (D : CartanDatum Unit) (N : ℕ) :
    cartanPart (param D) N * TensorProduct.map (rep k D N (E ())) 1 =
      TensorProduct.map (rep k D N (E ())) (rep k D N (K ((1 : Matrix Unit Unit ℤ) ()))) *
        cartanPart (param D) N := by
  refine ((Pi.basisFun (RatFunc k) (Fin N)).tensorProduct
    (Pi.basisFun (RatFunc k) (Fin N))).ext fun p => ?_
  obtain ⟨a, b⟩ := p
  rw [basisFun_tensor_apply]
  simp only [Module.End.mul_apply, TensorProduct.map_tmul, Module.End.one_apply]
  rw [cartanPart_single, map_smul, TensorProduct.map_tmul, cartanPart_tmul,
    tmul_eq_sum N (rep k D N (E ()) (Pi.single a 1)), Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul]
  congr 1
  simp only [rep_single_apply, matRep_E, matRep_K, eMat, kMat, Matrix.of_apply,
    Matrix.diagonal_apply, Pi.single_apply, Matrix.one_apply_eq]
  by_cases hj : j = b
  · by_cases hi : (a : ℕ) = i + 1
    · have hu : ((param D ^ cartanExp N a b : (RatFunc k)ˣ) : RatFunc k) *
          ((param D ^ (1 * weight N b) : (RatFunc k)ˣ) : RatFunc k) =
            ((param D ^ cartanExp N i b : (RatFunc k)ˣ) : RatFunc k) := by
        rw [← Units.val_mul, ← zpow_add]
        congr 2
        simp only [cartanExp, weight]
        push_cast [hi]
        ring
      simp only [hj, hi, if_true]
      rw [← hu]
      ring
    · simp [hj, hi]
  · simp [hj]

/-- `D_N (K_α⁻¹ ⊗ E) = (1 ⊗ E) D_N` on `V_N ⊗ V_N`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem cartanPart_mul_Km_E (D : CartanDatum Unit) (N : ℕ) :
    cartanPart (param D) N *
        TensorProduct.map (rep k D N (K (-(1 : Matrix Unit Unit ℤ) ()))) (rep k D N (E ())) =
      TensorProduct.map 1 (rep k D N (E ())) * cartanPart (param D) N := by
  refine ((Pi.basisFun (RatFunc k) (Fin N)).tensorProduct
    (Pi.basisFun (RatFunc k) (Fin N))).ext fun p => ?_
  obtain ⟨a, b⟩ := p
  rw [basisFun_tensor_apply]
  simp only [Module.End.mul_apply, TensorProduct.map_tmul]
  rw [cartanPart_single, map_smul, TensorProduct.map_tmul, Module.End.one_apply, cartanPart_tmul,
    tmul_eq_sum N (Pi.single a 1), Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul]
  congr 1
  simp only [rep_single_apply, matRep_E, matRep_K, eMat, kMat, Matrix.of_apply,
    Matrix.diagonal_apply, Pi.single_apply, Pi.neg_apply, Matrix.one_apply_eq]
  by_cases hi : i = a
  · by_cases hj : (b : ℕ) = j + 1
    · have hu : ((param D ^ (-1 * weight N a) : (RatFunc k)ˣ) : RatFunc k) *
          ((param D ^ cartanExp N a j : (RatFunc k)ˣ) : RatFunc k) =
            ((param D ^ cartanExp N a b : (RatFunc k)ˣ) : RatFunc k) := by
        rw [← Units.val_mul, ← zpow_add]
        congr 2
        simp only [cartanExp, weight]
        push_cast [hj]
        ring
      simp only [hj, hi, if_true]
      rw [← hu]
      ring
    · simp [hj, hi]
  · simp [hi]

/-- `D_N (F ⊗ K_α) = (F ⊗ 1) D_N` on `V_N ⊗ V_N`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem cartanPart_mul_F_Kp (D : CartanDatum Unit) (N : ℕ) :
    cartanPart (param D) N *
        TensorProduct.map (rep k D N (F ())) (rep k D N (K ((1 : Matrix Unit Unit ℤ) ()))) =
      TensorProduct.map (rep k D N (F ())) 1 * cartanPart (param D) N := by
  refine ((Pi.basisFun (RatFunc k) (Fin N)).tensorProduct
    (Pi.basisFun (RatFunc k) (Fin N))).ext fun p => ?_
  obtain ⟨a, b⟩ := p
  rw [basisFun_tensor_apply]
  simp only [Module.End.mul_apply, TensorProduct.map_tmul]
  rw [cartanPart_single, map_smul, TensorProduct.map_tmul, Module.End.one_apply, cartanPart_tmul,
    tmul_eq_sum N (rep k D N (F ()) (Pi.single a 1)), Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul]
  congr 1
  simp only [rep_single_apply, matRep_F, matRep_K, fMat, kMat, Matrix.of_apply,
    Matrix.diagonal_apply, Pi.single_apply, Matrix.one_apply_eq]
  by_cases hj : j = b
  · by_cases hi : (i : ℕ) = a + 1
    · have hu : ((param D ^ (1 * weight N b) : (RatFunc k)ˣ) : RatFunc k) *
          ((param D ^ cartanExp N i b : (RatFunc k)ˣ) : RatFunc k) =
            ((param D ^ cartanExp N a b : (RatFunc k)ˣ) : RatFunc k) := by
        rw [← Units.val_mul, ← zpow_add]
        congr 2
        simp only [cartanExp, weight]
        push_cast [hi]
        ring
      simp only [hj, hi, if_true]
      rw [← hu]
      ring
    · simp [hj, hi]
  · simp [hj]

/-- `D_N (1 ⊗ F) = (K_α⁻¹ ⊗ F) D_N` on `V_N ⊗ V_N`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem cartanPart_mul_one_F (D : CartanDatum Unit) (N : ℕ) :
    cartanPart (param D) N * TensorProduct.map 1 (rep k D N (F ())) =
      TensorProduct.map (rep k D N (K (-(1 : Matrix Unit Unit ℤ) ()))) (rep k D N (F ())) *
        cartanPart (param D) N := by
  refine ((Pi.basisFun (RatFunc k) (Fin N)).tensorProduct
    (Pi.basisFun (RatFunc k) (Fin N))).ext fun p => ?_
  obtain ⟨a, b⟩ := p
  rw [basisFun_tensor_apply]
  simp only [Module.End.mul_apply, TensorProduct.map_tmul, Module.End.one_apply]
  rw [cartanPart_single, map_smul, TensorProduct.map_tmul, cartanPart_tmul,
    tmul_eq_sum N (rep k D N (K (-(1 : Matrix Unit Unit ℤ) ())) (Pi.single a 1)),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul]
  congr 1
  simp only [rep_single_apply, matRep_F, matRep_K, fMat, kMat, Matrix.of_apply,
    Matrix.diagonal_apply, Pi.single_apply, Pi.neg_apply, Matrix.one_apply_eq]
  by_cases hi : i = a
  · by_cases hj : (j : ℕ) = b + 1
    · have hu : ((param D ^ cartanExp N a b : (RatFunc k)ˣ) : RatFunc k) *
          ((param D ^ (-1 * weight N a) : (RatFunc k)ˣ) : RatFunc k) =
            ((param D ^ cartanExp N a j : (RatFunc k)ˣ) : RatFunc k) := by
        rw [← Units.val_mul, ← zpow_add]
        congr 2
        simp only [cartanExp, weight]
        push_cast [hj]
        ring
      simp only [hj, hi, if_true]
      rw [← hu]
      ring
    · simp [hj, hi]
  · simp [hi]

/-- `D_N` commutes with `K_μ ⊗ K_μ` on `V_N ⊗ V_N`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem cartanPart_mul_K_K (D : CartanDatum Unit) (N : ℕ) (μ : Unit → ℤ) :
    cartanPart (param D) N * TensorProduct.map (rep k D N (K μ)) (rep k D N (K μ)) =
      TensorProduct.map (rep k D N (K μ)) (rep k D N (K μ)) * cartanPart (param D) N := by
  refine ((Pi.basisFun (RatFunc k) (Fin N)).tensorProduct
    (Pi.basisFun (RatFunc k) (Fin N))).ext fun p => ?_
  obtain ⟨a, b⟩ := p
  rw [basisFun_tensor_apply]
  simp only [Module.End.mul_apply, TensorProduct.map_tmul]
  rw [cartanPart_single, map_smul, TensorProduct.map_tmul, cartanPart_tmul,
    tmul_eq_sum N (rep k D N (K μ) (Pi.single a 1)), Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul]
  congr 1
  simp only [rep_single_apply, matRep_K, kMat, Matrix.diagonal_apply]
  by_cases hi : i = a
  · by_cases hj : j = b
    · simp only [hj, hi, if_true]
      ring
    · simp [hj, hi]
  · simp [hi]

/-- `D_N` is invertible: its inverse is the Cartan part at `w⁻¹`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem cartanPart_mul_cartanPart_inv (w : (RatFunc k)ˣ) (N : ℕ) :
    cartanPart w N * cartanPart w⁻¹ N = 1 ∧ cartanPart w⁻¹ N * cartanPart w N = 1 := by
  constructor <;>
  · refine ((Pi.basisFun (RatFunc k) (Fin N)).tensorProduct
      (Pi.basisFun (RatFunc k) (Fin N))).ext fun p => ?_
    obtain ⟨a, b⟩ := p
    rw [basisFun_tensor_apply]
    simp only [Module.End.mul_apply, Module.End.one_apply, cartanPart_single, map_smul,
      smul_smul, ← Units.val_mul, ← mul_zpow, mul_inv_cancel, inv_mul_cancel, one_zpow,
      Units.val_one, one_smul]

variable (k) in
/-- The braiding `Ř_N = P ∘ D_N ∘ Θ_N` of `V_N ⊗ V_N` for `U_q(sl₂)` of a Cartan datum `D` on one
vertex, `w = v_i`: `Θ_N = Σ_{n<N} c_n F^n ⊗ E^n` the quasi-R-matrix on `V_N ⊗ V_N`, `D_N` the
Cartan part `w^{H ⊗ H / 2}` times the unit `w^{(N-1)²/2}`, `P` the flip. It is invertible for
`N ≥ 1` (`isUnit_braiding`).

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def braiding (D : CartanDatum Unit) (N : ℕ) :
    Module.End (RatFunc k) ((Fin N → RatFunc k) ⊗[RatFunc k] (Fin N → RatFunc k)) :=
  (TensorProduct.comm (RatFunc k) (Fin N → RatFunc k) (Fin N → RatFunc k)).toLinearMap *
    cartanPart (param D) N *
      theta (param (k := k) D : RatFunc k) N (rep k D N (E ())) (rep k D N (F ()))

/-- `Ř_N` is invertible for `N ≥ 1`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem isUnit_braiding (D : CartanDatum Unit) {N : ℕ} (hN : 0 < N) :
    IsUnit (braiding k D N) := by
  have hP : IsUnit (TensorProduct.comm (RatFunc k) (Fin N → RatFunc k)
      (Fin N → RatFunc k)).toLinearMap :=
    (Module.End.isUnit_iff _).2 (TensorProduct.comm _ _ _).bijective
  obtain ⟨h1, h2⟩ := cartanPart_mul_cartanPart_inv (param (k := k) D) N
  have hD : IsUnit (cartanPart (param (k := k) D) N) := ⟨⟨_, _, h1, h2⟩, rfl⟩
  exact (hP.mul hD).mul (isUnit_theta _ N hN _ _ (rep_F_pow D N))

variable (k) in
/-- `Ř_N` as an automorphism of `V_N ⊗ V_N` (`N ≥ 1`), the form in which the operator `R` of an
enhanced Yang–Baxter operator is taken.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def braidingEquiv (D : CartanDatum Unit) {N : ℕ} (hN : 0 < N) :
    ((Fin N → RatFunc k) ⊗[RatFunc k] (Fin N → RatFunc k)) ≃ₗ[RatFunc k]
      ((Fin N → RatFunc k) ⊗[RatFunc k] (Fin N → RatFunc k)) :=
  LinearEquiv.ofBijective (braiding k D N) ((Module.End.isUnit_iff _).1 (isUnit_braiding D hN))

/-- `braidingEquiv` acts as `Ř_N`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem braidingEquiv_toLinearMap (D : CartanDatum Unit) {N : ℕ} (hN : 0 < N) :
    (braidingEquiv k D hN).toLinearMap = braiding k D N :=
  rfl

end Braiding

end QuantumGroup.SlTwoRMatrix
