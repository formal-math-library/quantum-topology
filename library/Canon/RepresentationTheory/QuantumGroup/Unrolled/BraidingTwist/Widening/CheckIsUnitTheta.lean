import Canon.RepresentationTheory.QuantumGroup.Unrolled.BraidingTwist.Widening.FurtherChecks
import Mathlib.Analysis.SpecialFunctions.Complex.Log

universe u

namespace QuantumSl2.WeightModule.BraidingTwistCheckIsUnitTheta

open QuantumSl2 QuantumSl2.WeightModule QuantumSl2.WeightModule.BraidingTwistFurtherChecks

/-- `q^a q^b = q^{a+b}`.
Catalogue: qt-con-braiding-and-twist-operators-of-weight-modules. -/
theorem qPow_mul_qPow (r : ℕ) (a b : ℂ) : qPow r a * qPow r b = qPow r (a + b) := by
  rw [qPow, qPow, qPow, ← Complex.exp_add]
  congr 1
  ring

/-- `{j} ≠ 0` for `1 ≤ j < r`.
Catalogue: qt-con-braiding-and-twist-operators-of-weight-modules. -/
theorem qBracket_natCast_ne_zero {r j : ℕ} (hj0 : 1 ≤ j) (hjr : j < r) :
    qBracket r (j : ℂ) ≠ 0 := by
  intro h
  rw [qBracket, sub_eq_zero, qPow, qPow, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  have hr : (r : ℂ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have hπ : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
  have h1 := hn
  field_simp at h1
  have h3 : (((2 * j : ℤ)) : ℂ) = ((2 * n * r : ℤ) : ℂ) := by
    push_cast
    linear_combination h1
  have h4 : (2 * j : ℤ) = 2 * n * r := Int.cast_injective h3
  by_cases hn0 : n ≤ 0
  · nlinarith
  · nlinarith

/-- `q − q⁻¹ = {1}`.
Catalogue: qt-con-braiding-and-twist-operators-of-weight-modules. -/
theorem qRootUnit_sub_inv_eq (r : ℕ) :
    ((qRootUnit r : ℂˣ) : ℂ) - (((qRootUnit r)⁻¹ : ℂˣ) : ℂ) = qBracket r 1 := by
  rw [Units.val_inv_eq_inv_val, qRootUnit, Units.val_mk0, qBracket, qPow, qPow,
    ← Complex.exp_neg]
  congr 2
  ring

/-- `F^n` lowers the weight by `2n`.
Catalogue: qt-con-braiding-and-twist-operators-of-weight-modules. -/
theorem rhoF_pow_mem {r : ℕ} (M : WeightModule.{u} r) (n : ℕ) (l : ℂ) (v : M)
    (hv : v ∈ (M.ρ (Restricted.gen .H)).eigenspace l) :
    (M.ρ (Restricted.gen .F) ^ n) v ∈ (M.ρ (Restricted.gen .H)).eigenspace (l - 2 * n) := by
  induction n with
  | zero =>
    rw [pow_zero, Module.End.one_apply, Nat.cast_zero, mul_zero, sub_zero]
    exact hv
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    have h := rhoF_mem_eigenspace M _ _ ih
    rwa [show l - 2 * (n : ℂ) - 2 = l - 2 * ((n + 1 : ℕ) : ℂ) by push_cast; ring] at h

/-- `(−KF)^n x = (−1)^n q^{nλ − n(n+1)} F^n x` on a weight vector `x` of weight `λ`.
Catalogue: qt-con-braiding-and-twist-operators-of-weight-modules. -/
theorem negKF_pow_apply {r : ℕ} (M : WeightModule.{u} r) (n : ℕ) (l : ℂ) (x : M)
    (hx : x ∈ (M.ρ (Restricted.gen .H)).eigenspace l) :
    ((-(M.ρ (Restricted.gen .K) ∘ₗ M.ρ (Restricted.gen .F))) ^ n) x =
      ((-1) ^ n * qPow r (n * l - n * (n + 1))) • (M.ρ (Restricted.gen .F) ^ n) x := by
  induction n with
  | zero => simp [qPow]
  | succ n ih =>
    have hF1 := rhoF_mem_eigenspace M _ _ (rhoF_pow_mem M n l x hx)
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ' (M.ρ (Restricted.gen .F)) n,
      Module.End.mul_apply,
      map_smul, LinearMap.neg_apply, LinearMap.comp_apply, M.k_eq_qPow _ _ hF1, smul_neg,
      smul_smul, ← neg_smul]
    congr 1
    have hq : qPow r (n * l - n * (n + 1)) * qPow r (l - 2 * n - 2) =
        qPow r (((n + 1 : ℕ) : ℂ) * l - ((n + 1 : ℕ) : ℂ) * (((n + 1 : ℕ) : ℂ) + 1)) := by
      rw [qPow_mul_qPow]
      congr 1
      push_cast
      ring
    rw [← hq]
    ring

/-- `E F u = F E u + ({λ}/{1}) u` on a weight vector `u` of weight `λ`.
Catalogue: qt-con-braiding-and-twist-operators-of-weight-modules. -/
theorem rhoE_rhoF_apply {r : ℕ} (M : WeightModule.{u} r) (l : ℂ) (u : M)
    (hu : u ∈ (M.ρ (Restricted.gen .H)).eigenspace l) :
    M.ρ (Restricted.gen .E) (M.ρ (Restricted.gen .F) u) =
      M.ρ (Restricted.gen .F) (M.ρ (Restricted.gen .E) u) +
        (qBracket r l / qBracket r 1) • u := by
  have h := LinearMap.congr_fun (rhoE_rhoF_comm M) u
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at h
  rw [M.k_eq_qPow l u hu, rhoKinv_apply M l u hu, ← sub_smul, smul_smul,
    qRootUnit_sub_inv_eq] at h
  rw [← sub_eq_iff_eq_add', h, div_eq_inv_mul]
  rfl

/-- `E F^{n+1} u = F^{n+1} E u + (∑_{i ≤ n} {λ − 2i}/{1}) F^n u` on a weight vector `u` of
weight `λ`.
Catalogue: qt-con-braiding-and-twist-operators-of-weight-modules. -/
theorem rhoE_rhoF_pow_apply {r : ℕ} (M : WeightModule.{u} r) (n : ℕ) (l : ℂ) (u : M)
    (hu : u ∈ (M.ρ (Restricted.gen .H)).eigenspace l) :
    M.ρ (Restricted.gen .E) ((M.ρ (Restricted.gen .F) ^ (n + 1)) u) =
      (M.ρ (Restricted.gen .F) ^ (n + 1)) (M.ρ (Restricted.gen .E) u) +
        (∑ i ∈ Finset.range (n + 1), qBracket r (l - 2 * i) / qBracket r 1) •
          (M.ρ (Restricted.gen .F) ^ n) u := by
  induction n with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, Module.End.one_apply, Finset.sum_range_one,
      Nat.cast_zero, mul_zero, sub_zero]
    exact rhoE_rhoF_apply M l u hu
  | succ n ih =>
    have hw := rhoF_pow_mem M (n + 1) l u hu
    have e1 : (M.ρ (Restricted.gen .F) ^ (n + 1 + 1)) u =
        M.ρ (Restricted.gen .F) ((M.ρ (Restricted.gen .F) ^ (n + 1)) u) := by
      rw [pow_succ' _ (n + 1), Module.End.mul_apply]
    have e2 : (M.ρ (Restricted.gen .F) ^ (n + 1 + 1)) (M.ρ (Restricted.gen .E) u) =
        M.ρ (Restricted.gen .F)
          ((M.ρ (Restricted.gen .F) ^ (n + 1)) (M.ρ (Restricted.gen .E) u)) := by
      rw [pow_succ' _ (n + 1), Module.End.mul_apply]
    have e3 : (M.ρ (Restricted.gen .F) ^ (n + 1)) u =
        M.ρ (Restricted.gen .F) ((M.ρ (Restricted.gen .F) ^ n) u) := by
      rw [pow_succ', Module.End.mul_apply]
    rw [e1, e2, rhoE_rhoF_apply M _ _ hw, ih, map_add, map_smul, ← e3,
      Finset.sum_range_succ _ (n + 1), add_smul, add_assoc]

/-- `{1} ∑_{i ≤ n} {λ − 2i} = {n+1} {λ − n}`.
Catalogue: qt-con-braiding-and-twist-operators-of-weight-modules. -/
theorem qBracket_one_mul_sum (r n : ℕ) (l : ℂ) :
    qBracket r 1 * ∑ i ∈ Finset.range (n + 1), qBracket r (l - 2 * i) =
      qBracket r ((n + 1 : ℕ) : ℂ) * qBracket r (l - n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    simp only [qBracket, sub_mul, mul_sub, qPow_mul_qPow]
    ring_nf

/-- The term `n` of the sum in `θ` on a weight vector `v` of weight `μ`:
`c (−KF)^n q^{−H²/2} E^n v = c (−1)^n q^{n(μ+2n) − n(n+1)} q^{−(μ+2n)²/2} F^n E^n v`.
Catalogue: qt-con-braiding-and-twist-operators-of-weight-modules. -/
theorem term_apply {r : ℕ} (M : WeightModule.{u} r) (n : ℕ) (c μ : ℂ) (v : M)
    (hv : v ∈ (M.ρ (Restricted.gen .H)).eigenspace μ) :
    (c • (((-(M.ρ (Restricted.gen .K) ∘ₗ M.ρ (Restricted.gen .F))) ^ n) ∘ₗ qH2 M ∘ₗ
        (M.ρ (Restricted.gen .E) ^ n))) v =
      (c * ((-1) ^ n * qPow r (n * (μ + 2 * n) - n * (n + 1)) *
        qPow r (-(μ + 2 * n) ^ 2 / 2))) •
          (M.ρ (Restricted.gen .F) ^ n) ((M.ρ (Restricted.gen .E) ^ n) v) := by
  have hE := rhoE_pow_mem_eigenspace M n μ v hv
  rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, qH2_apply M _ _ hE,
    map_smul, negKF_pow_apply M n _ _ hE, smul_smul, smul_smul]
  congr 1
  ring

/-- The sum part `S` of `θ` (`θ = K^{r−1} S`) against `E`, for any coefficients `c_n` that meet
the recursion below: `E S v = q^{−2} S E v` on a weight vector `v`.
Catalogue: qt-con-braiding-and-twist-operators-of-weight-modules. -/
theorem rhoE_sum_apply {k : ℕ} (M : WeightModule.{u} (k + 1)) (cf : ℕ → ℂ)
    (e : ℕ → ℂ → ℂ)
    (he : ∀ (n : ℕ) (μ : ℂ), e n μ = (-1) ^ n * qPow (k + 1) (n * (μ + 2 * n) - n * (n + 1)) *
      qPow (k + 1) (-(μ + 2 * n) ^ 2 / 2))
    (μ : ℂ) (v : M) (hv : v ∈ (M.ρ (Restricted.gen .H)).eigenspace μ)
    (hcf : ∀ n < k, cf n * e n μ + cf (n + 1) * e (n + 1) μ *
      (∑ j ∈ Finset.range (n + 1),
        qBracket (k + 1) (μ + 2 * ((n + 1 : ℕ) : ℂ) - 2 * j) / qBracket (k + 1) 1) =
      qPow (k + 1) (-2) * (cf n * e n (μ + 2))) :
    M.ρ (Restricted.gen .E) ((∑ n ∈ Finset.range (k + 1), cf n •
      (((-(M.ρ (Restricted.gen .K) ∘ₗ M.ρ (Restricted.gen .F))) ^ n) ∘ₗ qH2 M ∘ₗ
        (M.ρ (Restricted.gen .E) ^ n))) v) =
      qPow (k + 1) (-2) • (∑ n ∈ Finset.range (k + 1), cf n •
        (((-(M.ρ (Restricted.gen .K) ∘ₗ M.ρ (Restricted.gen .F))) ^ n) ∘ₗ qH2 M ∘ₗ
          (M.ρ (Restricted.gen .E) ^ n))) (M.ρ (Restricted.gen .E) v) := by
  have hterm : ∀ (n : ℕ) (μ' : ℂ) (w : M), w ∈ (M.ρ (Restricted.gen .H)).eigenspace μ' →
      (cf n • (((-(M.ρ (Restricted.gen .K) ∘ₗ M.ρ (Restricted.gen .F))) ^ n) ∘ₗ qH2 M ∘ₗ
        (M.ρ (Restricted.gen .E) ^ n))) w =
        (cf n * e n μ') • (M.ρ (Restricted.gen .F) ^ n) ((M.ρ (Restricted.gen .E) ^ n) w) := by
    intro n μ' w hw
    rw [term_apply M n (cf n) μ' w hw, he]
  have hcomm : ∀ n : ℕ, (M.ρ (Restricted.gen .E) ^ n) (M.ρ (Restricted.gen .E) v) =
      M.ρ (Restricted.gen .E) ((M.ρ (Restricted.gen .E) ^ n) v) := fun n =>
    LinearMap.congr_fun ((pow_succ (M.ρ (Restricted.gen .E)) n).symm.trans
      (pow_succ' (M.ρ (Restricted.gen .E)) n)) v
  have hsucc : ∀ n : ℕ, (M.ρ (Restricted.gen .E) ^ (n + 1)) v =
      M.ρ (Restricted.gen .E) ((M.ρ (Restricted.gen .E) ^ n) v) := fun n => by
    rw [pow_succ', Module.End.mul_apply]
  have hk0 : M.ρ (Restricted.gen .E) ((M.ρ (Restricted.gen .E) ^ k) v) = 0 := by
    have h := LinearMap.congr_fun (rhoE_pow_r M) v
    rw [pow_succ', Module.End.mul_apply, LinearMap.zero_apply] at h
    exact h
  have step : ∀ i : ℕ, M.ρ (Restricted.gen .E)
      ((cf (i + 1) • (((-(M.ρ (Restricted.gen .K) ∘ₗ M.ρ (Restricted.gen .F))) ^ (i + 1)) ∘ₗ
        qH2 M ∘ₗ (M.ρ (Restricted.gen .E) ^ (i + 1)))) v) =
      (cf (i + 1) * e (i + 1) μ) • (M.ρ (Restricted.gen .F) ^ (i + 1))
        (M.ρ (Restricted.gen .E) ((M.ρ (Restricted.gen .E) ^ (i + 1)) v)) +
      (cf (i + 1) * e (i + 1) μ * (∑ j ∈ Finset.range (i + 1),
        qBracket (k + 1) (μ + 2 * ((i + 1 : ℕ) : ℂ) - 2 * j) / qBracket (k + 1) 1)) •
        (M.ρ (Restricted.gen .F) ^ i)
          (M.ρ (Restricted.gen .E) ((M.ρ (Restricted.gen .E) ^ i) v)) := by
    intro i
    rw [hterm (i + 1) μ v hv, map_smul,
      rhoE_rhoF_pow_apply M i _ _ (rhoE_pow_mem_eigenspace M (i + 1) μ v hv), smul_add,
      smul_smul, hsucc i]
  have h0 : M.ρ (Restricted.gen .E)
      ((cf 0 • (((-(M.ρ (Restricted.gen .K) ∘ₗ M.ρ (Restricted.gen .F))) ^ 0) ∘ₗ
        qH2 M ∘ₗ (M.ρ (Restricted.gen .E) ^ 0))) v) =
      (cf 0 * e 0 μ) • (M.ρ (Restricted.gen .F) ^ 0)
        (M.ρ (Restricted.gen .E) ((M.ρ (Restricted.gen .E) ^ 0) v)) := by
    rw [hterm 0 μ v hv, map_smul]
    simp only [pow_zero, Module.End.one_apply]
  have hR : ∀ n : ℕ, (cf n • (((-(M.ρ (Restricted.gen .K) ∘ₗ M.ρ (Restricted.gen .F))) ^ n) ∘ₗ
      qH2 M ∘ₗ (M.ρ (Restricted.gen .E) ^ n))) (M.ρ (Restricted.gen .E) v) =
      (cf n * e n (μ + 2)) • (M.ρ (Restricted.gen .F) ^ n)
        (M.ρ (Restricted.gen .E) ((M.ρ (Restricted.gen .E) ^ n) v)) := fun n => by
    rw [hterm n (μ + 2) _ (rhoE_mem_eigenspace M μ v hv), hcomm n]
  have hsplit : ∑ i ∈ Finset.range k, (cf (i + 1) * e (i + 1) μ) •
      (M.ρ (Restricted.gen .F) ^ (i + 1))
        (M.ρ (Restricted.gen .E) ((M.ρ (Restricted.gen .E) ^ (i + 1)) v)) +
      (cf 0 * e 0 μ) • (M.ρ (Restricted.gen .F) ^ 0)
        (M.ρ (Restricted.gen .E) ((M.ρ (Restricted.gen .E) ^ 0) v)) =
      ∑ n ∈ Finset.range k, (cf n * e n μ) • (M.ρ (Restricted.gen .F) ^ n)
        (M.ρ (Restricted.gen .E) ((M.ρ (Restricted.gen .E) ^ n) v)) := by
    calc _ = ∑ n ∈ Finset.range (k + 1), (cf n * e n μ) • (M.ρ (Restricted.gen .F) ^ n)
          (M.ρ (Restricted.gen .E) ((M.ρ (Restricted.gen .E) ^ n) v)) :=
          (Finset.sum_range_succ' (fun n => (cf n * e n μ) • (M.ρ (Restricted.gen .F) ^ n)
            (M.ρ (Restricted.gen .E) ((M.ρ (Restricted.gen .E) ^ n) v))) k).symm
      _ = _ := by rw [Finset.sum_range_succ, hk0, map_zero, smul_zero, add_zero]
  rw [LinearMap.sum_apply, map_sum, Finset.sum_range_succ', LinearMap.sum_apply]
  simp only [step, hR, h0]
  rw [Finset.sum_add_distrib, Finset.sum_range_succ _ k, hk0, map_zero, smul_zero, add_zero,
    Finset.smul_sum, add_right_comm, hsplit, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [← add_smul, smul_smul, hcf n (Finset.mem_range.mp hn)]

/-- An identity of numbers behind `E S v = q^{−2} S E v`.
Catalogue: qt-con-braiding-and-twist-operators-of-weight-modules. -/
theorem coeff_step_of (c0 c1 β e0 e1 e0' qn br qc q2 : ℂ) (I1 : c1 * β = c0 * qn * br)
    (I2 : qn * br * e1 = e0 * (qc - 1)) (I3 : q2 * e0' = e0 * qc) :
    c0 * e0 + c1 * e1 * β = q2 * (c0 * e0') := by
  linear_combination e1 * I1 + c0 * I2 - c0 * I3

/-- The recursion of the coefficients of `θ`: for `n + 1 < r`,
`c_n e_n(μ) + c_{n+1} e_{n+1}(μ) β_n = q^{−2} c_n e_n(μ + 2)`, with
`c_n = {1}^{2n}/({1}⋯{n}) q^{n(n−1)/2}`, `e_n(μ) = (−1)^n q^{n(μ+2n) − n(n+1)} q^{−(μ+2n)²/2}` and
`β_n = ∑_{j ≤ n} {μ + 2(n+1) − 2j}/{1}`.
Catalogue: qt-con-braiding-and-twist-operators-of-weight-modules. -/
theorem coeff_step {r : ℕ} (n : ℕ) (hn : n + 1 < r) (μ : ℂ) :
    qBracket r 1 ^ (2 * n) / (∏ j ∈ Finset.Icc 1 n, qBracket r j) * qPow r (n * (n - 1) / 2) *
        ((-1) ^ n * qPow r (n * (μ + 2 * n) - n * (n + 1)) * qPow r (-(μ + 2 * n) ^ 2 / 2)) +
      qBracket r 1 ^ (2 * (n + 1)) / (∏ j ∈ Finset.Icc 1 (n + 1), qBracket r j) *
        qPow r ((n + 1 : ℕ) * ((n + 1 : ℕ) - 1) / 2) *
        ((-1) ^ (n + 1) * qPow r ((n + 1 : ℕ) * (μ + 2 * (n + 1 : ℕ)) -
          (n + 1 : ℕ) * ((n + 1 : ℕ) + 1)) * qPow r (-(μ + 2 * (n + 1 : ℕ)) ^ 2 / 2)) *
        (∑ j ∈ Finset.range (n + 1),
          qBracket r (μ + 2 * ((n + 1 : ℕ) : ℂ) - 2 * j) / qBracket r 1) =
      qPow r (-2) *
        (qBracket r 1 ^ (2 * n) / (∏ j ∈ Finset.Icc 1 n, qBracket r j) *
          qPow r (n * (n - 1) / 2) *
          ((-1) ^ n * qPow r (n * ((μ + 2) + 2 * n) - n * (n + 1)) *
            qPow r (-((μ + 2) + 2 * n) ^ 2 / 2))) := by
  have hB : qBracket r 1 ≠ 0 := by
    have h := qBracket_natCast_ne_zero (r := r) (j := 1) le_rfl (by omega)
    rwa [Nat.cast_one] at h
  have hB1 : qBracket r ((n + 1 : ℕ) : ℂ) ≠ 0 := qBracket_natCast_ne_zero (by omega) hn
  have hP0 : ∏ j ∈ Finset.Icc 1 n, qBracket r (j : ℂ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj =>
      qBracket_natCast_ne_zero (Finset.mem_Icc.mp hj).1 (by have := (Finset.mem_Icc.mp hj).2; omega)
  have hP : ∏ j ∈ Finset.Icc 1 (n + 1), qBracket r (j : ℂ) =
      (∏ j ∈ Finset.Icc 1 n, qBracket r (j : ℂ)) * qBracket r ((n + 1 : ℕ) : ℂ) :=
    Finset.prod_Icc_succ_top (by omega) _
  have hs := qBracket_one_mul_sum r n (μ + 2 * ((n + 1 : ℕ) : ℂ))
  have hsum : ∑ j ∈ Finset.range (n + 1),
      qBracket r (μ + 2 * ((n + 1 : ℕ) : ℂ) - 2 * j) / qBracket r 1 =
      qBracket r ((n + 1 : ℕ) : ℂ) * qBracket r (μ + 2 * ((n + 1 : ℕ) : ℂ) - n) /
        qBracket r 1 / qBracket r 1 := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    have hx : ∑ j ∈ Finset.range (n + 1), qBracket r (μ + 2 * ((n + 1 : ℕ) : ℂ) - 2 * j) =
        qBracket r ((n + 1 : ℕ) : ℂ) * qBracket r (μ + 2 * ((n + 1 : ℕ) : ℂ) - n) *
          (qBracket r 1)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hB, mul_comm, hs]
    rw [hx]
  have hq : qPow r (((n + 1 : ℕ) : ℂ) * (((n + 1 : ℕ) : ℂ) - 1) / 2) =
      qPow r (n * (n - 1) / 2) * qPow r n := by
    rw [qPow_mul_qPow]
    congr 1
    push_cast
    ring
  refine coeff_step_of _ _ _ _ _ _ (qPow r n)
    (qBracket r (μ + 2 * ((n + 1 : ℕ) : ℂ) - n)) (qPow r (-2 * (μ + n + 2))) _ ?_ ?_ ?_
  · rw [hsum, hP, hq]
    field_simp
    ring
  · have p1 : qPow r n * qPow r (μ + 2 * ((n + 1 : ℕ) : ℂ) - n) *
        qPow r ((n + 1 : ℕ) * (μ + 2 * (n + 1 : ℕ)) - (n + 1 : ℕ) * ((n + 1 : ℕ) + 1)) *
        qPow r (-(μ + 2 * (n + 1 : ℕ)) ^ 2 / 2) =
        qPow r (n * (μ + 2 * n) - n * (n + 1)) * qPow r (-(μ + 2 * n) ^ 2 / 2) := by
      simp only [qPow_mul_qPow]
      congr 1
      push_cast
      ring
    have p2 : qPow r n * qPow r (-(μ + 2 * ((n + 1 : ℕ) : ℂ) - n)) *
        qPow r ((n + 1 : ℕ) * (μ + 2 * (n + 1 : ℕ)) - (n + 1 : ℕ) * ((n + 1 : ℕ) + 1)) *
        qPow r (-(μ + 2 * (n + 1 : ℕ)) ^ 2 / 2) =
        qPow r (n * (μ + 2 * n) - n * (n + 1)) * qPow r (-(μ + 2 * n) ^ 2 / 2) *
          qPow r (-2 * (μ + n + 2)) := by
      simp only [qPow_mul_qPow]
      congr 1
      push_cast
      ring
    rw [qBracket]
    linear_combination (-(-1 : ℂ) ^ n) * p1 + (-1 : ℂ) ^ n * p2
  · have p3 : qPow r (-2) * qPow r (n * ((μ + 2) + 2 * n) - n * (n + 1)) *
        qPow r (-((μ + 2) + 2 * n) ^ 2 / 2) =
        qPow r (n * (μ + 2 * n) - n * (n + 1)) * qPow r (-(μ + 2 * n) ^ 2 / 2) *
          qPow r (-2 * (μ + n + 2)) := by
      simp only [qPow_mul_qPow]
      congr 1
      ring
    linear_combination (-1 : ℂ) ^ n * p3

/-- On a weight vector `w` of weight `λ` killed by `E`, the sum part of `θ` is `q^{−λ²/2}`.
Catalogue: qt-con-braiding-and-twist-operators-of-weight-modules. -/
theorem sum_apply_of_rhoE {r : ℕ} (hr : 1 ≤ r) (M : WeightModule.{u} r) (l : ℂ) (w : M)
    (hw : w ∈ (M.ρ (Restricted.gen .H)).eigenspace l) (hE : M.ρ (Restricted.gen .E) w = 0) :
    (∑ n ∈ Finset.range r,
      (qBracket r 1 ^ (2 * n) / (∏ j ∈ Finset.Icc 1 n, qBracket r j) *
        qPow r (n * (n - 1) / 2)) •
      (((-(M.ρ (Restricted.gen .K) ∘ₗ M.ρ (Restricted.gen .F))) ^ n) ∘ₗ qH2 M ∘ₗ
        (M.ρ (Restricted.gen .E) ^ n))) w = qPow r (-l ^ 2 / 2) • w := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  rw [LinearMap.sum_apply, Finset.sum_range_succ', Finset.sum_eq_zero, zero_add]
  · simp [qPow, qH2_apply M l w hw]
  · intro i _
    rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      pow_succ (M.ρ (Restricted.gen .E)) i, Module.End.mul_apply, hE, map_zero, map_zero,
      map_zero, smul_zero]

/-- `θ` is a unit on every weight module for `r ≥ 2`: so `twist M = θ⁻¹` is the inverse of `θ`
on the source's domain, never the sentinel `0` of `Ring.inverse`.
See more: costantino-geer-patureau-surgery-non-semisimple, §6.1, equation (32).
Catalogue: qt-con-braiding-and-twist-operators-of-weight-modules. -/
theorem isUnit_theta {r : ℕ} (hr : 2 ≤ r) (M : WeightModule.{u} r) : IsUnit (theta M) := by
  classical
  refine isUnit_theta_of_weightwise M fun μ v hv h0 => ?_
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have hKinj : Function.Injective (M.ρ (Restricted.gen .K) ^ (k + 1 - 1)) :=
    ((Module.End.isUnit_iff _).mp ((isUnit_rhoK M).pow _)).1
  simp only [theta, LinearMap.comp_apply] at h0
  have hS := hKinj (h0.trans (map_zero _).symm)
  have hall : ∀ (j : ℕ), (∑ n ∈ Finset.range (k + 1),
      (qBracket (k + 1) 1 ^ (2 * n) / (∏ j ∈ Finset.Icc 1 n, qBracket (k + 1) j) *
        qPow (k + 1) (n * (n - 1) / 2)) •
      (((-(M.ρ (Restricted.gen .K) ∘ₗ M.ρ (Restricted.gen .F))) ^ n) ∘ₗ qH2 M ∘ₗ
        (M.ρ (Restricted.gen .E) ^ n))) ((M.ρ (Restricted.gen .E) ^ j) v) = 0 := by
    intro j
    induction j with
    | zero => simpa using hS
    | succ j ih =>
      have hw := rhoE_pow_mem_eigenspace M j μ v hv
      have key := rhoE_sum_apply M
        (fun n => qBracket (k + 1) 1 ^ (2 * n) / (∏ j ∈ Finset.Icc 1 n, qBracket (k + 1) j) *
          qPow (k + 1) (n * (n - 1) / 2))
        (fun n μ => (-1) ^ n * qPow (k + 1) (n * (μ + 2 * n) - n * (n + 1)) *
          qPow (k + 1) (-(μ + 2 * n) ^ 2 / 2))
        (fun _ _ => rfl) _ _ hw (fun n hn => coeff_step n (by omega) _)
      rw [ih, map_zero] at key
      rw [pow_succ', Module.End.mul_apply]
      exact (smul_eq_zero.mp key.symm).resolve_left (Complex.exp_ne_zero _)
  by_contra hv0
  have hex : ∃ j, (M.ρ (Restricted.gen .E) ^ (j + 1)) v = 0 :=
    ⟨k, by rw [rhoE_pow_r M, LinearMap.zero_apply]⟩
  have hne : (M.ρ (Restricted.gen .E) ^ Nat.find hex) v ≠ 0 := by
    rcases hm : Nat.find hex with _ | j
    · simpa using hv0
    · exact Nat.find_min hex (show j < Nat.find hex by omega)
  have hEw : M.ρ (Restricted.gen .E) ((M.ρ (Restricted.gen .E) ^ Nat.find hex) v) = 0 := by
    have h := Nat.find_spec hex
    rwa [pow_succ', Module.End.mul_apply] at h
  have h1 := sum_apply_of_rhoE (by omega) M _ _
    (rhoE_pow_mem_eigenspace M (Nat.find hex) μ v hv) hEw
  rw [hall] at h1
  exact hne ((smul_eq_zero.mp h1.symm).resolve_left (Complex.exp_ne_zero _))

end QuantumSl2.WeightModule.BraidingTwistCheckIsUnitTheta
