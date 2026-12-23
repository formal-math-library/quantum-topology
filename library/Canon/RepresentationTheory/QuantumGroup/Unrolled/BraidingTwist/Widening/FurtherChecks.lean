import Canon.RepresentationTheory.QuantumGroup.Unrolled.BraidingTwist

universe u

namespace QuantumSl2.WeightModule.BraidingTwistFurtherChecks

open QuantumSl2 QuantumSl2.WeightModule

/-- `K K⁻¹ = 1` on a weight module, from the relation `KK⁻¹ = 1` of `Ū_q sl(2)`.
Catalogue: qt-con-braiding-and-twist-operators-of-weight-modules. -/
theorem rhoK_mul_rhoKinv {r : ℕ} (M : WeightModule.{u} r) :
    M.ρ (Restricted.gen .K) * M.ρ (Restricted.gen .Kinv) = 1 := by
  rw [← map_mul, ← map_one M.ρ]
  congr 1
  simp only [Restricted.gen, ← map_mul]
  rw [← map_one (RingQuot.mkAlgHom ℂ (RestrictedRel ℂ (qRootUnit r) r))]
  exact RingQuot.mkAlgHom_rel ℂ RestrictedRel.kKinv

/-- `K⁻¹ K = 1` on a weight module, from the relation `K⁻¹K = 1` of `Ū_q sl(2)`.
Catalogue: qt-con-braiding-and-twist-operators-of-weight-modules. -/
theorem rhoKinv_mul_rhoK {r : ℕ} (M : WeightModule.{u} r) :
    M.ρ (Restricted.gen .Kinv) * M.ρ (Restricted.gen .K) = 1 := by
  rw [← map_mul, ← map_one M.ρ]
  congr 1
  simp only [Restricted.gen, ← map_mul]
  rw [← map_one (RingQuot.mkAlgHom ℂ (RestrictedRel ℂ (qRootUnit r) r))]
  exact RingQuot.mkAlgHom_rel ℂ RestrictedRel.kinvK

/-- `K` acts invertibly on every weight module.
Catalogue: qt-con-braiding-and-twist-operators-of-weight-modules. -/
theorem isUnit_rhoK {r : ℕ} (M : WeightModule.{u} r) : IsUnit (M.ρ (Restricted.gen .K)) :=
  ⟨⟨_, _, rhoK_mul_rhoKinv M, rhoKinv_mul_rhoK M⟩, rfl⟩

/-- The inverse of `LinearEquiv.ofBijective` of the weight decomposition sends a weight vector to
its summand.
Catalogue: qt-con-braiding-and-twist-operators-of-weight-modules. -/
theorem decomp_symm_apply {r : ℕ} (M : WeightModule.{u} r) (a : ℂ) (v : M)
    (hv : v ∈ (M.ρ (Restricted.gen .H)).eigenspace a) :
    (LinearEquiv.ofBijective
      (DirectSum.coeLinearMap fun μ : ℂ => (M.ρ (Restricted.gen .H)).eigenspace μ)
      (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
        (Module.End.eigenspaces_iSupIndep _) M.iSup_eigenspace)).symm v =
      DirectSum.lof ℂ ℂ (fun μ : ℂ => (M.ρ (Restricted.gen .H)).eigenspace μ) a ⟨v, hv⟩ := by
  rw [LinearEquiv.symm_apply_eq]
  exact (DirectSum.coeLinearMap_of
    (A := fun μ : ℂ => (M.ρ (Restricted.gen .H)).eigenspace μ) a ⟨v, hv⟩).symm

/-- `q^{−H²/2} v_λ = q^{−λ²/2} v_λ` on a weight vector `v_λ` of weight `λ`.
Catalogue: qt-con-braiding-and-twist-operators-of-weight-modules. -/
theorem qH2_apply {r : ℕ} (M : WeightModule.{u} r) (a : ℂ) (v : M)
    (hv : v ∈ (M.ρ (Restricted.gen .H)).eigenspace a) : qH2 M v = qPow r (-a ^ 2 / 2) • v := by
  simp only [qH2, LinearMap.comp_apply, LinearEquiv.coe_coe, decomp_symm_apply M a v hv,
    DirectSum.toModule_lof, LinearMap.smul_apply, Submodule.subtype_apply]

/-- `q^{−H²/2}` is onto: each weight vector `v` of weight `λ` is the image of `q^{λ²/2} v`.
Catalogue: qt-con-braiding-and-twist-operators-of-weight-modules. -/
theorem qH2_surjective {r : ℕ} (M : WeightModule.{u} r) : Function.Surjective (qH2 M) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← M.iSup_eigenspace, iSup_le_iff]
  intro a v hv
  refine ⟨qPow r (a ^ 2 / 2) • v, ?_⟩
  rw [map_smul, qH2_apply M a v hv, smul_smul]
  have h : qPow r (a ^ 2 / 2) * qPow r (-a ^ 2 / 2) = 1 := by
    rw [qPow, qPow, ← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    ring
  rw [h, one_smul]

/-- `q^{−H²/2}` acts invertibly on every weight module.
Catalogue: qt-con-braiding-and-twist-operators-of-weight-modules. -/
theorem isUnit_qH2 {r : ℕ} (M : WeightModule.{u} r) : IsUnit (qH2 M) :=
  (Module.End.isUnit_iff _).mpr
    ⟨LinearMap.injective_iff_surjective.mpr (qH2_surjective M), qH2_surjective M⟩

/-- Where `E` acts by `0` and `1 ≤ r`, only the term `n = 0` of (32) stands:
`θ = K^{r−1} q^{−H²/2}`.
Catalogue: qt-con-braiding-and-twist-operators-of-weight-modules. -/
theorem theta_of_rhoE_eq_zero {r : ℕ} (hr : 1 ≤ r) (M : WeightModule.{u} r)
    (hE : M.ρ (Restricted.gen .E) = 0) :
    theta M = (M.ρ (Restricted.gen .K) ^ (r - 1)) ∘ₗ qH2 M := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  refine LinearMap.ext fun v => ?_
  simp only [theta]
  rw [Finset.sum_range_succ']
  simp [hE, qPow]

/-- A case of `IsUnit (theta M)`: `θ` is invertible on every weight module on which `E`
acts by `0` (`1 ≤ r`).
Catalogue: qt-con-braiding-and-twist-operators-of-weight-modules. -/
theorem isUnit_theta_of_rhoE_eq_zero {r : ℕ} (hr : 1 ≤ r) (M : WeightModule.{u} r)
    (hE : M.ρ (Restricted.gen .E) = 0) : IsUnit (theta M) := by
  rw [theta_of_rhoE_eq_zero hr M hE]
  exact ((isUnit_rhoK M).pow _).mul (isUnit_qH2 M)

/-- `E` raises the weight by `2`, from the relation `[H, E] = 2E`.
Catalogue: qt-con-braiding-and-twist-operators-of-weight-modules. -/
theorem rhoE_mem_eigenspace {r : ℕ} (M : WeightModule.{u} r) (μ : ℂ) (v : M)
    (hv : v ∈ (M.ρ (Restricted.gen .H)).eigenspace μ) :
    M.ρ (Restricted.gen .E) v ∈ (M.ρ (Restricted.gen .H)).eigenspace (μ + 2) := by
  have h : M.ρ (Restricted.gen .H) * M.ρ (Restricted.gen .E) -
      M.ρ (Restricted.gen .E) * M.ρ (Restricted.gen .H) = (2 : ℂ) • M.ρ (Restricted.gen .E) := by
    rw [← map_mul, ← map_mul, ← map_sub, ← map_smul]
    congr 1
    simp only [Restricted.gen, ← map_mul, ← map_sub, ← map_smul]
    exact RingQuot.mkAlgHom_rel ℂ RestrictedRel.hE
  have key := LinearMap.congr_fun h v
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at key
  rw [Module.End.mem_eigenspace_iff] at hv ⊢
  rw [hv, map_smul] at key
  rw [add_smul, ← key]
  abel

/-- `F` lowers the weight by `2`, from the relation `[H, F] = −2F`.
Catalogue: qt-con-braiding-and-twist-operators-of-weight-modules. -/
theorem rhoF_mem_eigenspace {r : ℕ} (M : WeightModule.{u} r) (μ : ℂ) (v : M)
    (hv : v ∈ (M.ρ (Restricted.gen .H)).eigenspace μ) :
    M.ρ (Restricted.gen .F) v ∈ (M.ρ (Restricted.gen .H)).eigenspace (μ - 2) := by
  have h : M.ρ (Restricted.gen .H) * M.ρ (Restricted.gen .F) -
      M.ρ (Restricted.gen .F) * M.ρ (Restricted.gen .H) =
        -((2 : ℂ) • M.ρ (Restricted.gen .F)) := by
    rw [← map_mul, ← map_mul, ← map_sub, ← map_smul, ← map_neg]
    congr 1
    simp only [Restricted.gen, ← map_mul, ← map_sub, ← map_smul, ← map_neg]
    exact RingQuot.mkAlgHom_rel ℂ RestrictedRel.hF
  have key := LinearMap.congr_fun h v
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
    LinearMap.neg_apply] at key
  rw [Module.End.mem_eigenspace_iff] at hv ⊢
  rw [hv, map_smul] at key
  have e : M.ρ (Restricted.gen .H) (M.ρ (Restricted.gen .F) v) =
      μ • M.ρ (Restricted.gen .F) v + -((2 : ℂ) • M.ρ (Restricted.gen .F) v) := by
    rw [← key]; abel
  rw [e, sub_smul, sub_eq_add_neg]

/-- `K` keeps each weight space (`K = q^H`).
Catalogue: qt-con-braiding-and-twist-operators-of-weight-modules. -/
theorem rhoK_mem_eigenspace {r : ℕ} (M : WeightModule.{u} r) (μ : ℂ) (v : M)
    (hv : v ∈ (M.ρ (Restricted.gen .H)).eigenspace μ) :
    M.ρ (Restricted.gen .K) v ∈ (M.ρ (Restricted.gen .H)).eigenspace μ := by
  rw [M.k_eq_qPow μ v hv]
  exact Submodule.smul_mem _ _ hv

/-- `q^{−H²/2}` keeps each weight space.
Catalogue: qt-con-braiding-and-twist-operators-of-weight-modules. -/
theorem qH2_mem_eigenspace {r : ℕ} (M : WeightModule.{u} r) (μ : ℂ) (v : M)
    (hv : v ∈ (M.ρ (Restricted.gen .H)).eigenspace μ) :
    qH2 M v ∈ (M.ρ (Restricted.gen .H)).eigenspace μ := by
  rw [qH2_apply M μ v hv]
  exact Submodule.smul_mem _ _ hv

/-- `E^n` raises the weight by `2n`.
Catalogue: qt-con-braiding-and-twist-operators-of-weight-modules. -/
theorem rhoE_pow_mem_eigenspace {r : ℕ} (M : WeightModule.{u} r) (n : ℕ) (μ : ℂ) (v : M)
    (hv : v ∈ (M.ρ (Restricted.gen .H)).eigenspace μ) :
    (M.ρ (Restricted.gen .E) ^ n) v ∈ (M.ρ (Restricted.gen .H)).eigenspace (μ + 2 * n) := by
  induction n with
  | zero =>
    rw [pow_zero, Module.End.one_apply, Nat.cast_zero, mul_zero, add_zero]
    exact hv
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    have h := rhoE_mem_eigenspace M _ _ ih
    rwa [show μ + 2 * (n : ℂ) + 2 = μ + 2 * ((n + 1 : ℕ) : ℂ) by push_cast; ring] at h

/-- `(−KF)^n` lowers the weight by `2n`.
Catalogue: qt-con-braiding-and-twist-operators-of-weight-modules. -/
theorem negKF_pow_mem_eigenspace {r : ℕ} (M : WeightModule.{u} r) (n : ℕ) (μ : ℂ) (v : M)
    (hv : v ∈ (M.ρ (Restricted.gen .H)).eigenspace μ) :
    ((-(M.ρ (Restricted.gen .K) ∘ₗ M.ρ (Restricted.gen .F))) ^ n) v ∈
      (M.ρ (Restricted.gen .H)).eigenspace (μ - 2 * n) := by
  induction n with
  | zero =>
    rw [pow_zero, Module.End.one_apply, Nat.cast_zero, mul_zero, sub_zero]
    exact hv
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, LinearMap.neg_apply, LinearMap.comp_apply]
    have h := rhoK_mem_eigenspace M _ _ (rhoF_mem_eigenspace M _ _ ih)
    rw [show μ - 2 * (n : ℂ) - 2 = μ - 2 * ((n + 1 : ℕ) : ℂ) by push_cast; ring] at h
    exact Submodule.neg_mem _ h

/-- `θ` keeps each weight space: its term `n` raises the weight by `2n` (`E^n`) and lowers it by
`2n` (`S(F^n) = (−KF)^n`); `K^{r−1}` and `q^{−H²/2}` keep it.
Catalogue: qt-con-braiding-and-twist-operators-of-weight-modules. -/
theorem theta_mem_eigenspace {r : ℕ} (M : WeightModule.{u} r) (μ : ℂ) (v : M)
    (hv : v ∈ (M.ρ (Restricted.gen .H)).eigenspace μ) :
    theta M v ∈ (M.ρ (Restricted.gen .H)).eigenspace μ := by
  have hK : ∀ (m : ℕ) (w : M), w ∈ (M.ρ (Restricted.gen .H)).eigenspace μ →
      (M.ρ (Restricted.gen .K) ^ m) w ∈ (M.ρ (Restricted.gen .H)).eigenspace μ := by
    intro m
    induction m with
    | zero =>
      intro w hw
      rw [pow_zero, Module.End.one_apply]
      exact hw
    | succ m ih =>
      intro w hw
      rw [pow_succ', Module.End.mul_apply]
      exact rhoK_mem_eigenspace M _ _ (ih w hw)
  simp only [theta, LinearMap.comp_apply]
  refine hK _ _ ?_
  rw [LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun n _ => ?_
  rw [LinearMap.smul_apply]
  refine Submodule.smul_mem _ _ ?_
  simp only [LinearMap.comp_apply]
  have h := negKF_pow_mem_eigenspace M n _ _
    (qH2_mem_eigenspace M _ _ (rhoE_pow_mem_eigenspace M n μ v hv))
  rwa [add_sub_cancel_right] at h

/-- An endomorphism of a weight module that keeps each weight space and is injective on each is a
unit (finite dimension: injective on a weight space is onto it, and the weight spaces span).
Catalogue: qt-con-braiding-and-twist-operators-of-weight-modules. -/
theorem isUnit_of_weightwise {r : ℕ} (M : WeightModule.{u} r) (f : Module.End ℂ M)
    (hf : ∀ (μ : ℂ) (v : M), v ∈ (M.ρ (Restricted.gen .H)).eigenspace μ →
      f v ∈ (M.ρ (Restricted.gen .H)).eigenspace μ)
    (hinj : ∀ (μ : ℂ) (v : M), v ∈ (M.ρ (Restricted.gen .H)).eigenspace μ → f v = 0 → v = 0) :
    IsUnit f := by
  have hsurj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← M.iSup_eigenspace, iSup_le_iff]
    intro μ
    let g : (M.ρ (Restricted.gen .H)).eigenspace μ →ₗ[ℂ] (M.ρ (Restricted.gen .H)).eigenspace μ :=
      f.restrict (fun v hv => hf μ v hv)
    have hg : Function.Injective g := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro w hw
      exact Subtype.ext (hinj μ w w.2 (congrArg Subtype.val hw))
    have hgs := LinearMap.injective_iff_surjective.mp hg
    intro v hv
    obtain ⟨w, hw⟩ := hgs ⟨v, hv⟩
    exact ⟨w, congrArg Subtype.val hw⟩
  exact (Module.End.isUnit_iff _).mpr ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩

/-- The due reduced to weight vectors: `θ` is a unit as soon as it kills no nonzero weight vector.
Catalogue: qt-con-braiding-and-twist-operators-of-weight-modules. -/
theorem isUnit_theta_of_weightwise {r : ℕ} (M : WeightModule.{u} r)
    (hinj : ∀ (μ : ℂ) (v : M), v ∈ (M.ρ (Restricted.gen .H)).eigenspace μ →
      theta M v = 0 → v = 0) :
    IsUnit (theta M) :=
  isUnit_of_weightwise M (theta M) (theta_mem_eigenspace M) hinj

/-- `E^r = 0` on a weight module, from the relation `E^r = 0` of `Ū_q sl(2)`.
Catalogue: qt-con-braiding-and-twist-operators-of-weight-modules. -/
theorem rhoE_pow_r {r : ℕ} (M : WeightModule.{u} r) : M.ρ (Restricted.gen .E) ^ r = 0 := by
  rw [← map_pow, ← map_zero M.ρ]
  congr 1
  simp only [Restricted.gen, ← map_pow]
  rw [← map_zero (RingQuot.mkAlgHom ℂ (RestrictedRel ℂ (qRootUnit r) r))]
  exact RingQuot.mkAlgHom_rel ℂ RestrictedRel.ePow

/-- `[E, F] = (K − K⁻¹)/(q − q⁻¹)` on a weight module.
Catalogue: qt-con-braiding-and-twist-operators-of-weight-modules. -/
theorem rhoE_rhoF_comm {r : ℕ} (M : WeightModule.{u} r) :
    M.ρ (Restricted.gen .E) * M.ρ (Restricted.gen .F) -
      M.ρ (Restricted.gen .F) * M.ρ (Restricted.gen .E) =
      (((qRootUnit r : ℂ) - (((qRootUnit r)⁻¹ : ℂˣ) : ℂ))⁻¹) •
        (M.ρ (Restricted.gen .K) - M.ρ (Restricted.gen .Kinv)) := by
  simp only [← map_mul, ← map_sub, ← map_smul]
  congr 1
  simp only [Restricted.gen, ← map_mul, ← map_sub, ← map_smul]
  exact RingQuot.mkAlgHom_rel ℂ RestrictedRel.eF

/-- `K⁻¹ v = q^{−λ} v` on a weight vector `v` of weight `λ`.
Catalogue: qt-con-braiding-and-twist-operators-of-weight-modules. -/
theorem rhoKinv_apply {r : ℕ} (M : WeightModule.{u} r) (μ : ℂ) (v : M)
    (hv : v ∈ (M.ρ (Restricted.gen .H)).eigenspace μ) :
    M.ρ (Restricted.gen .Kinv) v = qPow r (-μ) • v := by
  have h := LinearMap.congr_fun (rhoKinv_mul_rhoK M) v
  rw [Module.End.mul_apply, M.k_eq_qPow μ v hv, map_smul, Module.End.one_apply] at h
  have hq : qPow r (-μ) * qPow r μ = 1 := by
    rw [qPow, qPow, ← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    ring
  calc M.ρ (Restricted.gen .Kinv) v
      = (qPow r (-μ) * qPow r μ) • M.ρ (Restricted.gen .Kinv) v := by rw [hq, one_smul]
    _ = qPow r (-μ) • v := by rw [mul_smul, h]

/-- `θ` at `r = 2`: `θ v = K (q^{−H²/2} v − {1} K F q^{−H²/2} E v)` (the terms `n = 0, 1` of (32)).
Catalogue: qt-con-braiding-and-twist-operators-of-weight-modules. -/
theorem theta_two_apply (M : WeightModule.{u} 2) (v : M) :
    theta M v = M.ρ (Restricted.gen .K) (qH2 M v - qBracket 2 1 •
      M.ρ (Restricted.gen .K) (M.ρ (Restricted.gen .F) (qH2 M (M.ρ (Restricted.gen .E) v)))) := by
  have hb : qBracket 2 1 ≠ 0 := qBracket_one_ne_zero 2
  have hc1 : qBracket 2 1 ^ (2 * 1) / ∏ j ∈ Finset.Icc (1 : ℕ) 1, qBracket 2 (j : ℂ) =
      qBracket 2 1 := by
    rw [Finset.Icc_self, Finset.prod_singleton, Nat.cast_one, mul_one, pow_two, mul_div_assoc,
      div_self hb, mul_one]
  have hc0 : qBracket 2 1 ^ (2 * 0) / ∏ j ∈ Finset.Icc (1 : ℕ) 0, qBracket 2 (j : ℂ) = 1 := by
    rw [Finset.Icc_eq_empty (by norm_num), Finset.prod_empty, mul_zero, pow_zero, div_one]
  simp only [theta, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hc0, hc1]
  simp [qPow, sub_eq_add_neg]

/-- At `r = 2`, `θ` kills no nonzero weight vector: for `v` of weight `λ`, `E` applied to
`θ v = 0` gives `q^{−(λ² + 4λ + 8)/2} E v = 0` (by `E² = 0` and `[E, F] = (K − K⁻¹)/(q − q⁻¹)`),
so `E v = 0`, and then `θ v = q^{λ} q^{−λ²/2} v`.
Catalogue: qt-con-braiding-and-twist-operators-of-weight-modules. -/
theorem theta_two_weight_injective (M : WeightModule.{u} 2) (μ : ℂ) (v : M)
    (hv : v ∈ (M.ρ (Restricted.gen .H)).eigenspace μ) (h0 : theta M v = 0) : v = 0 := by
  have hb : qBracket 2 1 ≠ 0 := qBracket_one_ne_zero 2
  have hKinj : Function.Injective (M.ρ (Restricted.gen .K)) :=
    ((Module.End.isUnit_iff _).mp (isUnit_rhoK M)).1
  rw [theta_two_apply] at h0
  have hS := hKinj (h0.trans (map_zero _).symm)
  have hu := rhoE_mem_eigenspace M μ v hv
  have hEu : M.ρ (Restricted.gen .E) (M.ρ (Restricted.gen .E) v) = 0 := by
    have h := LinearMap.congr_fun (rhoE_pow_r M) v
    rw [pow_two, Module.End.mul_apply, LinearMap.zero_apply] at h
    exact h
  have hFu : M.ρ (Restricted.gen .F) (M.ρ (Restricted.gen .E) v) ∈
      (M.ρ (Restricted.gen .H)).eigenspace μ := by
    have h := rhoF_mem_eigenspace M _ _ hu
    rwa [add_sub_cancel_right] at h
  rw [qH2_apply M _ _ hu, qH2_apply M _ _ hv, map_smul, map_smul, M.k_eq_qPow μ _ hFu] at hS
  have hEF : M.ρ (Restricted.gen .E) (M.ρ (Restricted.gen .F) (M.ρ (Restricted.gen .E) v)) =
      ((((qRootUnit 2 : ℂ) - (((qRootUnit 2)⁻¹ : ℂˣ) : ℂ))⁻¹) *
        (qPow 2 (μ + 2) - qPow 2 (-(μ + 2)))) • M.ρ (Restricted.gen .E) v := by
    have h := LinearMap.congr_fun (rhoE_rhoF_comm M) (M.ρ (Restricted.gen .E) v)
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, hEu, map_zero,
      sub_zero] at h
    rw [h, M.k_eq_qPow _ _ hu, rhoKinv_apply M _ _ hu, ← sub_smul, smul_smul]
  have hq : ((qRootUnit 2 : ℂˣ) : ℂ) - (((qRootUnit 2)⁻¹ : ℂˣ) : ℂ) = qBracket 2 1 := by
    rw [Units.val_inv_eq_inv_val, qRootUnit, Units.val_mk0, qBracket, qPow, qPow,
      ← Complex.exp_neg]
    congr 2
    ring
  rw [hq] at hEF
  have hEv : M.ρ (Restricted.gen .E) v = 0 := by
    have h := congrArg (M.ρ (Restricted.gen .E)) hS
    rw [map_sub, map_smul, map_smul, map_smul, map_smul, hEF, map_zero, smul_smul, smul_smul,
      smul_smul, ← sub_smul] at h
    refine (smul_eq_zero.mp h).resolve_left ?_
    have hA : qPow 2 (-μ ^ 2 / 2) = qPow 2 (-(μ + 2) ^ 2 / 2) * qPow 2 μ * qPow 2 (μ + 2) := by
      simp only [qPow, ← Complex.exp_add]
      congr 1
      ring
    have e : qBracket 2 1 * qPow 2 (-(μ + 2) ^ 2 / 2) * qPow 2 μ *
        ((qBracket 2 1)⁻¹ * (qPow 2 (μ + 2) - qPow 2 (-(μ + 2)))) =
        qPow 2 (-(μ + 2) ^ 2 / 2) * qPow 2 μ * (qPow 2 (μ + 2) - qPow 2 (-(μ + 2))) := by
      rw [show qBracket 2 1 * qPow 2 (-(μ + 2) ^ 2 / 2) * qPow 2 μ *
          ((qBracket 2 1)⁻¹ * (qPow 2 (μ + 2) - qPow 2 (-(μ + 2)))) =
          qPow 2 (-(μ + 2) ^ 2 / 2) * qPow 2 μ * (qPow 2 (μ + 2) - qPow 2 (-(μ + 2))) *
            (qBracket 2 1 * (qBracket 2 1)⁻¹) by ring, mul_inv_cancel₀ hb, mul_one]
    rw [e, hA, mul_sub, sub_sub_cancel]
    exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
      (Complex.exp_ne_zero _)
  simp only [hEv, map_zero, smul_zero, sub_zero] at hS
  exact (smul_eq_zero.mp hS).resolve_left (Complex.exp_ne_zero _)

/-- The case `r = 2` of `IsUnit (theta M)`: `θ` is invertible on every weight module.
Catalogue: qt-con-braiding-and-twist-operators-of-weight-modules. -/
theorem isUnit_theta_two (M : WeightModule.{u} 2) : IsUnit (theta M) :=
  isUnit_theta_of_weightwise M (theta_two_weight_injective M)

end QuantumSl2.WeightModule.BraidingTwistFurtherChecks
