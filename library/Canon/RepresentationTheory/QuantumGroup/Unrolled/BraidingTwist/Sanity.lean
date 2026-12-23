import Canon.RepresentationTheory.QuantumGroup.Unrolled.BraidingTwist.Widening.CheckIsUnitTheta
import Canon.Lemmas.QuantumSl2.Unrolled.TypicalThree
import Canon.Lemmas.QuantumSl2.Unrolled.WeightVector

universe u

open TensorProduct QuantumSl2 QuantumSl2.WeightModule

namespace QuantumSl2.WeightModule.BraidingTwistSanity

open TypicalTwo

/-! ### The operators beneath the braiding and the twist -/

/-- Clause (1) of the page: `q^{H⊗H/2}(v ⊗ v') = q^{λλ'/2} v ⊗ v'` on weight vectors of weights
`λ`, `λ'`. -/
theorem qHH_tmul {r : ℕ} (M N : WeightModule.{u} r) (a b : ℂ) (v : M)
    (hv : v ∈ (M.ρ (Restricted.gen .H)).eigenspace a) (w : N)
    (hw : w ∈ (N.ρ (Restricted.gen .H)).eigenspace b) :
    qHH M N (v ⊗ₜ w) = qPow r (a * b / 2) • (v ⊗ₜ w) :=
  toModule_directSum_tmul M N (fun i => qPow r (i.1 * i.2 / 2)) a b v hv w hw

/-- Clause (4) of the page: `q^{−H²/2} v = q^{−λ²/2} v` on a weight vector of weight `λ`. -/
theorem qH2_apply {r : ℕ} (M : WeightModule.{u} r) (a : ℂ) (v : M)
    (hv : v ∈ (M.ρ (Restricted.gen .H)).eigenspace a) : qH2 M v = qPow r (-a ^ 2 / 2) • v :=
  toModule_decomp_apply M (fun μ => qPow r (-μ ^ 2 / 2)) a v hv

/-- On `v ⊗ w` with `E v = 0` only the term `n = 0` of Ohtsuki's sum acts:
`R(v ⊗ w) = q^{λλ'/2} v ⊗ w`. -/
theorem R_tmul_of_rhoE_eq_zero {r : ℕ} (hr : 1 ≤ r) (M N : WeightModule.{u} r) (a b : ℂ) (v : M)
    (hv : v ∈ (M.ρ (Restricted.gen .H)).eigenspace a) (w : N)
    (hw : w ∈ (N.ρ (Restricted.gen .H)).eigenspace b) (hE : M.ρ (Restricted.gen .E) v = 0) :
    R M N (v ⊗ₜ w) = qPow r (a * b / 2) • (v ⊗ₜ w) := by
  rw [R, LinearMap.comp_apply, sum_map_pow_tmul_of_eq_zero hr _ _ _ v w hE, map_smul,
    qHH_tmul M N a b v hv w hw]
  simp [qPow_zero]

/-- On `v ⊗ w` with `F w = 0` only the term `n = 0` of Ohtsuki's sum acts. -/
theorem R_tmul_of_rhoF_eq_zero {r : ℕ} (hr : 1 ≤ r) (M N : WeightModule.{u} r) (a b : ℂ) (v : M)
    (hv : v ∈ (M.ρ (Restricted.gen .H)).eigenspace a) (w : N)
    (hw : w ∈ (N.ρ (Restricted.gen .H)).eigenspace b) (hF : N.ρ (Restricted.gen .F) w = 0) :
    R M N (v ⊗ₜ w) = qPow r (a * b / 2) • (v ⊗ₜ w) := by
  rw [R, LinearMap.comp_apply, sum_map_pow_tmul_of_eq_zero_right hr _ _ _ v w hF, map_smul,
    qHH_tmul M N a b v hv w hw]
  simp [qPow_zero]

/-- Ohtsuki's `R` on `e₁ ⊗ e₀` in `V_α ⊗ V_β` at `r = 2`, where the term `n = 1` acts:
`R(e₁ ⊗ e₀) = q^{(α−1)(β+1)/2} e₁ ⊗ e₀ + {α+1} q^{(α+1)(β−1)/2} e₀ ⊗ e₁`. -/
theorem R_typical_two (α β : ℂ) (hα : α ∈ typicalColours 2) (hβ : β ∈ typicalColours 2) :
    R (typical 2 α hα) (typical 2 β hβ) (e1 α hα ⊗ₜ e0 β hβ) =
      qPow 2 ((α - 1) * (β + 1) / 2) • (e1 α hα ⊗ₜ[ℂ] e0 β hβ) +
      (qBracket 2 (α + 1) * qPow 2 ((α + 1) * (β - 1) / 2)) • (e0 α hα ⊗ₜ[ℂ] e1 β hβ) := by
  have hb : qBracket 2 1 ≠ 0 := by
    rw [qBracket_two_one]; exact mul_ne_zero two_ne_zero Complex.I_ne_zero
  rw [R, LinearMap.comp_apply, sum_map_pow_e1_e0, map_add, map_smul, map_smul,
    qHH_tmul _ _ _ _ _ (e1_mem α hα) _ (e0_mem β hβ),
    qHH_tmul _ _ _ _ _ (e0_mem α hα) _ (e1_mem β hβ), smul_smul, smul_smul]
  congr 2
  · simp [qPow_zero]
  · simp only [mul_one, Finset.Icc_self, Finset.prod_singleton, Nat.cast_one, sub_self, mul_zero,
      zero_div, qPow_zero]
    field_simp

/-! ### The braiding -/

/-- The braiding on `v ⊗ w` for a highest weight vector `v` (`E v = 0`) of weight `λ` and a weight
vector `w` of weight `λ'`, for every `r ≥ 1` and all weight modules: `c(v ⊗ w) = q^{λλ'/2} w ⊗ v`.
The scalar is that of clause (1), and the two factors are exchanged. -/
theorem braiding_tmul_of_rhoE_eq_zero {r : ℕ} (hr : 1 ≤ r) (M N : WeightModule.{u} r) (a b : ℂ)
    (v : M) (hv : v ∈ (M.ρ (Restricted.gen .H)).eigenspace a) (w : N)
    (hw : w ∈ (N.ρ (Restricted.gen .H)).eigenspace b) (hE : M.ρ (Restricted.gen .E) v = 0) :
    braiding M N (v ⊗ₜ w) = qPow r (a * b / 2) • (w ⊗ₜ v) := by
  rw [braiding, LinearMap.comp_apply, R_tmul_of_rhoE_eq_zero hr M N a b v hv w hw hE, map_smul,
    LinearEquiv.coe_coe, TensorProduct.comm_tmul]

/-- The braiding on `v ⊗ w` for a weight vector `v` of weight `λ` and a lowest weight vector `w`
(`F w = 0`) of weight `λ'`, for every `r ≥ 1`: `c(v ⊗ w) = q^{λλ'/2} w ⊗ v`. -/
theorem braiding_tmul_of_rhoF_eq_zero {r : ℕ} (hr : 1 ≤ r) (M N : WeightModule.{u} r) (a b : ℂ)
    (v : M) (hv : v ∈ (M.ρ (Restricted.gen .H)).eigenspace a) (w : N)
    (hw : w ∈ (N.ρ (Restricted.gen .H)).eigenspace b) (hF : N.ρ (Restricted.gen .F) w = 0) :
    braiding M N (v ⊗ₜ w) = qPow r (a * b / 2) • (w ⊗ₜ v) := by
  rw [braiding, LinearMap.comp_apply, R_tmul_of_rhoF_eq_zero hr M N a b v hv w hw hF, map_smul,
    LinearEquiv.coe_coe, TensorProduct.comm_tmul]

/-- The braiding on `V_α ⊗ V_β` at `r = 2`, on the basis vector `e₁ ⊗ e₀` where the term `n = 1`
of the sum acts:
`c(e₁ ⊗ e₀) = q^{(α−1)(β+1)/2} e₀ ⊗ e₁ + {α+1} q^{(α+1)(β−1)/2} e₁ ⊗ e₀`.
The second scalar is read on the weights of `E e₁ ⊗ F e₀`: the sum acts before `q^{H⊗H/2}`. -/
theorem braiding_typical_two (α β : ℂ) (hα : α ∈ typicalColours 2)
    (hβ : β ∈ typicalColours 2) :
    braiding (typical 2 α hα) (typical 2 β hβ) (e1 α hα ⊗ₜ e0 β hβ) =
      qPow 2 ((α - 1) * (β + 1) / 2) • (e0 β hβ ⊗ₜ[ℂ] e1 α hα) +
      (qBracket 2 (α + 1) * qPow 2 ((α + 1) * (β - 1) / 2)) • (e1 β hβ ⊗ₜ[ℂ] e0 α hα) := by
  rw [braiding, LinearMap.comp_apply, R_typical_two]
  simp only [map_add, map_smul, LinearEquiv.coe_coe, TensorProduct.comm_tmul]

/-- The braiding on `V₀ ⊗ V₂` at `r = 2` with every constant explicit and the basis vectors
written out (`Pi.single 0 1` of weight `α + 1`, `Pi.single 1 1` of weight `α − 1`):
`c(e₁ ⊗ e₀) = q^{−3/2} e₀ ⊗ e₁ + 2i q^{1/2} e₁ ⊗ e₀` in `V₂ ⊗ V₀`. -/
theorem braiding_typical_zero_two (h0 : (0 : ℂ) ∈ typicalColours 2)
    (h2 : (2 : ℂ) ∈ typicalColours 2) :
    braiding (typical 2 0 h0) (typical 2 2 h2)
        ((Pi.single (1 : Fin 2) (1 : ℂ) : typical 2 0 h0) ⊗ₜ
          (Pi.single (0 : Fin 2) (1 : ℂ) : typical 2 2 h2)) =
      qPow 2 (-3 / 2) • ((Pi.single (0 : Fin 2) (1 : ℂ) : typical 2 2 h2) ⊗ₜ[ℂ]
          (Pi.single (1 : Fin 2) (1 : ℂ) : typical 2 0 h0)) +
      (2 * Complex.I * qPow 2 (1 / 2)) • ((Pi.single (1 : Fin 2) (1 : ℂ) : typical 2 2 h2) ⊗ₜ[ℂ]
          (Pi.single (0 : Fin 2) (1 : ℂ) : typical 2 0 h0)) := by
  have h := braiding_typical_two 0 2 h0 h2
  rw [show ((0 : ℂ) - 1) * (2 + 1) / 2 = -3 / 2 by norm_num,
    show ((0 : ℂ) + 1) * (2 - 1) / 2 = 1 / 2 by norm_num, zero_add, qBracket_two_one] at h
  exact h

/-- The three other basis vectors of `V_α ⊗ V_β` at `r = 2`: with the preceding value this is the
whole matrix of the braiding there. -/
theorem braiding_typical_two_basis (α β : ℂ) (hα : α ∈ typicalColours 2)
    (hβ : β ∈ typicalColours 2) :
    braiding (typical 2 α hα) (typical 2 β hβ) (e0 α hα ⊗ₜ e0 β hβ) =
        qPow 2 ((α + 1) * (β + 1) / 2) • (e0 β hβ ⊗ₜ[ℂ] e0 α hα) ∧
      braiding (typical 2 α hα) (typical 2 β hβ) (e0 α hα ⊗ₜ e1 β hβ) =
        qPow 2 ((α + 1) * (β - 1) / 2) • (e1 β hβ ⊗ₜ[ℂ] e0 α hα) ∧
      braiding (typical 2 α hα) (typical 2 β hβ) (e1 α hα ⊗ₜ e1 β hβ) =
        qPow 2 ((α - 1) * (β - 1) / 2) • (e1 β hβ ⊗ₜ[ℂ] e1 α hα) :=
  ⟨braiding_tmul_of_rhoE_eq_zero (by decide) (typical 2 α hα) (typical 2 β hβ) (α + 1) (β + 1)
      (e0 α hα) (e0_mem α hα) (e0 β hβ) (e0_mem β hβ) (E_e0 α hα),
    braiding_tmul_of_rhoE_eq_zero (by decide) (typical 2 α hα) (typical 2 β hβ) (α + 1) (β - 1)
      (e0 α hα) (e0_mem α hα) (e1 β hβ) (e1_mem β hβ) (E_e0 α hα),
    braiding_tmul_of_rhoF_eq_zero (by decide) (typical 2 α hα) (typical 2 β hβ) (α - 1) (β - 1)
      (e1 α hα) (e1_mem α hα) (e1 β hβ) (e1_mem β hβ) (F_e1 β hβ)⟩

/-- The double braiding on the highest weight vector of `V_α ⊗ V_β` at `r = 2` is the scalar
`q^{(α+1)(β+1)}`. -/
theorem braiding_braiding_typical_two (α β : ℂ) (hα : α ∈ typicalColours 2)
    (hβ : β ∈ typicalColours 2) :
    braiding (typical 2 β hβ) (typical 2 α hα)
        (braiding (typical 2 α hα) (typical 2 β hβ) (e0 α hα ⊗ₜ e0 β hβ)) =
      qPow 2 ((α + 1) * (β + 1)) • (e0 α hα ⊗ₜ[ℂ] e0 β hβ) := by
  rw [(braiding_typical_two_basis α β hα hβ).1, map_smul, (braiding_typical_two_basis β α hβ hα).1,
    smul_smul, ← qPow_add]
  congr 2; ring

/-- The braiding is not a symmetry: on `V₀ ⊗ V₂` at `r = 2` the double braiding is not the
identity (it is `q³ = −i` on the highest weight vector). In particular the braiding is not the
flip. -/
theorem braiding_comp_braiding_ne_id :
    braiding (typical 2 2 two_mem) (typical 2 0 zero_mem) ∘ₗ
      braiding (typical 2 0 zero_mem) (typical 2 2 two_mem) ≠ LinearMap.id := by
  intro h
  have h1 := braiding_braiding_typical_two 0 2 zero_mem two_mem
  rw [← LinearMap.comp_apply, h, LinearMap.id_apply] at h1
  have h2 := congrArg (tensorCoord 0 zero_mem 2 two_mem 0 0) h1
  rw [map_smul, tensorCoord_tmul, coord_e0, coord_e0] at h2
  have h3 : qPow 2 3 = 1 := by
    have : qPow 2 ((0 + 1) * (2 + 1)) = 1 := by simpa using h2.symm
    rwa [show ((0 : ℂ) + 1) * (2 + 1) = 3 by norm_num] at this
  rw [show (3 : ℂ) = 2 + 1 by norm_num, qPow_add, qPow_two_two, qPow_two_one] at h3
  have := congrArg Complex.im h3
  simp at this

/-! ### The braiding at `r = 3`: the term `n = 2` of the sum -/

/-- Ohtsuki's `R` on `e₂ ⊗ e₀` in `V_α ⊗ V_β` at `r = 3`, where the three terms `n = 0, 1, 2` of
the sum act:
`R(e₂ ⊗ e₀) = q^{(α−2)(β+2)/2} e₂ ⊗ e₀ + {α+1} q^{αβ/2} e₁ ⊗ e₁ +
  q {α+1}{α+2} q^{(α+2)(β−2)/2} e₀ ⊗ e₂`.
The last coefficient holds the factor `q^{n(n−1)/2} = q` and the factorial `{2}! = {1}{2}` of the
term `n = 2` (at `r = 3`, `{2} = {1}`). -/
theorem R_typical_three (α β : ℂ) (hα : α ∈ typicalColours 3) (hβ : β ∈ typicalColours 3) :
    R (typical 3 α hα) (typical 3 β hβ) (TypicalThree.e2 α hα ⊗ₜ TypicalThree.e0 β hβ) =
      qPow 3 ((α - 2) * (β + 2) / 2) • (TypicalThree.e2 α hα ⊗ₜ[ℂ] TypicalThree.e0 β hβ) +
      (qBracket 3 (α + 1) * qPow 3 (α * β / 2)) •
        (TypicalThree.e1 α hα ⊗ₜ[ℂ] TypicalThree.e1 β hβ) +
      (qPow 3 1 * qBracket 3 (α + 1) * qBracket 3 (α + 2) * qPow 3 ((α + 2) * (β - 2) / 2)) •
        (TypicalThree.e0 α hα ⊗ₜ[ℂ] TypicalThree.e2 β hβ) := by
  have hb : qBracket 3 1 ≠ 0 := qBracket_one_ne_zero 3
  have hI : Finset.Icc 1 2 = {1, 2} := rfl
  rw [R, LinearMap.comp_apply, TypicalThree.sum_map_pow_e2_e0, map_add, map_add, map_smul,
    map_smul, map_smul,
    qHH_tmul _ _ _ _ _ (TypicalThree.e2_mem α hα) _ (TypicalThree.e0_mem β hβ),
    qHH_tmul _ _ _ _ _ (TypicalThree.e1_mem α hα) _ (TypicalThree.e1_mem β hβ),
    qHH_tmul _ _ _ _ _ (TypicalThree.e0_mem α hα) _ (TypicalThree.e2_mem β hβ), smul_smul,
    smul_smul, smul_smul]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · congr 1
    simp [qPow_zero]
  · congr 1
    simp only [mul_one, Finset.Icc_self, Finset.prod_singleton, Nat.cast_one, sub_self,
      mul_zero, zero_div, qPow_zero]
    field_simp
  · congr 1
    rw [hI, Finset.prod_pair (by decide), Nat.cast_one, Nat.cast_ofNat, qBracket_three_two,
      show (2 : ℂ) * (2 - 1) / 2 = 1 by norm_num]
    field_simp

/-- The braiding on `V_α ⊗ V_β` at `r = 3`, on the basis vector `e₂ ⊗ e₀`, where the three terms
`n = 0, 1, 2` of the sum act:
`c(e₂ ⊗ e₀) = q^{(α−2)(β+2)/2} e₀ ⊗ e₂ + {α+1} q^{αβ/2} e₁ ⊗ e₁ +
  q {α+1}{α+2} q^{(α+2)(β−2)/2} e₂ ⊗ e₀`.
The last coefficient is that of the term `n = 2`, `({1}⁴/{2}!) q^{2·1/2} E² ⊗ F²`: it tells the
factor `q^{n(n−1)/2}` from `q^{−n(n−1)/2}` and the factorial `{2}! = {1}{2}` from `{2}`. -/
theorem braiding_typical_three (α β : ℂ) (hα : α ∈ typicalColours 3)
    (hβ : β ∈ typicalColours 3) :
    braiding (typical 3 α hα) (typical 3 β hβ) (TypicalThree.e2 α hα ⊗ₜ TypicalThree.e0 β hβ) =
      qPow 3 ((α - 2) * (β + 2) / 2) • (TypicalThree.e0 β hβ ⊗ₜ[ℂ] TypicalThree.e2 α hα) +
      (qBracket 3 (α + 1) * qPow 3 (α * β / 2)) •
        (TypicalThree.e1 β hβ ⊗ₜ[ℂ] TypicalThree.e1 α hα) +
      (qPow 3 1 * qBracket 3 (α + 1) * qBracket 3 (α + 2) * qPow 3 ((α + 2) * (β - 2) / 2)) •
        (TypicalThree.e2 β hβ ⊗ₜ[ℂ] TypicalThree.e0 α hα) := by
  rw [braiding, LinearMap.comp_apply, R_typical_three]
  simp only [map_add, map_smul, LinearEquiv.coe_coe, TensorProduct.comm_tmul]

/-- At `r = 1` (`E` acts by `0`) the braiding is `q^{H⊗H/2}` followed by the flip, on all weight
vectors. -/
theorem braiding_r_one (M N : WeightModule.{u} 1) (a b : ℂ) (v : M)
    (hv : v ∈ (M.ρ (Restricted.gen .H)).eigenspace a) (w : N)
    (hw : w ∈ (N.ρ (Restricted.gen .H)).eigenspace b) :
    braiding M N (v ⊗ₜ w) = qPow 1 (a * b / 2) • (w ⊗ₜ v) := by
  refine braiding_tmul_of_rhoE_eq_zero le_rfl M N a b v hv w hw ?_
  have h := BraidingTwistFurtherChecks.rhoE_pow_r M
  rw [pow_one] at h
  rw [h, LinearMap.zero_apply]

/-- Off the page's domain, at `r = 0`, the sum is empty and the braiding is `0`. -/
theorem braiding_r_zero (M N : WeightModule.{u} 0) : braiding M N = 0 := by
  simp [braiding, R]

/-! ### The twist -/

/-- On a highest weight vector `v` (`E v = 0`) of weight `λ`, for `r ≥ 1`:
`θ v = K^{r−1} q^{−H²/2} v = q^{(r−1)λ − λ²/2} v`. -/
theorem theta_apply_of_rhoE_eq_zero {r : ℕ} (hr : 1 ≤ r) (M : WeightModule.{u} r) (a : ℂ) (v : M)
    (hv : v ∈ (M.ρ (Restricted.gen .H)).eigenspace a) (hE : M.ρ (Restricted.gen .E) v = 0) :
    theta M v = qPow r (((r : ℂ) - 1) * a - a ^ 2 / 2) • v := by
  rw [theta, LinearMap.comp_apply, BraidingTwistCheckIsUnitTheta.sum_apply_of_rhoE hr M a v hv hE,
    map_smul, rhoK_pow_apply M _ a v hv, smul_smul, ← qPow_add, Nat.cast_sub hr, Nat.cast_one]
  congr 2; ring

/-- On the page's domain `r ≥ 2` (that of the source) the twist is a two-sided inverse of `θ`: the
value `0` that stands where `θ` is not invertible is never taken there. -/
theorem twist_mul_theta {r : ℕ} (hr : 2 ≤ r) (M : WeightModule.{u} r) :
    twist M * theta M = 1 ∧ theta M * twist M = 1 :=
  ⟨Ring.inverse_mul_cancel _ (BraidingTwistCheckIsUnitTheta.isUnit_theta hr M),
    Ring.mul_inverse_cancel _ (BraidingTwistCheckIsUnitTheta.isUnit_theta hr M)⟩

/-- The twist on a highest weight vector `v` (`E v = 0`) of weight `λ`, for every `r ≥ 2` and every
weight module: `θ_M v = q^{λ²/2 − (r−1)λ} v`. -/
theorem twist_apply_of_rhoE_eq_zero {r : ℕ} (hr : 2 ≤ r) (M : WeightModule.{u} r) (a : ℂ) (v : M)
    (hv : v ∈ (M.ρ (Restricted.gen .H)).eigenspace a) (hE : M.ρ (Restricted.gen .E) v = 0) :
    twist M v = qPow r (a ^ 2 / 2 - ((r : ℂ) - 1) * a) • v := by
  have h1 := theta_apply_of_rhoE_eq_zero (by omega) M a v hv hE
  have h2 : twist M (theta M v) = v := by
    rw [← Module.End.mul_apply, (twist_mul_theta hr M).1, Module.End.one_apply]
  rw [h1, map_smul] at h2
  rw [(eq_inv_smul_iff₀ (qPow_ne_zero r _)).mpr h2, ← qPow_neg]
  congr 2; ring

section Theta

variable (α : ℂ) (hα : α ∈ typicalColours 2)

/-- The powers of `q` met in `θ` on `V_α` at `r = 2`, in the atoms `q^{−α²/2}`, `q^{α/2}`,
`q^{1/2}`. -/
theorem qPow_atoms :
    qPow 2 (α + 1) = qPow 2 (α / 2) ^ 2 * qPow 2 (1 / 2) ^ 2 ∧
    qPow 2 (α - 1) = qPow 2 (α / 2) ^ 2 * (qPow 2 (1 / 2) ^ 2)⁻¹ ∧
    qPow 2 (-(α + 1)) = (qPow 2 (α / 2) ^ 2 * qPow 2 (1 / 2) ^ 2)⁻¹ ∧
    qPow 2 (-(α + 1) ^ 2 / 2) = qPow 2 (-α ^ 2 / 2) * (qPow 2 (α / 2) ^ 2)⁻¹ *
      (qPow 2 (1 / 2))⁻¹ ∧
    qPow 2 (-(α - 1) ^ 2 / 2) = qPow 2 (-α ^ 2 / 2) * qPow 2 (α / 2) ^ 2 * (qPow 2 (1 / 2))⁻¹ ∧
    qPow 2 ((1 - α ^ 2) / 2) = qPow 2 (-α ^ 2 / 2) * qPow 2 (1 / 2) ∧
    qPow 2 ((1 - α ^ 2) / 2) = qPow 2 (-α ^ 2 / 2) * (qPow 2 (1 / 2) ^ 7)⁻¹ := by
  have h4 : qPow 2 (-α ^ 2 / 2 + -((7 : ℕ) * (1 / 2)) + 4) =
      qPow 2 (-α ^ 2 / 2) * (qPow 2 (1 / 2) ^ 7)⁻¹ := by
    rw [qPow_add, qPow_add, qPow_neg, qPow_natCast_mul, qPow_two_four, mul_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← qPow_natCast_mul, ← qPow_natCast_mul, ← qPow_add]; congr 1; push_cast; ring
  · rw [← qPow_natCast_mul, ← qPow_natCast_mul, ← qPow_neg, ← qPow_add]; congr 1; push_cast; ring
  · rw [← qPow_natCast_mul, ← qPow_natCast_mul, ← qPow_add, ← qPow_neg]; congr 1; push_cast; ring
  · rw [← qPow_natCast_mul, ← qPow_neg, ← qPow_neg, ← qPow_add, ← qPow_add]; congr 1
    push_cast; ring
  · rw [← qPow_natCast_mul, ← qPow_neg, ← qPow_add, ← qPow_add]; congr 1; push_cast; ring
  · rw [← qPow_add]; congr 1; ring
  · rw [← h4]; congr 1; push_cast; ring

/-- `θ e₀ = q^{(1−α²)/2} e₀` on `V_α` at `r = 2`: the term `n = 0` alone. -/
theorem theta_e0 : theta (typical 2 α hα) (e0 α hα) = qPow 2 ((1 - α ^ 2) / 2) • e0 α hα := by
  rw [theta_apply_of_rhoE_eq_zero (by decide) (typical 2 α hα) (α + 1) (e0 α hα) (e0_mem α hα)
    (E_e0 α hα)]
  congr 2; push_cast; ring

/-- `θ e₁ = q^{(1−α²)/2} e₁` on `V_α` at `r = 2`: here the term `n = 1` acts, through
`S(F) = −KF`, in the order `E`, then `q^{−H²/2}`, then `S(F)`, then `K^{r−1}`. -/
theorem theta_e1 : theta (typical 2 α hα) (e1 α hα) = qPow 2 ((1 - α ^ 2) / 2) • e1 α hα := by
  obtain ⟨h1, h2, h3, h4, h5, -, h7⟩ := qPow_atoms α
  have hb : qBracket 2 1 ≠ 0 := by
    rw [qBracket_two_one]; exact mul_ne_zero two_ne_zero Complex.I_ne_zero
  rw [theta, LinearMap.comp_apply, sum_range_two_comp_pow_apply, E_e1]
  simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, map_smul, map_add,
    qH2_apply _ _ _ (e0_mem α hα), qH2_apply _ _ _ (e1_mem α hα), F_e0, K_e1,
    Finset.Icc_self, Finset.prod_singleton, Nat.cast_zero, Nat.cast_one,
    mul_zero, zero_mul, sub_self, zero_div, qPow_zero, mul_one, div_one, smul_smul,
    smul_neg, Nat.reduceSub, pow_one, pow_zero, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one,
    Finset.prod_empty]
  rw [← sub_eq_add_neg, ← sub_smul]
  congr 1
  rw [qBracket.eq_1 2 (α + 1), h1, h3, h2, h4, h5, h7]
  have := qPow_ne_zero 2 (α / 2)
  have := qPow_ne_zero 2 (1 / 2)
  have := qPow_ne_zero 2 (-α ^ 2 / 2)
  field_simp
  ring

end Theta

/-- `θ` on `V_α` at `r = 2` is the scalar `q^{(1−α²)/2}`. -/
theorem theta_typical_two (α : ℂ) (hα : α ∈ typicalColours 2) :
    theta (typical 2 α hα) = qPow 2 ((1 - α ^ 2) / 2) • 1 := by
  refine Module.Basis.ext (Pi.basisFun ℂ (Fin 2)) fun i => ?_
  simp only [Pi.basisFun_apply]
  fin_cases i
  · exact theta_e0 α hα
  · exact theta_e1 α hα

/-- The twist of `V_α` at `r = 2` is the scalar `q^{(α²−1)/2}`: the value `q^{(α²−(r−1)²)/2}` of
the twist of the typical module `V_α`, at `r = 2`. On `e₁` the term `n = 1` of `θ` acts. -/
theorem twist_typical_two (α : ℂ) (hα : α ∈ typicalColours 2) :
    twist (typical 2 α hα) = qPow 2 ((α ^ 2 - (2 - 1) ^ 2) / 2) • 1 := by
  rw [twist, theta_typical_two, inverse_smul_one _ (qPow_ne_zero _ _), ← qPow_neg]
  congr 2; ring

/-- The twist is not the identity, and `θ` itself is not the twist: on `V₀` at `r = 2` the twist
is `q^{−1/2}` and `θ` is `q^{1/2}`, and `q^{1/2} ≠ 1`, `q ≠ 1`. -/
theorem twist_typical_zero_ne :
    twist (typical 2 0 zero_mem) ≠ 1 ∧ twist (typical 2 0 zero_mem) ≠ theta (typical 2 0 zero_mem) := by
  have hne : qPow 2 (1 / 2) ≠ 1 := fun h => by
    have h2 := qPow_two_half_sq
    rw [h, one_pow] at h2
    simpa using congrArg Complex.im h2
  have hc : ∀ s : ℂ, coord 0 zero_mem 0 ((s • (1 : Module.End ℂ (typical 2 0 zero_mem)))
      (e0 0 zero_mem)) = s := fun s => by
    rw [LinearMap.smul_apply, Module.End.one_apply, map_smul, coord_e0]; simp
  refine ⟨fun h => hne ?_, fun h => hne ?_⟩
  · rw [twist_typical_two] at h
    have h1 := congrArg (fun T : Module.End ℂ (typical 2 0 zero_mem) =>
      coord 0 zero_mem 0 (T (e0 0 zero_mem))) h
    simp only [hc, Module.End.one_apply, coord_e0, if_true] at h1
    have h2 : qPow 2 (-(1 / 2)) = 1 := by
      rw [show (-(1 / 2) : ℂ) = (0 ^ 2 - (2 - 1) ^ 2) / 2 by norm_num]; exact h1
    rw [qPow_neg, inv_eq_one] at h2
    exact h2
  · rw [twist_typical_two, theta_typical_two] at h
    have h1 := congrArg (fun T : Module.End ℂ (typical 2 0 zero_mem) =>
      coord 0 zero_mem 0 (T (e0 0 zero_mem))) h
    simp only [hc] at h1
    have h2 : qPow 2 (-(1 / 2)) = qPow 2 (1 / 2) := by
      rw [show (-(1 / 2) : ℂ) = (0 ^ 2 - (2 - 1) ^ 2) / 2 by norm_num, h1]; congr 1; norm_num
    have h3 := qPow_sub_eq_one h2
    rw [show (-(1 / 2) : ℂ) - 1 / 2 = -1 by norm_num, qPow_neg, inv_eq_one, qPow_two_one] at h3
    exact absurd (congrArg Complex.im h3) (by simp)

/-! ### The twist at `r = 3`: the term `n = 2` of the sum -/

section ThetaThree

variable (α : ℂ) (hα : α ∈ typicalColours 3)

/-- The powers of `q` met in `θ` on `V_α` at `r = 3`, in the atoms `q^{−α²/2}`, `q^α`, `q`. -/
theorem qPow_three_atoms :
    qPow 3 (α + 1) = qPow 3 α * qPow 3 1 ∧
    qPow 3 (-(α + 1)) = (qPow 3 α * qPow 3 1)⁻¹ ∧
    qPow 3 (α + 2) = qPow 3 α * qPow 3 1 ^ 2 ∧
    qPow 3 (-(α + 2)) = (qPow 3 α * qPow 3 1 ^ 2)⁻¹ ∧
    qPow 3 (α - 2) = qPow 3 α * (qPow 3 1 ^ 2)⁻¹ ∧
    qPow 3 (-(α + 2) ^ 2 / 2) = qPow 3 (-α ^ 2 / 2) * (qPow 3 α ^ 2)⁻¹ * (qPow 3 1 ^ 2)⁻¹ ∧
    qPow 3 (-(α - 2) ^ 2 / 2) = qPow 3 (-α ^ 2 / 2) * qPow 3 α ^ 2 * (qPow 3 1 ^ 2)⁻¹ ∧
    qPow 3 ((4 - α ^ 2) / 2) = qPow 3 (-α ^ 2 / 2) * (qPow 3 1 ^ 4)⁻¹ ∧
    qPow 3 ((4 - α ^ 2) / 2) = qPow 3 (-α ^ 2 / 2) * (qPow 3 1 ^ 10)⁻¹ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← qPow_add]
  · rw [← qPow_add, ← qPow_neg]
  · rw [← qPow_natCast_mul, ← qPow_add]; congr 1; push_cast; ring
  · rw [← qPow_natCast_mul, ← qPow_add, ← qPow_neg]; congr 1; push_cast; ring
  · rw [← qPow_natCast_mul, ← qPow_neg, ← qPow_add]; congr 1; push_cast; ring
  · rw [← qPow_natCast_mul, ← qPow_natCast_mul, ← qPow_neg, ← qPow_neg, ← qPow_add, ← qPow_add]
    congr 1; push_cast; ring
  · rw [← qPow_natCast_mul, ← qPow_natCast_mul, ← qPow_neg, ← qPow_add, ← qPow_add]
    congr 1; push_cast; ring
  · rw [show (4 - α ^ 2) / 2 = -α ^ 2 / 2 + -(((4 : ℕ) : ℂ) * 1) + 6 by push_cast; ring,
      qPow_three_add_six, qPow_add, qPow_neg, qPow_natCast_mul]
  · rw [show (4 - α ^ 2) / 2 = -α ^ 2 / 2 + -(((10 : ℕ) : ℂ) * 1) + 6 + 6 by push_cast; ring,
      qPow_three_add_six, qPow_three_add_six, qPow_add, qPow_neg, qPow_natCast_mul]

/-- `θ e₀ = q^{(4−α²)/2} e₀` on `V_α` at `r = 3`: the term `n = 0` alone. -/
theorem theta_three_e0 : theta (typical 3 α hα) (TypicalThree.e0 α hα) =
    qPow 3 ((4 - α ^ 2) / 2) • TypicalThree.e0 α hα := by
  rw [theta_apply_of_rhoE_eq_zero (by decide) (typical 3 α hα) (α + 2) (TypicalThree.e0 α hα)
    (TypicalThree.e0_mem α hα) (TypicalThree.E_e0 α hα)]
  congr 2; push_cast; ring

/-- `θ e₁ = q^{(4−α²)/2} e₁` on `V_α` at `r = 3`: the terms `n = 0, 1` act. -/
theorem theta_three_e1 : theta (typical 3 α hα) (TypicalThree.e1 α hα) =
    qPow 3 ((4 - α ^ 2) / 2) • TypicalThree.e1 α hα := by
  obtain ⟨-, -, h3, h4, -, h6, -, h8, -⟩ := qPow_three_atoms α
  have hb : qBracket 3 1 ≠ 0 := qBracket_one_ne_zero 3
  rw [theta, LinearMap.comp_apply, sum_range_three_comp_pow_apply]
  simp only [map_smul, map_zero, smul_zero, add_zero, TypicalThree.E_e1, TypicalThree.E_e0,
    qH2_apply _ _ _ (TypicalThree.e0_mem α hα), qH2_apply _ _ _ (TypicalThree.e1_mem α hα),
    TypicalThree.neg_K_F_e0, smul_smul]
  rw [← add_smul, map_smul, rhoK_pow_apply _ _ α _ (TypicalThree.e1_mem α hα), smul_smul]
  congr 1
  simp only [Finset.Icc_self, Finset.prod_singleton, Nat.cast_zero, Nat.cast_one, mul_zero,
    zero_mul, sub_self, zero_div, qPow_zero, mul_one, div_one, pow_zero, Nat.reduceSub,
    Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.prod_empty, Nat.cast_ofNat]
  rw [qBracket.eq_1 3 (α + 2), h3, h4, h6, h8, show (2 : ℂ) * α = ((2 : ℕ) : ℂ) * α by norm_num,
    qPow_natCast_mul]
  have := qPow_ne_zero 3 α
  have := qPow_ne_zero 3 1
  have := qPow_ne_zero 3 (-α ^ 2 / 2)
  field_simp
  ring

/-- `θ e₂ = q^{(4−α²)/2} e₂` on `V_α` at `r = 3`: here the three terms `n = 0, 1, 2` act, the last
one through `S(F²) = (−KF)²`, with its factor `q^{n(n−1)/2} = q` and its factorial
`{2}! = {1}{2}`. -/
theorem theta_three_e2 : theta (typical 3 α hα) (TypicalThree.e2 α hα) =
    qPow 3 ((4 - α ^ 2) / 2) • TypicalThree.e2 α hα := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, h9⟩ := qPow_three_atoms α
  have hb : qBracket 3 1 ≠ 0 := qBracket_one_ne_zero 3
  have hI : Finset.Icc 1 2 = {1, 2} := rfl
  rw [theta, LinearMap.comp_apply, sum_range_three_comp_pow_apply]
  simp only [map_smul, TypicalThree.E_e2, TypicalThree.E_e1,
    qH2_apply _ _ _ (TypicalThree.e0_mem α hα), qH2_apply _ _ _ (TypicalThree.e1_mem α hα),
    qH2_apply _ _ _ (TypicalThree.e2_mem α hα), TypicalThree.neg_K_F_e0,
    TypicalThree.neg_K_F_e1, smul_smul]
  rw [← add_smul, ← add_smul, map_smul, rhoK_pow_apply _ _ (α - 2) _ (TypicalThree.e2_mem α hα),
    smul_smul]
  congr 1
  simp only [hI, Finset.prod_pair (show (1 : ℕ) ≠ 2 by decide), Finset.Icc_self,
    Finset.prod_singleton, Nat.cast_zero, Nat.cast_one, mul_zero, zero_mul, sub_self, zero_div,
    qPow_zero, mul_one, div_one, pow_zero, Nat.reduceSub,
    Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.prod_empty, Nat.cast_ofNat,
    qBracket_three_two]
  rw [show (2 : ℂ) * (2 - 1) / 2 = 1 by norm_num, qBracket.eq_1 3 (α + 1),
    qBracket.eq_1 3 (α + 2), h1, h2, h3, h4, h5, h6, h7, h9,
    show (2 : ℂ) * (α - 2) = ((2 : ℕ) : ℂ) * (α - 2) by norm_num, qPow_natCast_mul, h5]
  have := qPow_ne_zero 3 α
  have := qPow_ne_zero 3 1
  have := qPow_ne_zero 3 (-α ^ 2 / 2)
  field_simp
  linear_combination (qPow 3 (-(α ^ 2 / 2)) * qBracket 3 1 ^ 4 *
    (qPow 3 α ^ 4 * qPow 3 1 ^ 4 - qPow 3 α ^ 2 * qPow 3 1 ^ 2)) * qPow_three_one_sq

end ThetaThree

/-- `θ` on `V_α` at `r = 3` is the scalar `q^{(4−α²)/2}`. -/
theorem theta_typical_three (α : ℂ) (hα : α ∈ typicalColours 3) :
    theta (typical 3 α hα) = qPow 3 ((4 - α ^ 2) / 2) • 1 := by
  refine Module.Basis.ext (Pi.basisFun ℂ (Fin 3)) fun i => ?_
  simp only [Pi.basisFun_apply]
  fin_cases i
  · exact theta_three_e0 α hα
  · exact theta_three_e1 α hα
  · exact theta_three_e2 α hα

/-- The twist of `V_α` at `r = 3` is the scalar `q^{(α²−4)/2}`: the value `q^{(α²−(r−1)²)/2}` of
the twist of the typical module `V_α`, at `r = 3`. On `e₂` the term `n = 2` of `θ` acts. -/
theorem twist_typical_three (α : ℂ) (hα : α ∈ typicalColours 3) :
    twist (typical 3 α hα) = qPow 3 ((α ^ 2 - (3 - 1) ^ 2) / 2) • 1 := by
  rw [twist, theta_typical_three, inverse_smul_one _ (qPow_ne_zero _ _), ← qPow_neg]
  congr 2; ring

/-- The twist on the highest weight vector of the typical module `V_α`, for every `r ≥ 2`:
`θ_{V_α} v₀ = q^{(α²−(r−1)²)/2} v₀`, the source's value of the twist of `V_α`. -/
theorem twist_typical_highest (r : ℕ) [r.AtLeastTwo] (α : ℂ) (hα : α ∈ typicalColours r) :
    twist (typical r α hα) (typicalHighest r α hα) =
      qPow r ((α ^ 2 - ((r : ℂ) - 1) ^ 2) / 2) • typicalHighest r α hα := by
  rw [twist_apply_of_rhoE_eq_zero Nat.AtLeastTwo.prop (typical r α hα) (α + r - 1)
    (typicalHighest r α hα) (typicalHighest_mem r α hα) (rhoE_typicalHighest r α hα)]
  congr 2; ring

/-- At `r = 1` only the term `n = 0` stands and `K^{r−1} = 1`: `θ = q^{−H²/2}`. -/
theorem theta_r_one (M : WeightModule.{u} 1) : theta M = qH2 M := by
  refine LinearMap.ext fun v => ?_
  simp [theta, qPow_zero]

/-- At `r = 1` the twist is `q^{H²/2}`: `θ_M v = q^{λ²/2} v` on a weight vector of weight `λ`. -/
theorem twist_r_one (M : WeightModule.{u} 1) (a : ℂ) (v : M)
    (hv : v ∈ (M.ρ (Restricted.gen .H)).eigenspace a) : twist M v = qPow 1 (a ^ 2 / 2) • v := by
  have hu : IsUnit (theta M) := by rw [theta_r_one]; exact BraidingTwistFurtherChecks.isUnit_qH2 M
  have h2 : twist M (theta M v) = v := by
    rw [← Module.End.mul_apply, twist, Ring.inverse_mul_cancel _ hu, Module.End.one_apply]
  rw [theta_r_one, qH2_apply M a v hv, map_smul] at h2
  rw [(eq_inv_smul_iff₀ (qPow_ne_zero 1 _)).mpr h2, ← qPow_neg]
  congr 2; ring

/-- Off the page's domain, at `r = 0`, the sum of `θ` is empty, `θ = 0` is not invertible and the
twist is the stated default `0`. -/
theorem twist_r_zero (M : WeightModule.{u} 0) : twist M = 0 := by
  have h : theta M = 0 := by simp [theta]
  rw [twist, h, Ring.inverse_zero]

end QuantumSl2.WeightModule.BraidingTwistSanity
