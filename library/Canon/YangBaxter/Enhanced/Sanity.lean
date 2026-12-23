import Canon.YangBaxter.Enhanced
import Canon.Lemmas.YangBaxter.ColoredJones
import Canon.Lemmas.YangBaxter.Operators

/-!
# Tests for enhanced Yang–Baxter operators

* The operator of the Jones polynomial on `ℂ²` (`jonesOperator t`, with `q = t⁴`): its
  `R`-matrix, its enhancement, its scalars and its skein relation.
* The operators of the coloured Jones polynomials on `ℂ^N` for every `N`
  (`coloredJonesOperator n s`, with `N = n + 1` and `q = s⁴`): the entries of the `R`-matrix, the
  enhancement, the scalars, the trace of the enhancement, and the case `N = 2`.
* The flip with the identity and the scalars `1`, `1`.
* A diagonal automorphism that is the `R`-matrix of no enhanced Yang–Baxter operator.
* Consequences of each axiom: the inverse of `R` commutes with `μ ⊗ μ`; the traces of
  `R^{±1} (μ ⊗ μ)` are `a^{±1} b Tr μ`; the Yang–Baxter equation on `V ⊗ (V ⊗ V)`; the inverse
  operator `(R⁻¹, μ, a⁻¹, b)`; the scalars allowed by the identity and the enhancements allowed by
  the flip; the scalars are determined by `R` and `μ` up to a common sign; rescaling of `R` and
  change of basis.
-/

namespace YangBaxter

namespace EnhancedSanity

open TensorProduct

/-! ### The operator of the Jones polynomial -/

/-- The `R`-matrix of `jonesOperator t` on the basis `e i ⊗ e j` of `ℂ² ⊗ ℂ²`:
`e₀ ⊗ e₀ ↦ t e₀ ⊗ e₀`, `e₀ ⊗ e₁ ↦ (t - t⁻³) e₀ ⊗ e₁ + t⁻¹ e₁ ⊗ e₀`, `e₁ ⊗ e₀ ↦ t⁻¹ e₀ ⊗ e₁`,
`e₁ ⊗ e₁ ↦ t e₁ ⊗ e₁`. -/
theorem jonesOperator_R_basis (t : ℂˣ) :
    (jonesOperator t).R (Pi.single 0 1 ⊗ₜ[ℂ] Pi.single 0 1) =
        (t : ℂ) • (Pi.single 0 1 ⊗ₜ[ℂ] Pi.single 0 1) ∧
      (jonesOperator t).R (Pi.single 0 1 ⊗ₜ[ℂ] Pi.single 1 1) =
        ((t : ℂ) - (t : ℂ)⁻¹ ^ 3) • (Pi.single 0 1 ⊗ₜ[ℂ] Pi.single 1 1) +
          (t : ℂ)⁻¹ • (Pi.single 1 1 ⊗ₜ[ℂ] Pi.single 0 1) ∧
      (jonesOperator t).R (Pi.single 1 1 ⊗ₜ[ℂ] Pi.single 0 1) =
        (t : ℂ)⁻¹ • (Pi.single 0 1 ⊗ₜ[ℂ] Pi.single 1 1) ∧
      (jonesOperator t).R (Pi.single 1 1 ⊗ₜ[ℂ] Pi.single 1 1) =
        (t : ℂ) • (Pi.single 1 1 ⊗ₜ[ℂ] Pi.single 1 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (jonesR_apply t 0 0).trans (by simp [jonesRFun])
  · exact (jonesR_apply t 0 1).trans (by simp [jonesRFun])
  · exact (jonesR_apply t 1 0).trans (by simp [jonesRFun])
  · exact (jonesR_apply t 1 1).trans (by simp [jonesRFun])

/-- The enhancement of `jonesOperator t` is the diagonal map `e₀ ↦ t⁻² e₀`, `e₁ ↦ t² e₁`. -/
theorem jonesOperator_μ_basis (t : ℂˣ) :
    (jonesOperator t).μ (Pi.single 0 1) = ((t : ℂ)⁻¹ ^ 2) • (Pi.single 0 1 : Fin 2 → ℂ) ∧
      (jonesOperator t).μ (Pi.single 1 1) = ((t : ℂ) ^ 2) • (Pi.single 1 1 : Fin 2 → ℂ) :=
  ⟨jonesMu_apply_zero t, jonesMu_apply_one t⟩

/-- The scalars of `jonesOperator t` are `a = t³` and `b = 1`. -/
theorem jonesOperator_scalars (t : ℂˣ) :
    ((jonesOperator t).a : ℂ) = (t : ℂ) ^ 3 ∧ ((jonesOperator t).b : ℂ) = 1 :=
  ⟨by simp, by simp⟩

/-- **An example**: for every non-zero `t` there is an enhanced Yang–Baxter operator on `ℂ²` with
the `R`-matrix of the Jones polynomial, the diagonal enhancement with the entries `t⁻²` and `t²`,
and the scalars `a = t³` and `b = 1`. -/
theorem exists_jones (t : ℂˣ) :
    ∃ E : EnhancedYangBaxterOperator (Fin 2 → ℂ),
      (E.R (Pi.single 0 1 ⊗ₜ[ℂ] Pi.single 0 1) =
          (t : ℂ) • (Pi.single 0 1 ⊗ₜ[ℂ] Pi.single 0 1) ∧
        E.R (Pi.single 0 1 ⊗ₜ[ℂ] Pi.single 1 1) =
          ((t : ℂ) - (t : ℂ)⁻¹ ^ 3) • (Pi.single 0 1 ⊗ₜ[ℂ] Pi.single 1 1) +
            (t : ℂ)⁻¹ • (Pi.single 1 1 ⊗ₜ[ℂ] Pi.single 0 1) ∧
        E.R (Pi.single 1 1 ⊗ₜ[ℂ] Pi.single 0 1) =
          (t : ℂ)⁻¹ • (Pi.single 0 1 ⊗ₜ[ℂ] Pi.single 1 1) ∧
        E.R (Pi.single 1 1 ⊗ₜ[ℂ] Pi.single 1 1) =
          (t : ℂ) • (Pi.single 1 1 ⊗ₜ[ℂ] Pi.single 1 1)) ∧
      (E.μ (Pi.single 0 1) = ((t : ℂ)⁻¹ ^ 2) • (Pi.single 0 1 : Fin 2 → ℂ) ∧
        E.μ (Pi.single 1 1) = ((t : ℂ) ^ 2) • (Pi.single 1 1 : Fin 2 → ℂ)) ∧
      (E.a : ℂ) = (t : ℂ) ^ 3 ∧ (E.b : ℂ) = 1 :=
  ⟨jonesOperator t, jonesOperator_R_basis t, jonesOperator_μ_basis t, jonesOperator_scalars t⟩

/-- The trace of the enhancement of `jonesOperator t` is `t² + t⁻²`. -/
theorem jonesOperator_trace_μ (t : ℂˣ) :
    LinearMap.trace ℂ (Fin 2 → ℂ) (jonesOperator t).μ.toLinearMap = (t : ℂ) ^ 2 + (t : ℂ)⁻¹ ^ 2 :=
  trace_jonesMu t

/-- The skein relation of the `R`-matrix of `jonesOperator t`:
`t R - t⁻¹ R⁻¹ = (t² - t⁻²) id`. -/
theorem jonesOperator_skein (t : ℂˣ) :
    (t : ℂ) • (jonesOperator t).R.toLinearMap - (t : ℂ)⁻¹ • (jonesOperator t).R.symm.toLinearMap =
      ((t : ℂ) ^ 2 - (t : ℂ)⁻¹ ^ 2) • LinearMap.id := by
  have ht : (t : ℂ) ≠ 0 := t.ne_zero
  apply planeSqBasis.ext
  rintro ⟨i, j⟩
  rw [planeSqBasis_apply]
  fin_cases i <;> fin_cases j <;>
    simp [jonesR_apply, jonesR_symm_apply, jonesRFun, jonesRInvFun, smul_smul, ht] <;>
    match_scalars <;> first | ring1 | (field_simp; ring1) | field_simp

/-! ### The flip -/

/-! ### The operators of the coloured Jones polynomials -/

/-- In every dimension `N = n + 1` and for `q = s⁴` with `q ^ j ≠ 1` for `1 ≤ j ≤ N - 1`, the
`R`-matrix of `coloredJonesOperator n s` sends `e_k ⊗ e_l` to `∑ R^{ij}_{kl} e_i ⊗ e_j`, where
`R^{ij}_{kl}` is the sum over `0 ≤ m ≤ min (N - 1 - i) j` of
`δ_{l, i + m} δ_{k, j - m} {l}! {N - 1 - k}! / ({i}! {m}! {N - 1 - j}!) *
  q ^ ((i - (N - 1) / 2) (j - (N - 1) / 2) - m (i - j) / 2 - m (m + 1) / 4)`,
with `{t} = q ^ (t / 2) - q ^ (-t / 2) = s ^ (2 t) - s ^ (-2 t)` and `{x}! = {1} {2} ⋯ {x}`; the
power of `q` is the power of `s` with four times the exponent. -/
theorem coloredJonesOperator_R_basis (n : ℕ) (s : ℂˣ)
    (hs : ∀ j : ℕ, 1 ≤ j → j ≤ n → (s : ℂ) ^ (4 * j) ≠ 1) (k l : Fin (n + 1)) :
    (coloredJonesOperator n s hs).R (Pi.single k 1 ⊗ₜ[ℂ] Pi.single l 1) =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        (∑ m ∈ Finset.range (min (n - (i : ℕ)) (j : ℕ) + 1),
          if (l : ℕ) = (i : ℕ) + m ∧ (k : ℕ) + m = (j : ℕ) then
            (∏ t ∈ Finset.range (l : ℕ), ((s : ℂ) ^ (2 * (t + 1)) - ((s : ℂ) ^ (2 * (t + 1)))⁻¹)) *
                (∏ t ∈ Finset.range (n - (k : ℕ)),
                  ((s : ℂ) ^ (2 * (t + 1)) - ((s : ℂ) ^ (2 * (t + 1)))⁻¹)) /
              ((∏ t ∈ Finset.range (i : ℕ),
                    ((s : ℂ) ^ (2 * (t + 1)) - ((s : ℂ) ^ (2 * (t + 1)))⁻¹)) *
                  (∏ t ∈ Finset.range m, ((s : ℂ) ^ (2 * (t + 1)) - ((s : ℂ) ^ (2 * (t + 1)))⁻¹)) *
                (∏ t ∈ Finset.range (n - (j : ℕ)),
                  ((s : ℂ) ^ (2 * (t + 1)) - ((s : ℂ) ^ (2 * (t + 1)))⁻¹))) *
              (s : ℂ) ^ ((2 * ((i : ℕ) : ℤ) - n) * (2 * ((j : ℕ) : ℤ) - n) -
                2 * (m : ℤ) * (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) - (m : ℤ) * ((m : ℤ) + 1))
          else 0) • (Pi.single i 1 ⊗ₜ[ℂ] Pi.single j 1) :=
  coloredJonesOperator_R_tmul n s hs k l

/-- The enhancement of `coloredJonesOperator n s` is diagonal:
`μ e_x = q ^ ((2 x - N + 1) / 2) e_x = s ^ (2 (2 x - n)) e_x`. -/
theorem coloredJonesOperator_μ_basis (n : ℕ) (s : ℂˣ)
    (hs : ∀ j : ℕ, 1 ≤ j → j ≤ n → (s : ℂ) ^ (4 * j) ≠ 1) (x : Fin (n + 1)) :
    (coloredJonesOperator n s hs).μ (Pi.single x 1) =
      (s : ℂ) ^ (2 * (2 * ((x : ℕ) : ℤ) - n)) • (Pi.single x 1 : Fin (n + 1) → ℂ) :=
  coloredJonesOperator_μ_single n s hs x

/-- The scalars of `coloredJonesOperator n s` are `a = q ^ ((N² - 1) / 4) = s ^ (N² - 1)` and
`b = 1`. -/
theorem coloredJonesOperator_scalars (n : ℕ) (s : ℂˣ)
    (hs : ∀ j : ℕ, 1 ≤ j → j ≤ n → (s : ℂ) ^ (4 * j) ≠ 1) :
    ((coloredJonesOperator n s hs).a : ℂ) = (s : ℂ) ^ ((n + 1) ^ 2 - 1) ∧
      ((coloredJonesOperator n s hs).b : ℂ) = 1 := by
  rw [coloredJonesOperator_a, coloredJonesOperator_b]
  exact ⟨Units.val_pow_eq_pow_val _ _, Units.val_one⟩

/-- The trace of the enhancement of `coloredJonesOperator n s` is
`∑ x, q ^ ((2 x - N + 1) / 2) = {N} / {1}`: its product with `{1} = s² - s⁻²` is
`{N} = s ^ (2 N) - s ^ (-2 N)`. -/
theorem coloredJonesOperator_trace_μ_eq (n : ℕ) (s : ℂˣ)
    (hs : ∀ j : ℕ, 1 ≤ j → j ≤ n → (s : ℂ) ^ (4 * j) ≠ 1) :
    LinearMap.trace ℂ (Fin (n + 1) → ℂ) (coloredJonesOperator n s hs).μ.toLinearMap =
        ∑ x : Fin (n + 1), (s : ℂ) ^ (2 * (2 * ((x : ℕ) : ℤ) - n)) ∧
      LinearMap.trace ℂ (Fin (n + 1) → ℂ) (coloredJonesOperator n s hs).μ.toLinearMap *
          ((s : ℂ) ^ 2 - ((s : ℂ) ^ 2)⁻¹) =
        (s : ℂ) ^ (2 * (n + 1)) - ((s : ℂ) ^ (2 * (n + 1)))⁻¹ :=
  ⟨coloredJonesOperator_trace_μ n s hs, coloredJonesOperator_trace_μ_mul n s hs⟩

/-- In dimension `2` the operator `coloredJonesOperator 1 t` is the operator `jonesOperator t`
of the Jones polynomial. -/
theorem coloredJonesOperator_one_eq (t : ℂˣ)
    (ht : ∀ j : ℕ, 1 ≤ j → j ≤ 1 → (t : ℂ) ^ (4 * j) ≠ 1) :
    coloredJonesOperator 1 t ht = jonesOperator t :=
  coloredJonesOperator_one t ht

section

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- `flipOperator V` is the flip `x ⊗ y ↦ y ⊗ x` with the identity of `V` and the scalars
`a = b = 1`. -/
theorem flipOperator_values (x y : V) :
    (flipOperator V).R (x ⊗ₜ[ℂ] y) = y ⊗ₜ[ℂ] x ∧ (flipOperator V).μ x = x ∧
      ((flipOperator V).a : ℂ) = 1 ∧ ((flipOperator V).b : ℂ) = 1 :=
  ⟨rfl, rfl, by simp, by simp⟩

/-- If the `R`-matrix of an enhanced Yang–Baxter operator is the flip, its enhancement is the
scalar `a b`: the partial trace of `flip ∘ (id ⊗ μ)` is `μ`. -/
theorem μ_eq_smul_of_R_eq_comm (E : EnhancedYangBaxterOperator V)
    (h : E.R = TensorProduct.comm ℂ V V) :
    E.μ.toLinearMap = ((E.a : ℂ) * (E.b : ℂ)) • LinearMap.id := by
  have h1 := E.trace_R
  have h2 : E.R.toLinearMap ∘ₗ LinearMap.lTensor V E.μ.toLinearMap =
      LinearMap.rTensor V E.μ.toLinearMap * (TensorProduct.comm ℂ V V).toLinearMap := by
    rw [h]
    ext x y
    simp
  rw [h2, partialTraceRight_rTensor_mul, partialTraceRight_comm, Module.End.mul_eq_comp,
    LinearMap.comp_id] at h1
  exact h1

/-! ### Consequences of the axioms -/

/-- The inverse of the `R`-matrix commutes with `μ ⊗ μ`. -/
theorem R_symm_comm (E : EnhancedYangBaxterOperator V) :
    E.R.symm.toLinearMap ∘ₗ TensorProduct.map E.μ.toLinearMap E.μ.toLinearMap =
      TensorProduct.map E.μ.toLinearMap E.μ.toLinearMap ∘ₗ E.R.symm.toLinearMap := by
  ext x y
  apply E.R.injective
  have h := congrArg (fun f : Module.End ℂ (V ⊗[ℂ] V) => f (E.R.symm (x ⊗ₜ[ℂ] y))) E.comm
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h
  simp [h]

/-- The trace of `R ∘ (μ ⊗ μ)` on `V ⊗ V` is `a b Tr μ`. -/
theorem trace_R_comp_map (E : EnhancedYangBaxterOperator V) :
    LinearMap.trace ℂ (V ⊗[ℂ] V)
        (E.R.toLinearMap ∘ₗ TensorProduct.map E.μ.toLinearMap E.μ.toLinearMap) =
      (E.a : ℂ) * (E.b : ℂ) * LinearMap.trace ℂ V E.μ.toLinearMap := by
  have h : E.R.toLinearMap ∘ₗ TensorProduct.map E.μ.toLinearMap E.μ.toLinearMap =
      (E.R.toLinearMap ∘ₗ LinearMap.lTensor V E.μ.toLinearMap) *
        LinearMap.rTensor V E.μ.toLinearMap := by
    ext x y
    simp
  rw [h, ← trace_partialTraceRight, partialTraceRight_mul_rTensor, E.trace_R, smul_mul_assoc,
    map_smul, Module.End.mul_eq_comp, LinearMap.id_comp, smul_eq_mul]

/-- The trace of `R⁻¹ ∘ (μ ⊗ μ)` on `V ⊗ V` is `a⁻¹ b Tr μ`. -/
theorem trace_R_symm_comp_map (E : EnhancedYangBaxterOperator V) :
    LinearMap.trace ℂ (V ⊗[ℂ] V)
        (E.R.symm.toLinearMap ∘ₗ TensorProduct.map E.μ.toLinearMap E.μ.toLinearMap) =
      (E.a : ℂ)⁻¹ * (E.b : ℂ) * LinearMap.trace ℂ V E.μ.toLinearMap := by
  have h : E.R.symm.toLinearMap ∘ₗ TensorProduct.map E.μ.toLinearMap E.μ.toLinearMap =
      (E.R.symm.toLinearMap ∘ₗ LinearMap.lTensor V E.μ.toLinearMap) *
        LinearMap.rTensor V E.μ.toLinearMap := by
    ext x y
    simp
  rw [h, ← trace_partialTraceRight, partialTraceRight_mul_rTensor, E.trace_R_symm,
    smul_mul_assoc, map_smul, Module.End.mul_eq_comp, LinearMap.id_comp, smul_eq_mul]

/-- The Yang–Baxter equation read on `V ⊗ (V ⊗ V)`: with `R₂₃ = id ⊗ R` and `R₁₂` the operator
`R ⊗ id` of `(V ⊗ V) ⊗ V` carried over by the associativity isomorphism,
`R₂₃ R₁₂ R₂₃ = R₁₂ R₂₃ R₁₂`. The bracketing chosen in the definition does not matter. -/
theorem yang_baxter_assoc (E : EnhancedYangBaxterOperator V) :
    LinearMap.lTensor V E.R.toLinearMap ∘ₗ
        ((TensorProduct.assoc ℂ V V V).toLinearMap ∘ₗ LinearMap.rTensor V E.R.toLinearMap ∘ₗ
          (TensorProduct.assoc ℂ V V V).symm.toLinearMap) ∘ₗ
          LinearMap.lTensor V E.R.toLinearMap =
      ((TensorProduct.assoc ℂ V V V).toLinearMap ∘ₗ LinearMap.rTensor V E.R.toLinearMap ∘ₗ
          (TensorProduct.assoc ℂ V V V).symm.toLinearMap) ∘ₗ
        LinearMap.lTensor V E.R.toLinearMap ∘ₗ
          ((TensorProduct.assoc ℂ V V V).toLinearMap ∘ₗ LinearMap.rTensor V E.R.toLinearMap ∘ₗ
            (TensorProduct.assoc ℂ V V V).symm.toLinearMap) := by
  apply LinearMap.ext
  intro x
  have h := congrArg (fun f : Module.End ℂ ((V ⊗[ℂ] V) ⊗[ℂ] V) =>
    TensorProduct.assoc ℂ V V V (f ((TensorProduct.assoc ℂ V V V).symm x))) E.yang_baxter
  simp only [lTensorAssoc, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply] at h
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  exact h.symm

/-- If the `R`-matrix and the enhancement of an enhanced Yang–Baxter operator on a non-zero space
are identities, then `a = ± 1` and `b = a dim V`: the two partial traces fix the scalars. -/
theorem scalars_of_refl [Nontrivial V] (E : EnhancedYangBaxterOperator V)
    (hR : E.R = LinearEquiv.refl ℂ (V ⊗[ℂ] V)) (hμ : E.μ = LinearEquiv.refl ℂ V) :
    (E.a : ℂ) ^ 2 = 1 ∧ (E.b : ℂ) = (E.a : ℂ) * (Module.finrank ℂ V : ℂ) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  have ha : (E.a : ℂ) ≠ 0 := E.a.ne_zero
  have hb : (E.b : ℂ) ≠ 0 := E.b.ne_zero
  have h1 := E.trace_R
  have h2 := E.trace_R_symm
  rw [hR, hμ, refl_partialTrace] at h1
  rw [hR, hμ, LinearEquiv.refl_symm, refl_partialTrace] at h2
  have e1 : (Module.finrank ℂ V : ℂ) = (E.a : ℂ) * (E.b : ℂ) :=
    smul_left_injective ℂ hx (congrArg (fun f : Module.End ℂ V => f x) h1)
  have e2 : (Module.finrank ℂ V : ℂ) = (E.a : ℂ)⁻¹ * (E.b : ℂ) :=
    smul_left_injective ℂ hx (congrArg (fun f : Module.End ℂ V => f x) h2)
  have h3 : (E.a : ℂ) = (E.a : ℂ)⁻¹ := mul_right_cancel₀ hb (e1.symm.trans e2)
  have h4 : (E.a : ℂ) ^ 2 = 1 := by
    rw [pow_two]
    nth_rewrite 2 [h3]
    exact mul_inv_cancel₀ ha
  refine ⟨h4, ?_⟩
  rw [e1, ← mul_assoc, ← pow_two, h4, one_mul]

/-- On a non-zero space the scalars of an enhanced Yang–Baxter operator are determined by `R` and
`μ` up to a common sign: two enhanced Yang–Baxter operators with the same `R`-matrix and the same
enhancement have scalars `(a', b') = (a, b)` or `(a', b') = (-a, -b)`. -/
theorem scalars_eq_or_eq_neg [Nontrivial V] (E E' : EnhancedYangBaxterOperator V)
    (hR : E'.R = E.R) (hμ : E'.μ = E.μ) :
    ((E'.a : ℂ) = E.a ∧ (E'.b : ℂ) = E.b) ∨ ((E'.a : ℂ) = -E.a ∧ (E'.b : ℂ) = -E.b) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  have ha : (E.a : ℂ) ≠ 0 := E.a.ne_zero
  have ha' : (E'.a : ℂ) ≠ 0 := E'.a.ne_zero
  have hb : (E.b : ℂ) ≠ 0 := E.b.ne_zero
  have h1 := E'.trace_R
  have h2 := E'.trace_R_symm
  rw [hR, hμ, E.trace_R] at h1
  rw [hR, hμ, E.trace_R_symm] at h2
  have e1 : (E.a : ℂ) * (E.b : ℂ) = (E'.a : ℂ) * (E'.b : ℂ) :=
    smul_left_injective ℂ hx (congrArg (fun f : Module.End ℂ V => f x) h1)
  have e2 : (E.a : ℂ)⁻¹ * (E.b : ℂ) = (E'.a : ℂ)⁻¹ * (E'.b : ℂ) :=
    smul_left_injective ℂ hx (congrArg (fun f : Module.End ℂ V => f x) h2)
  have h3 : (E'.b : ℂ) ^ 2 = (E.b : ℂ) ^ 2 := by
    calc (E'.b : ℂ) ^ 2 = ((E'.a : ℂ) * (E'.b : ℂ)) * ((E'.a : ℂ)⁻¹ * (E'.b : ℂ)) := by
          field_simp
      _ = ((E.a : ℂ) * (E.b : ℂ)) * ((E.a : ℂ)⁻¹ * (E.b : ℂ)) := by rw [e1, e2]
      _ = (E.b : ℂ) ^ 2 := by field_simp
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h3 with h | h
  · refine Or.inl ⟨?_, h⟩
    rw [h] at e1
    exact (mul_right_cancel₀ hb e1).symm
  · refine Or.inr ⟨?_, h⟩
    rw [h, mul_neg, ← neg_mul] at e1
    exact (neg_eq_iff_eq_neg.mpr (mul_right_cancel₀ hb e1)).symm

/-- The inverse of an enhanced Yang–Baxter operator: `(R⁻¹, μ, a⁻¹, b)` is again an enhanced
Yang–Baxter operator. -/
theorem exists_inverse (E : EnhancedYangBaxterOperator V) :
    ∃ E' : EnhancedYangBaxterOperator V,
      E'.R = E.R.symm ∧ E'.μ = E.μ ∧ E'.a = E.a⁻¹ ∧ E'.b = E.b := by
  have hl : ∀ X Y : Module.End ℂ (V ⊗[ℂ] V),
      lTensorAssoc ℂ V X * lTensorAssoc ℂ V Y = lTensorAssoc ℂ V (X * Y) := by
    intro X Y
    ext x y z
    simp [lTensorAssoc]
  have hA : LinearMap.rTensor V E.R.toLinearMap * LinearMap.rTensor V E.R.symm.toLinearMap = 1 := by
    rw [Module.End.mul_eq_comp, ← LinearMap.rTensor_comp]
    simp [Module.End.one_eq_id]
  have hA' : LinearMap.rTensor V E.R.symm.toLinearMap * LinearMap.rTensor V E.R.toLinearMap =
      1 := by
    rw [Module.End.mul_eq_comp, ← LinearMap.rTensor_comp]
    simp [Module.End.one_eq_id]
  have hB : lTensorAssoc ℂ V E.R.toLinearMap * lTensorAssoc ℂ V E.R.symm.toLinearMap = 1 := by
    rw [hl, Module.End.mul_eq_comp]
    simp [lTensorAssoc_id, Module.End.one_eq_id]
  have hB' : lTensorAssoc ℂ V E.R.symm.toLinearMap * lTensorAssoc ℂ V E.R.toLinearMap = 1 := by
    rw [hl, Module.End.mul_eq_comp]
    simp [lTensorAssoc_id, Module.End.one_eq_id]
  have hyb : (Units.mk _ _ hA hA' * Units.mk _ _ hB hB' * Units.mk _ _ hA hA')⁻¹ =
      (Units.mk _ _ hB hB' * Units.mk _ _ hA hA' * Units.mk _ _ hB hB')⁻¹ :=
    congrArg _ (Units.ext E.yang_baxter)
  rw [mul_inv_rev, mul_inv_rev, mul_inv_rev, mul_inv_rev, ← mul_assoc, ← mul_assoc] at hyb
  refine ⟨{ R := E.R.symm, μ := E.μ, a := E.a⁻¹, b := E.b,
            yang_baxter := congrArg Units.val hyb,
            comm := R_symm_comm E,
            trace_R := ?_, trace_R_symm := ?_ }, rfl, rfl, rfl, rfl⟩
  · simpa using E.trace_R_symm
  · simpa using E.trace_R

/-- Rescaling: for an enhanced Yang–Baxter operator `(R, μ, a, b)` and a non-zero scalar `c`,
the quadruple `(c R, μ, c a, b)` is an enhanced Yang–Baxter operator. -/
theorem exists_smul (E : EnhancedYangBaxterOperator V) (c : ℂˣ) :
    ∃ E' : EnhancedYangBaxterOperator V,
      E'.R.toLinearMap = (c : ℂ) • E.R.toLinearMap ∧ E'.μ = E.μ ∧ E'.a = c * E.a ∧ E'.b = E.b :=
  ⟨E.scale c, E.scale_R_toLinearMap c, rfl, rfl, rfl⟩

/-- Change of basis: for an enhanced Yang–Baxter operator `(R, μ, a, b)` and an automorphism `D`
of `V`, the quadruple `((D ⊗ D) R (D ⊗ D)⁻¹, D μ D⁻¹, a, b)` is an enhanced Yang–Baxter
operator. -/
theorem exists_conj (E : EnhancedYangBaxterOperator V) (D : V ≃ₗ[ℂ] V) :
    ∃ E' : EnhancedYangBaxterOperator V,
      (∀ x y : V, E'.R (D x ⊗ₜ[ℂ] D y) =
        TensorProduct.map D.toLinearMap D.toLinearMap (E.R (x ⊗ₜ[ℂ] y))) ∧
      (∀ x : V, E'.μ (D x) = D (E.μ x)) ∧ E'.a = E.a ∧ E'.b = E.b := by
  refine ⟨E.conj D, fun x y => ?_, fun x => ?_, rfl, rfl⟩
  · rw [EnhancedYangBaxterOperator.conj_R_apply, TensorProduct.congr_symm_tmul,
      LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    rfl
  · rw [EnhancedYangBaxterOperator.conj_μ_apply, LinearEquiv.symm_apply_apply]

end

/-! ### A non-example -/

/-- The diagonal automorphism of `ℂ² ⊗ ℂ²` with eigenvalue `1` on `e₀ ⊗ e₀`, `e₁ ⊗ e₁` and `4` on
`e₀ ⊗ e₁`, `e₁ ⊗ e₀` is not the `R`-matrix of an enhanced Yang–Baxter operator, whatever the
enhancement and the scalars: it fails the Yang–Baxter equation. -/
theorem not_R_eq_diagonal :
    ¬ ∃ E : EnhancedYangBaxterOperator (Fin 2 → ℂ), ∀ i j : Fin 2,
      E.R (Pi.single i 1 ⊗ₜ[ℂ] Pi.single j 1) =
        (if i = j then (1 : ℂ) else 4) • (Pi.single i 1 ⊗ₜ[ℂ] Pi.single j 1) := by
  rintro ⟨E, h⟩
  have hR : E.R = skewR := by
    apply LinearEquiv.toLinearMap_injective
    apply planeSqBasis.ext
    rintro ⟨i, j⟩
    rw [planeSqBasis_apply]
    exact (h i j).trans (skewR_apply i j).symm
  exact skewR_not_yang_baxter (hR ▸ E.yang_baxter)

end EnhancedSanity

end YangBaxter
