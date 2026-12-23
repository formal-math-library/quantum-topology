import Canon.YangBaxter.Invariant
import Canon.Lemmas.YangBaxter.ColoredJones
import Canon.Lemmas.YangBaxter.Operators
import Canon.Lemmas.YangBaxter.Skein
import Canon.Lemmas.YangBaxter.Values

/-!
# Tests for the braid invariant of an enhanced Yang–Baxter operator

* Values for every operator: the trivial braid on `n` strands, the generator of the braid group
  on two strands and its inverse.
* The ordinary trace is the iterated partial trace of the source: one step for any number of
  strands, and the cases of two and three strands.
* Invariance under conjugation, under both stabilisations and under Markov equivalence;
  independence of the normalisation of the `R`-matrix and of the basis.
* A quadratic relation for the `R`-matrix gives a skein relation for the invariant.
* Cutting the first strand: the invariant is the trace of `μ` composed with the operator of the
  `(1, 1)`-tangle; when this operator is a scalar and `Tr μ = 0`, the invariant vanishes.
* The operator of the Jones polynomial: the unknot, the Hopf link and the trefoil, and the skein
  relation of the Jones polynomial; the flip and the identity operator.
* The operators of the coloured Jones polynomials in every dimension `N`: the unknot has the
  invariant `{N} / {1}`; the invariant of a braid is the value of the coloured Jones polynomial
  of the state sum `ColoredJones.unnormalized`, it is `{N} / {1}` times the normalised
  polynomial, and it vanishes on every braid when `q` is a primitive `N`-th root of unity.
-/

namespace YangBaxter

namespace InvariantSanity

open TensorProduct

section

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-! ### Values for every operator -/

/-- The trivial braid on `n` strands, whose closure is the unlink with `n` components, has the
invariant `(b⁻¹ Tr μ)ⁿ`. -/
theorem invariant_one_eq (E : EnhancedYangBaxterOperator V) (n : ℕ) :
    E.invariant (1 : Braid.BraidGroup n) =
      ((E.b : ℂ)⁻¹ * LinearMap.trace ℂ V E.μ.toLinearMap) ^ n :=
  E.invariant_one n

/-- The generator of the braid group on two strands, whose closure is an unknot, has the same
invariant `b⁻¹ Tr μ` as the trivial braid on one strand. -/
theorem invariant_σ_two (E : EnhancedYangBaxterOperator V) :
    E.invariant (Braid.BraidGroup.σ (n := 2) 0) =
      (E.b : ℂ)⁻¹ * LinearMap.trace ℂ V E.μ.toLinearMap := by
  have h := E.invariant_two_σ_pow 1
  rw [pow_one, pow_one] at h
  have h2 : E.R.toLinearMap ∘ₗ TensorProduct.map E.μ.toLinearMap E.μ.toLinearMap =
      (E.R.toLinearMap ∘ₗ LinearMap.lTensor V E.μ.toLinearMap) *
        LinearMap.rTensor V E.μ.toLinearMap := by
    ext x y
    simp
  rw [h, h2, ← trace_partialTraceRight, partialTraceRight_mul_rTensor, E.trace_R, smul_mul_assoc,
    map_smul, Module.End.mul_eq_comp, LinearMap.id_comp, smul_eq_mul]
  have ha : (E.a : ℂ) ≠ 0 := E.a.ne_zero
  have hb : (E.b : ℂ) ≠ 0 := E.b.ne_zero
  rw [Nat.cast_one, zpow_neg_one, zpow_neg, zpow_ofNat]
  field_simp

/-- The inverse of the generator of the braid group on two strands also has the invariant
`b⁻¹ Tr μ`. -/
theorem invariant_σ_inv_two (E : EnhancedYangBaxterOperator V) :
    E.invariant (Braid.BraidGroup.σ (n := 2) 0)⁻¹ =
      (E.b : ℂ)⁻¹ * LinearMap.trace ℂ V E.μ.toLinearMap := by
  have h := E.invariant_two_σ_inv_pow 1
  rw [pow_one, pow_one] at h
  have h2 : E.R.symm.toLinearMap ∘ₗ TensorProduct.map E.μ.toLinearMap E.μ.toLinearMap =
      (E.R.symm.toLinearMap ∘ₗ LinearMap.lTensor V E.μ.toLinearMap) *
        LinearMap.rTensor V E.μ.toLinearMap := by
    ext x y
    simp
  rw [h, h2, ← trace_partialTraceRight, partialTraceRight_mul_rTensor, E.trace_R_symm,
    smul_mul_assoc, map_smul, Module.End.mul_eq_comp, LinearMap.id_comp, smul_eq_mul]
  have ha : (E.a : ℂ) ≠ 0 := E.a.ne_zero
  have hb : (E.b : ℂ) ≠ 0 := E.b.ne_zero
  rw [Nat.cast_one, zpow_one, zpow_neg, zpow_ofNat]
  field_simp

/-! ### The ordinary trace and the iterated partial trace -/

/-- One step of the iterated partial trace: in the definition of the invariant of a braid on
`n + 1` strands, the trace on `V^{⊗ (n + 1)}` is the trace on `V^{⊗ n}` of the partial trace over
the last factor, for any identification `φ` of `V^{⊗ n} ⊗ V` with `V^{⊗ (n + 1)}`. -/
theorem invariant_eq_trace_partialTraceRight (E : EnhancedYangBaxterOperator V) (n : ℕ)
    (β : Braid.BraidGroup (n + 1)) (φ : (⨂[ℂ]^n V) ⊗[ℂ] V ≃ₗ[ℂ] ⨂[ℂ]^(n + 1) V) :
    E.invariant β =
      (E.a : ℂ) ^ (-Multiplicative.toAdd (Braid.BraidGroup.exponentSum (n + 1) β)) *
        (E.b : ℂ) ^ (-((n + 1 : ℕ) : ℤ)) *
        LinearMap.trace ℂ (⨂[ℂ]^n V) (partialTraceRight ℂ (⨂[ℂ]^n V) V
          (φ.symm.conj ((E.braidRep (n + 1) β).val ∘ₗ
            PiTensorProduct.map fun _ : Fin (n + 1) => E.μ.toLinearMap))) := by
  rw [trace_partialTraceRight, LinearMap.trace_conj']
  rfl

/-- On two strands the invariant is `a^{-w} b^{-2} Tr₁ (Tr₂ (Φ (β) ∘ μ^{⊗ 2}))`, where `Tr₂` is
the partial trace, `Tr₁` the trace on `V`, and `φ` any identification of `V ⊗ V` with
`V^{⊗ 2}`. -/
theorem invariant_two_eq_trace_partialTraceRight (E : EnhancedYangBaxterOperator V)
    (β : Braid.BraidGroup 2) (φ : V ⊗[ℂ] V ≃ₗ[ℂ] ⨂[ℂ]^2 V) :
    E.invariant β =
      (E.a : ℂ) ^ (-Multiplicative.toAdd (Braid.BraidGroup.exponentSum 2 β)) *
        (E.b : ℂ) ^ (-(2 : ℤ)) *
        LinearMap.trace ℂ V (partialTraceRight ℂ V V
          (φ.symm.conj ((E.braidRep 2 β).val ∘ₗ
            PiTensorProduct.map fun _ : Fin 2 => E.μ.toLinearMap))) := by
  rw [trace_partialTraceRight, LinearMap.trace_conj']
  rfl

/-- The invariant of the three-strand braid `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹`, whose exponent sum is `0`, is
`b⁻³ Tr₁ (Tr₂ (Tr₃ ((R ⊗ id) (id ⊗ R⁻¹) (R ⊗ id) (id ⊗ R⁻¹) (μ ⊗ μ ⊗ μ))))`, with the partial
traces over the third and then the second factor of `(V ⊗ V) ⊗ V`; the exponent of `b` is
`-n = -3`, the number of strands, as in the definition of the invariant. -/
theorem invariant_figureEight (E : EnhancedYangBaxterOperator V) :
    E.invariant (Braid.BraidGroup.σ (n := 3) 0 * (Braid.BraidGroup.σ (n := 3) 1)⁻¹ *
        Braid.BraidGroup.σ (n := 3) 0 * (Braid.BraidGroup.σ (n := 3) 1)⁻¹) =
      (E.b : ℂ) ^ (-(3 : ℤ)) *
        LinearMap.trace ℂ V (partialTraceRight ℂ V V (partialTraceRight ℂ (V ⊗[ℂ] V) V
          ((LinearMap.rTensor V E.R.toLinearMap ∘ₗ
            (TensorProduct.assoc ℂ V V V).symm.conj (LinearMap.lTensor V E.R.symm.toLinearMap) ∘ₗ
            LinearMap.rTensor V E.R.toLinearMap ∘ₗ
            (TensorProduct.assoc ℂ V V V).symm.conj (LinearMap.lTensor V E.R.symm.toLinearMap)) ∘ₗ
            TensorProduct.map (TensorProduct.map E.μ.toLinearMap E.μ.toLinearMap)
              E.μ.toLinearMap))) := by
  rw [trace_partialTraceRight, trace_partialTraceRight, E.invariant_three_figureEight]
  rfl

/-! ### Invariance -/

/-- The invariant does not change under conjugation. -/
theorem invariant_conj_eq (E : EnhancedYangBaxterOperator V) {n : ℕ}
    (α γ : Braid.BraidGroup n) : E.invariant (α⁻¹ * γ * α) = E.invariant γ :=
  E.invariant_conj α γ

/-- The invariant does not change under a positive stabilisation: adding a strand and the last
generator. -/
theorem invariant_stabilise_eq (E : EnhancedYangBaxterOperator V) (n : ℕ)
    (γ : Braid.BraidGroup n) (i : Fin n) (hi : i.val + 1 = n) :
    E.invariant (Braid.BraidGroup.inclSucc n γ * Braid.BraidGroup.σ (n := n + 1) i) =
      E.invariant γ :=
  E.invariant_stabilise n γ i hi

/-- The invariant does not change under a negative stabilisation: adding a strand and the
inverse of the last generator. -/
theorem invariant_stabilise_inv_eq (E : EnhancedYangBaxterOperator V) (n : ℕ)
    (γ : Braid.BraidGroup n) (i : Fin n) (hi : i.val + 1 = n) :
    E.invariant (Braid.BraidGroup.inclSucc n γ * (Braid.BraidGroup.σ (n := n + 1) i)⁻¹) =
      E.invariant γ :=
  E.invariant_stabilise_inv n γ i hi

/-- Markov equivalent braids have the same invariant. -/
theorem invariant_markovEquiv (E : EnhancedYangBaxterOperator V)
    {x y : Σ n, Braid.BraidGroup n} (h : Braid.MarkovEquiv x y) :
    E.invariant x.2 = E.invariant y.2 :=
  E.invariant_eq_of_markovEquiv h

/-- The invariant does not depend on the normalisation of the `R`-matrix: if `(R, μ, a, b)` and
`(c R, μ, c a, b)` are enhanced Yang–Baxter operators, they give the same number for every
braid. -/
theorem invariant_of_smul (E E' : EnhancedYangBaxterOperator V) (c : ℂˣ)
    (hR : E'.R.toLinearMap = (c : ℂ) • E.R.toLinearMap) (hμ : E'.μ = E.μ)
    (ha : E'.a = c * E.a) (hb : E'.b = E.b) {n : ℕ} (β : Braid.BraidGroup n) :
    E'.invariant β = E.invariant β :=
  E.invariant_of_smul E' c hR hμ ha hb β

/-- The invariant does not depend on the basis in which the operator is written: if
`(R', μ', a, b)` is the transport of `(R, μ, a, b)` along an automorphism `D` of `V`, that is
`R' ∘ (D ⊗ D) = (D ⊗ D) ∘ R` and `μ' ∘ D = D ∘ μ`, the two operators give the same number for
every braid. -/
theorem invariant_of_conj (E E' : EnhancedYangBaxterOperator V) (D : V ≃ₗ[ℂ] V)
    (hR : E'.R.toLinearMap ∘ₗ TensorProduct.map D.toLinearMap D.toLinearMap =
      TensorProduct.map D.toLinearMap D.toLinearMap ∘ₗ E.R.toLinearMap)
    (hμ : E'.μ.toLinearMap ∘ₗ D.toLinearMap = D.toLinearMap ∘ₗ E.μ.toLinearMap)
    (ha : E'.a = E.a) (hb : E'.b = E.b) {n : ℕ} (β : Braid.BraidGroup n) :
    E'.invariant β = E.invariant β := by
  have h : E' = E.conj D := by
    refine EnhancedYangBaxterOperator.ext' ?_ ?_ ha hb
    · refine LinearEquiv.ext fun x => ?_
      obtain ⟨y, rfl⟩ := (TensorProduct.congr D D).surjective x
      rw [EnhancedYangBaxterOperator.conj_R_apply, LinearEquiv.symm_apply_apply]
      exact LinearMap.congr_fun hR y
    · refine LinearEquiv.ext fun x => ?_
      obtain ⟨y, rfl⟩ := D.surjective x
      rw [EnhancedYangBaxterOperator.conj_μ_apply, LinearEquiv.symm_apply_apply]
      exact LinearMap.congr_fun hμ y
  rw [h, EnhancedYangBaxterOperator.conj_invariant]

/-! ### Skein relations -/

/-- If the `R`-matrix satisfies the quadratic relation `x R - y R⁻¹ = z id`, then for braids
`β`, `γ` on `n` strands and every generator `σ i`,
`x a T (β σ_i γ) - y a⁻¹ T (β σ_i⁻¹ γ) = z T (β γ)`. -/
theorem invariant_skein (E : EnhancedYangBaxterOperator V) (x y z : ℂ)
    (hR : x • E.R.toLinearMap - y • E.R.symm.toLinearMap = z • LinearMap.id) {n : ℕ}
    (β γ : Braid.BraidGroup n) (i : Fin (n - 1)) :
    x * (E.a : ℂ) * E.invariant (β * Braid.BraidGroup.σ i * γ) -
        y * (E.a : ℂ)⁻¹ * E.invariant (β * (Braid.BraidGroup.σ i)⁻¹ * γ) =
      z * E.invariant (β * γ) :=
  E.invariant_skein x y z hR β γ i

/-! ### Cutting the first strand -/

/-- The invariant of a braid on `n + 1` strands is the trace of `μ` composed with the operator
on `V` of the `(1, 1)`-tangle obtained by cutting the closure open along the first strand:
`T (β) = a^{-w(β)} b^{-(n + 1)} Tr (μ ∘ Tr_{2, …, n + 1} (Φ (β) ∘ (id ⊗ μ^{⊗ n})))`, where the
partial trace is over the last `n` tensor factors and `φ` is any identification
`V ⊗ V^{⊗ n} ≃ V^{⊗ (n + 1)}` sending `x ⊗ (v₁ ⊗ ⋯ ⊗ v_n)` to `x ⊗ v₁ ⊗ ⋯ ⊗ v_n`. -/
theorem invariant_eq_trace_μ_comp_oneTangle (E : EnhancedYangBaxterOperator V) (n : ℕ)
    (β : Braid.BraidGroup (n + 1)) (φ : V ⊗[ℂ] (⨂[ℂ]^n V) ≃ₗ[ℂ] ⨂[ℂ]^(n + 1) V)
    (hφ : ∀ (x : V) (v : Fin n → V), φ (x ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (Fin.cons (α := fun _ => V) x v)) :
    E.invariant β =
      (E.a : ℂ) ^ (-Multiplicative.toAdd (Braid.BraidGroup.exponentSum (n + 1) β)) *
        (E.b : ℂ) ^ (-((n + 1 : ℕ) : ℤ)) *
        LinearMap.trace ℂ V (E.μ.toLinearMap ∘ₗ partialTraceRight ℂ V (⨂[ℂ]^n V)
          (φ.symm.conj ((E.braidRep (n + 1) β).val ∘ₗ
            PiTensorProduct.map (Function.update (fun _ : Fin (n + 1) => E.μ.toLinearMap) 0
              LinearMap.id)))) :=
  E.invariant_eq_trace_comp_partialTraceRight n β φ hφ

/-- If the operator of the `(1, 1)`-tangle of a braid, normalised by `a^{-w(β)} b^{-(n + 1)}`,
is the scalar `c`, then `T (β) = c Tr μ`. -/
theorem invariant_eq_mul_trace_μ_of_oneTangle_scalar (E : EnhancedYangBaxterOperator V) (n : ℕ)
    (β : Braid.BraidGroup (n + 1)) (φ : V ⊗[ℂ] (⨂[ℂ]^n V) ≃ₗ[ℂ] ⨂[ℂ]^(n + 1) V)
    (hφ : ∀ (x : V) (v : Fin n → V), φ (x ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (Fin.cons (α := fun _ => V) x v)) (c : ℂ)
    (hc : ((E.a : ℂ) ^ (-Multiplicative.toAdd (Braid.BraidGroup.exponentSum (n + 1) β)) *
        (E.b : ℂ) ^ (-((n + 1 : ℕ) : ℤ))) •
      partialTraceRight ℂ V (⨂[ℂ]^n V)
        (φ.symm.conj ((E.braidRep (n + 1) β).val ∘ₗ
          PiTensorProduct.map (Function.update (fun _ : Fin (n + 1) => E.μ.toLinearMap) 0
            LinearMap.id))) = c • LinearMap.id) :
    E.invariant β = c * LinearMap.trace ℂ V E.μ.toLinearMap :=
  E.invariant_eq_mul_trace_of_eq_smul_id n β φ hφ c hc

/-- If `Tr μ = 0`, the invariant vanishes on every braid whose `(1, 1)`-tangle has a scalar
operator, although this scalar need not vanish. -/
theorem invariant_eq_zero_of_oneTangle_scalar (E : EnhancedYangBaxterOperator V)
    (hμ : LinearMap.trace ℂ V E.μ.toLinearMap = 0) (n : ℕ)
    (β : Braid.BraidGroup (n + 1)) (φ : V ⊗[ℂ] (⨂[ℂ]^n V) ≃ₗ[ℂ] ⨂[ℂ]^(n + 1) V)
    (hφ : ∀ (x : V) (v : Fin n → V), φ (x ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (Fin.cons (α := fun _ => V) x v)) (c : ℂ)
    (hc : ((E.a : ℂ) ^ (-Multiplicative.toAdd (Braid.BraidGroup.exponentSum (n + 1) β)) *
        (E.b : ℂ) ^ (-((n + 1 : ℕ) : ℤ))) •
      partialTraceRight ℂ V (⨂[ℂ]^n V)
        (φ.symm.conj ((E.braidRep (n + 1) β).val ∘ₗ
          PiTensorProduct.map (Function.update (fun _ : Fin (n + 1) => E.μ.toLinearMap) 0
            LinearMap.id))) = c • LinearMap.id) :
    E.invariant β = 0 := by
  rw [E.invariant_eq_mul_trace_of_eq_smul_id n β φ hφ c hc, hμ, mul_zero]

/-! ### The flip and the identity -/

/-- For the flip, the generator of the braid group on two strands has the invariant `dim V`. -/
theorem flipOperator_invariant_σ :
    (flipOperator V).invariant (Braid.BraidGroup.σ (n := 2) 0) = (Module.finrank ℂ V : ℂ) := by
  rw [invariant_σ_two]
  simp

/-- For the flip, the square of the generator of the braid group on two strands, whose closure
has two components, has the invariant `(dim V)²`. -/
theorem flipOperator_invariant_σ_sq :
    (flipOperator V).invariant (Braid.BraidGroup.σ (n := 2) 0 ^ 2) =
      (Module.finrank ℂ V : ℂ) ^ 2 := by
  rw [(flipOperator V).invariant_two_σ_pow 2]
  have h : ((flipOperator V).R.toLinearMap ^ 2) ∘ₗ
      TensorProduct.map (flipOperator V).μ.toLinearMap (flipOperator V).μ.toLinearMap =
      LinearMap.id := by
    ext x y
    simp [pow_two]
  rw [h, LinearMap.trace_id, Module.finrank_tensorProduct]
  simp [pow_two]

/-- For the identity operator `(id, id, 1, dim V)` every braid has the invariant `1`. -/
theorem identityOperator_invariant [Nontrivial V] {n : ℕ} (β : Braid.BraidGroup n) :
    (identityOperator V).invariant β = 1 := by
  have h1 : (identityOperator V).braidRep n = 1 :=
    Braid.BraidGroup.hom_ext fun i => Units.ext (by
      rw [EnhancedYangBaxterOperator.braidRep_σ]
      exact map_one (adjacentSite ℂ V n i))
  have hN : (Module.finrank ℂ V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  unfold EnhancedYangBaxterOperator.invariant
  rw [h1]
  simp only [identityOperator, Units.val_one, one_zpow, one_mul, MonoidHom.one_apply,
    Units.val_mk0, LinearEquiv.refl_toLinearMap, Module.End.one_eq_id, LinearMap.id_comp]
  rw [trace_piTensorProduct_map, LinearMap.trace_id, zpow_neg, zpow_natCast,
    inv_mul_cancel₀ (pow_ne_zero n hN)]

end

/-! ### The operator of the Jones polynomial -/

/-- The unknot, as the closure of the braid on one strand, has the invariant `t² + t⁻²`. -/
theorem jonesOperator_invariant_unknot (t : ℂˣ) :
    (jonesOperator t).invariant (1 : Braid.BraidGroup 1) = (t : ℂ) ^ 2 + (t : ℂ)⁻¹ ^ 2 := by
  rw [(jonesOperator t).invariant_one 1, jonesOperator_μ, trace_jonesMu]
  simp

/-- The Hopf link, as the closure of `σ₀²`, has the invariant
`(t² + t⁻²) (t⁻² + t⁻¹⁰)`: with `q = t⁴` the second factor is `q^{-1/2} + q^{-5/2}`. -/
theorem jonesOperator_invariant_hopf (t : ℂˣ) :
    (jonesOperator t).invariant (Braid.BraidGroup.σ (n := 2) 0 ^ 2) =
      ((t : ℂ) ^ 2 + (t : ℂ)⁻¹ ^ 2) * ((t : ℂ)⁻¹ ^ 2 + (t : ℂ)⁻¹ ^ 10) := by
  have ht : (t : ℂ) ≠ 0 := t.ne_zero
  rw [(jonesOperator t).invariant_two_σ_pow 2, jonesOperator_R, jonesOperator_μ,
    trace_jonesR_sq_comp_map]
  simp only [jonesOperator_a, jonesOperator_b, Units.val_pow_eq_pow_val, Units.val_one, one_zpow,
    Nat.cast_ofNat, zpow_neg]
  rw [zpow_ofNat]
  field_simp
  ring

/-- The trefoil, as the closure of `σ₀³`, has the invariant
`(t² + t⁻²) (t⁻⁴ + t⁻¹² - t⁻¹⁶)`: with `q = t⁴` the second factor is the Jones polynomial
`q⁻¹ + q⁻³ - q⁻⁴`. -/
theorem jonesOperator_invariant_trefoil (t : ℂˣ) :
    (jonesOperator t).invariant (Braid.BraidGroup.σ (n := 2) 0 ^ 3) =
      ((t : ℂ) ^ 2 + (t : ℂ)⁻¹ ^ 2) *
        ((t : ℂ)⁻¹ ^ 4 + (t : ℂ)⁻¹ ^ 12 - (t : ℂ)⁻¹ ^ 16) := by
  have ht : (t : ℂ) ≠ 0 := t.ne_zero
  rw [(jonesOperator t).invariant_two_σ_pow 3, jonesOperator_R, jonesOperator_μ,
    trace_jonesR_cube_comp_map]
  simp only [jonesOperator_a, jonesOperator_b, Units.val_pow_eq_pow_val, Units.val_one, one_zpow,
    Nat.cast_ofNat, zpow_neg]
  rw [zpow_ofNat]
  field_simp
  ring

/-- The skein relation of the Jones polynomial, with `q = t⁴`: for braids `β`, `γ` on `n`
strands and every generator `σ i`,
`q T (β σ_i γ) - q⁻¹ T (β σ_i⁻¹ γ) = (q^{1/2} - q^{-1/2}) T (β γ)`. -/
theorem jonesOperator_invariant_skein (t : ℂˣ) {n : ℕ} (β γ : Braid.BraidGroup n)
    (i : Fin (n - 1)) :
    (t : ℂ) ^ 4 * (jonesOperator t).invariant (β * Braid.BraidGroup.σ i * γ) -
        (t : ℂ)⁻¹ ^ 4 * (jonesOperator t).invariant (β * (Braid.BraidGroup.σ i)⁻¹ * γ) =
      ((t : ℂ) ^ 2 - (t : ℂ)⁻¹ ^ 2) * (jonesOperator t).invariant (β * γ) :=
  YangBaxter.jonesOperator_invariant_skein t β γ i

/-! ### The operators of the coloured Jones polynomials -/

/-- For an enhanced Yang–Baxter operator on `ℂ^N`, `N = n + 1`, whose enhancement is
`μ e_x = s ^ (2 (2 x - n)) e_x = q ^ ((2 x - N + 1) / 2) e_x` with `q = s⁴`, and with `b = 1`,
as for the operator of the `N`-dimensional coloured Jones polynomial, the unknot has the
invariant `{N} / {1}`, in the form without division:
`T * (s² - s⁻²) = s ^ (2 N) - s ^ (-2 N)`. -/
theorem invariant_unknot_of_μ_basis (n : ℕ) (s : ℂˣ)
    (E : EnhancedYangBaxterOperator (Fin (n + 1) → ℂ))
    (hμ : ∀ x : Fin (n + 1), E.μ (Pi.single x 1) =
      (s : ℂ) ^ (2 * (2 * ((x : ℕ) : ℤ) - n)) • (Pi.single x 1 : Fin (n + 1) → ℂ))
    (hb : E.b = 1) :
    E.invariant (1 : Braid.BraidGroup 1) * ((s : ℂ) ^ 2 - ((s : ℂ) ^ 2)⁻¹) =
      (s : ℂ) ^ (2 * (n + 1)) - ((s : ℂ) ^ (2 * (n + 1)))⁻¹ := by
  have hs0 : (s : ℂ) ≠ 0 := s.ne_zero
  have htr : LinearMap.trace ℂ (Fin (n + 1) → ℂ) E.μ.toLinearMap =
      ∑ x : Fin (n + 1), (s : ℂ) ^ (2 * (2 * ((x : ℕ) : ℤ) - n)) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin (n + 1)))]
    unfold Matrix.trace
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, LinearEquiv.coe_coe, hμ]
    simp
  rw [E.invariant_one 1, pow_one, hb, Units.val_one, inv_one, one_mul, htr,
    Fin.sum_univ_eq_sum_range (fun x : ℕ => (s : ℂ) ^ (2 * (2 * (x : ℤ) - n))) (n + 1),
    Finset.sum_mul]
  have h : ∀ x : ℕ, (s : ℂ) ^ (2 * (2 * (x : ℤ) - n)) * ((s : ℂ) ^ 2 - ((s : ℂ) ^ 2)⁻¹) =
      (s : ℂ) ^ (4 * ((x + 1 : ℕ) : ℤ) - 2 * n - 2) - (s : ℂ) ^ (4 * (x : ℤ) - 2 * n - 2) := by
    intro x
    rw [mul_sub, ← zpow_natCast (s : ℂ) 2, ← zpow_neg, ← zpow_add₀ hs0, ← zpow_add₀ hs0]
    congr 2 <;> push_cast <;> ring
  rw [Finset.sum_congr rfl fun x _ => h x,
    Finset.sum_range_sub (fun x : ℕ => (s : ℂ) ^ (4 * (x : ℤ) - 2 * n - 2)) (n + 1),
    ← zpow_natCast (s : ℂ) (2 * (n + 1)), ← zpow_neg]
  congr 2 <;> push_cast <;> ring

/-- The operator `coloredJonesOperator n s` of the coloured Jones polynomial of dimension
`N = n + 1`, with `q = s⁴`, gives the unknot the invariant `{N} / {1}`, so that the coloured
Jones polynomial `T * {1} / {N}` of the unknot is `1`; in the form without division:
`T * (s² - s⁻²) = s ^ (2 N) - s ^ (-2 N)`. -/
theorem coloredJonesOperator_invariant_unknot (n : ℕ) (s : ℂˣ)
    (hs : ∀ j : ℕ, 1 ≤ j → j ≤ n → (s : ℂ) ^ (4 * j) ≠ 1) :
    (coloredJonesOperator n s hs).invariant (1 : Braid.BraidGroup 1) *
        ((s : ℂ) ^ 2 - ((s : ℂ) ^ 2)⁻¹) =
      (s : ℂ) ^ (2 * (n + 1)) - ((s : ℂ) ^ (2 * (n + 1)))⁻¹ :=
  invariant_unknot_of_μ_basis n s _ (coloredJonesOperator_μ_single n s hs)
    (coloredJonesOperator_b n s hs)

/-- The same value for the closure of the generator of the braid group on two strands, which
is also an unknot. -/
theorem coloredJonesOperator_invariant_σ (n : ℕ) (s : ℂˣ)
    (hs : ∀ j : ℕ, 1 ≤ j → j ≤ n → (s : ℂ) ^ (4 * j) ≠ 1) :
    (coloredJonesOperator n s hs).invariant (Braid.BraidGroup.σ (n := 2) 0) *
        ((s : ℂ) ^ 2 - ((s : ℂ) ^ 2)⁻¹) =
      (s : ℂ) ^ (2 * (n + 1)) - ((s : ℂ) ^ (2 * (n + 1)))⁻¹ := by
  rw [invariant_σ_two, ← coloredJonesOperator_invariant_unknot n s hs, invariant_one_eq, pow_one]

/-- The invariant of the operator of the coloured Jones polynomial of dimension `N = n + 1` is
the coloured Jones polynomial of the state sum over the labellings of a braid: for a braid word
`w` on `m + 1` strands, the number attached to the braid of `w` is the value of the polynomial
`ColoredJones.unnormalized` of `w` at `T = s⁻¹`, that is at `q⁻¹` for `q = s⁴` (the operator
of a generator is here the inverse of the braiding of the state sum, which amounts to passing
to the mirror image). -/
theorem coloredJonesOperator_invariant_eq_unnormalized (n m : ℕ) (s : ℂˣ)
    (hs : ∀ j : ℕ, 1 ≤ j → j ≤ n → (s : ℂ) ^ (4 * j) ≠ 1)
    (w : List (Fin (m + 1 - 1) × Bool)) :
    (coloredJonesOperator n s hs).invariant (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w)) =
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ) s⁻¹
        (ColoredJones.unnormalized (n + 1) (m + 1) w) :=
  _root_.YangBaxter.coloredJonesOperator_invariant_eq_unnormalized n m s hs w

/-- The coloured Jones polynomial with the value `1` on the unknot is the invariant of the
operator times `{1} / {N}`; in the form without division:
`T (β) * (s² - s⁻²) = (s ^ (2 N) - s ^ (-2 N)) * J`, where `J` is the value at `T = s⁻¹` of the
polynomial `ColoredJones.normalized` of a word `w` of the braid `β`. -/
theorem coloredJonesOperator_invariant_mul (n m : ℕ) (s : ℂˣ)
    (hs : ∀ j : ℕ, 1 ≤ j → j ≤ n → (s : ℂ) ^ (4 * j) ≠ 1)
    (w : List (Fin (m + 1 - 1) × Bool)) :
    (coloredJonesOperator n s hs).invariant (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w)) *
        ((s : ℂ) ^ 2 - ((s : ℂ) ^ 2)⁻¹) =
      ((s : ℂ) ^ (2 * (n + 1)) - ((s : ℂ) ^ (2 * (n + 1)))⁻¹) *
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ) s⁻¹
          (ColoredJones.normalized (n + 1) (m + 1) w) :=
  _root_.YangBaxter.coloredJonesOperator_invariant_mul n m s hs w

/-- At a root of unity the invariant carries no information: when `q = s⁴` is a primitive
`N`-th root of unity, `N = n + 1 ≥ 2`, the operator of the `N`-dimensional coloured Jones
polynomial attaches the number `0` to every braid on at least one strand. -/
theorem coloredJonesOperator_invariant_eq_zero (n m : ℕ) (hn : 1 ≤ n) (s : ℂˣ)
    (hs : ∀ j : ℕ, 1 ≤ j → j ≤ n → (s : ℂ) ^ (4 * j) ≠ 1)
    (h1 : (s : ℂ) ^ (4 * (n + 1)) = 1) (β : Braid.BraidGroup (m + 1)) :
    (coloredJonesOperator n s hs).invariant β = 0 :=
  _root_.YangBaxter.coloredJonesOperator_invariant_eq_zero n m hn s hs h1 β

/-- The vanishing is not vacuous: for `N = n + 1 ≥ 2` and `s = exp (2πi / (4 N))`, so that
`q = s⁴ = exp (2πi / N)`, the operator of the `N`-dimensional coloured Jones polynomial exists
and attaches the number `0` to every braid on at least one strand. -/
theorem exists_coloredJonesOperator_invariant_eq_zero (n m : ℕ) (hn : 1 ≤ n) :
    ∃ (s : ℂˣ) (hs : ∀ j : ℕ, 1 ≤ j → j ≤ n → (s : ℂ) ^ (4 * j) ≠ 1),
      (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I / (4 * (n + 1))) ∧
        ∀ β : Braid.BraidGroup (m + 1), (coloredJonesOperator n s hs).invariant β = 0 := by
  have hn0 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hpow : ∀ j : ℕ, Complex.exp (2 * Real.pi * Complex.I / (4 * (n + 1))) ^ (4 * j) =
      Complex.exp ((j : ℂ) / (n + 1) * (2 * Real.pi * Complex.I)) := by
    intro j
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have hs : ∀ j : ℕ, 1 ≤ j → j ≤ n →
      ((Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / (4 * (n + 1))))
        (Complex.exp_ne_zero _) : ℂˣ) : ℂ) ^ (4 * j) ≠ 1 := by
    intro j h1 h2 h
    rw [Units.val_mk0, hpow, Complex.exp_eq_one_iff] at h
    obtain ⟨k, hk⟩ := h
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have hk' : (j : ℂ) / (n + 1) = k := mul_right_cancel₀ h2pi hk
    have hc : (j : ℂ) = k * (n + 1) := by
      rw [← hk', div_mul_cancel₀ _ hn0]
    have hz : (j : ℤ) = k * (n + 1) := by exact_mod_cast hc
    rcases le_or_gt k 0 with hk0 | hk0
    · nlinarith
    · nlinarith
  refine ⟨Units.mk0 _ (Complex.exp_ne_zero _), hs, rfl, fun β => ?_⟩
  refine coloredJonesOperator_invariant_eq_zero n m hn _ hs ?_ β
  rw [Units.val_mk0, hpow]
  push_cast
  rw [div_self hn0, one_mul, Complex.exp_two_pi_mul_I]

end InvariantSanity

end YangBaxter
