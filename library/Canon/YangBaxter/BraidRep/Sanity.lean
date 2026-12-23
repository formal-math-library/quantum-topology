import Canon.YangBaxter.BraidRep
import Canon.Lemmas.YangBaxter.ColoredJones
import Canon.Lemmas.YangBaxter.Operators
import Canon.Lemmas.YangBaxter.PureTensor
import Canon.Lemmas.YangBaxter.Values

/-!
# Tests for the braid group representation of an enhanced Yang–Baxter operator

* The generator `σ i` and its inverse on pure tensors: `R^{±1}` is applied to the entries `i`,
  `i + 1`.
* Two and three strands through the identifications `V ⊗ V ≃ V^{⊗ 2}` and
  `(V ⊗ V) ⊗ V ≃ V^{⊗ 3}`, which exist: `σ₀ ↦ R`, `σ₀ ↦ R ⊗ id`, `σ₁ ↦ id ⊗ R`, the operator
  of the braid `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹`, and the number `T` of this braid as the trace of its operator.
* The operator of the Jones polynomial on basis tensors, and the flip, which permutes the
  factors.
* The operators of the coloured Jones polynomials in every dimension: the generators act on
  basis tensors by the entries of the `R`-matrix.
* The representation only depends on `R`, is homogeneous in `R` of degree the exponent sum, and
  commutes with `μ^{⊗ n}`.
* The number `T` of a braid on any number of strands as a trace of its operator, and the
  behaviour of this trace under conjugation and under the two stabilisations.
-/

namespace YangBaxter

namespace BraidRepSanity

open TensorProduct

section

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-! ### Generators on pure tensors -/

/-- The operator of the generator `σ i` on a pure tensor `v₀ ⊗ ⋯ ⊗ v_{n-1}`: apply `R` to
`v_i ⊗ v_{i+1}` and put the result back at the positions `i`, `i + 1`. Here `ins` is the linear
map `V ⊗ V → V^{⊗ n}` that replaces the entries `i`, `i + 1` of the pure tensor. -/
theorem braidRep_σ_tprod (E : EnhancedYangBaxterOperator V) (n : ℕ) (i : Fin (n - 1))
    (v : Fin n → V) (ins : V ⊗[ℂ] V →ₗ[ℂ] ⨂[ℂ]^n V)
    (hins : ∀ x y : V, ins (x ⊗ₜ[ℂ] y) = PiTensorProduct.tprod ℂ
      (Function.update (Function.update v ⟨i.val, by omega⟩ x) ⟨i.val + 1, by omega⟩ y)) :
    (E.braidRep n (Braid.BraidGroup.σ i)).val (PiTensorProduct.tprod ℂ v) =
      ins (E.R (v ⟨i.val, by omega⟩ ⊗ₜ[ℂ] v ⟨i.val + 1, by omega⟩)) := by
  rw [eq_insertTwo (by simp [Fin.ext_iff]) v ins hins]
  exact (congrArg (fun f : Module.End ℂ (⨂[ℂ]^n V) => f (PiTensorProduct.tprod ℂ v))
    (E.braidRep_σ n i)).trans (adjacentSite_tprod n i _ v)

/-- The operator of the inverse generator `σ i⁻¹` on a pure tensor: apply `R⁻¹` to
`v_i ⊗ v_{i+1}` and put the result back at the positions `i`, `i + 1`. -/
theorem braidRep_σ_inv_tprod (E : EnhancedYangBaxterOperator V) (n : ℕ) (i : Fin (n - 1))
    (v : Fin n → V) (ins : V ⊗[ℂ] V →ₗ[ℂ] ⨂[ℂ]^n V)
    (hins : ∀ x y : V, ins (x ⊗ₜ[ℂ] y) = PiTensorProduct.tprod ℂ
      (Function.update (Function.update v ⟨i.val, by omega⟩ x) ⟨i.val + 1, by omega⟩ y)) :
    (E.braidRep n (Braid.BraidGroup.σ i)⁻¹).val (PiTensorProduct.tprod ℂ v) =
      ins (E.R.symm (v ⟨i.val, by omega⟩ ⊗ₜ[ℂ] v ⟨i.val + 1, by omega⟩)) := by
  rw [eq_insertTwo (by simp [Fin.ext_iff]) v ins hins]
  exact (congrArg (fun f : Module.End ℂ (⨂[ℂ]^n V) => f (PiTensorProduct.tprod ℂ v))
    (E.braidRep_σ_inv n i)).trans (adjacentSite_tprod n i _ v)

/-! ### Two and three strands -/

/-- On two strands the generator acts by `R`, through any identification `V ⊗ V ≃ V^{⊗ 2}` that
sends `x ⊗ y` to the pure tensor of `(x, y)`. -/
theorem braidRep_two_σ (E : EnhancedYangBaxterOperator V) (φ : V ⊗[ℂ] V ≃ₗ[ℂ] ⨂[ℂ]^2 V)
    (hφ : ∀ x y : V, φ (x ⊗ₜ[ℂ] y) = PiTensorProduct.tprod ℂ ![x, y]) :
    (E.braidRep 2 (Braid.BraidGroup.σ (n := 2) 0)).val = φ.conj E.R.toLinearMap := by
  have h : φ = pairEquiv ℂ V :=
    LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun x y => by
      simp [hφ, pairEquiv_tmul])
  rw [h, E.braidRep_σ, adjacentSite_two]

/-- On three strands the generator `σ₀` acts by `R ⊗ id`, through any identification
`(V ⊗ V) ⊗ V ≃ V^{⊗ 3}` that sends `(x ⊗ y) ⊗ z` to the pure tensor of `(x, y, z)`. -/
theorem braidRep_three_σ_zero (E : EnhancedYangBaxterOperator V)
    (φ : (V ⊗[ℂ] V) ⊗[ℂ] V ≃ₗ[ℂ] ⨂[ℂ]^3 V)
    (hφ : ∀ x y z : V, φ ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) = PiTensorProduct.tprod ℂ ![x, y, z]) :
    (E.braidRep 3 (Braid.BraidGroup.σ (n := 3) 0)).val =
      φ.conj (LinearMap.rTensor V E.R.toLinearMap) := by
  have h : φ = tripleEquiv ℂ V :=
    LinearEquiv.toLinearMap_injective (TensorProduct.ext_threefold fun x y z => by
      simp [hφ, tripleEquiv_tmul])
  rw [h, E.braidRep_σ, adjacentSite_three_zero]

/-- On three strands the generator `σ₁` acts by `id ⊗ R`, the operator `id ⊗ R` of
`V ⊗ (V ⊗ V)` being carried to `(V ⊗ V) ⊗ V` by the associativity isomorphism. -/
theorem braidRep_three_σ_one (E : EnhancedYangBaxterOperator V)
    (φ : (V ⊗[ℂ] V) ⊗[ℂ] V ≃ₗ[ℂ] ⨂[ℂ]^3 V)
    (hφ : ∀ x y z : V, φ ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) = PiTensorProduct.tprod ℂ ![x, y, z]) :
    (E.braidRep 3 (Braid.BraidGroup.σ (n := 3) 1)).val =
      φ.conj ((TensorProduct.assoc ℂ V V V).symm.conj (LinearMap.lTensor V E.R.toLinearMap)) := by
  have h : φ = tripleEquiv ℂ V :=
    LinearEquiv.toLinearMap_injective (TensorProduct.ext_threefold fun x y z => by
      simp [hφ, tripleEquiv_tmul])
  rw [h, E.braidRep_σ, adjacentSite_three_one]
  rfl

/-- The identifications of the preceding tests exist: there is an isomorphism
`V ⊗ V ≃ V^{⊗ 2}` that sends `x ⊗ y` to the pure tensor of `(x, y)`, through which the generator
of `B₂` acts by `R`, and an isomorphism `(V ⊗ V) ⊗ V ≃ V^{⊗ 3}` that sends `(x ⊗ y) ⊗ z` to the
pure tensor of `(x, y, z)`, through which the generators `σ₀`, `σ₁` of `B₃` act by `R ⊗ id` and
by `id ⊗ R`. -/
theorem exists_braidRep_two_three (E : EnhancedYangBaxterOperator V) :
    (∃ φ : V ⊗[ℂ] V ≃ₗ[ℂ] ⨂[ℂ]^2 V,
      (∀ x y : V, φ (x ⊗ₜ[ℂ] y) = PiTensorProduct.tprod ℂ ![x, y]) ∧
        (E.braidRep 2 (Braid.BraidGroup.σ (n := 2) 0)).val = φ.conj E.R.toLinearMap) ∧
    ∃ φ : (V ⊗[ℂ] V) ⊗[ℂ] V ≃ₗ[ℂ] ⨂[ℂ]^3 V,
      (∀ x y z : V, φ ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) = PiTensorProduct.tprod ℂ ![x, y, z]) ∧
        (E.braidRep 3 (Braid.BraidGroup.σ (n := 3) 0)).val =
          φ.conj (LinearMap.rTensor V E.R.toLinearMap) ∧
        (E.braidRep 3 (Braid.BraidGroup.σ (n := 3) 1)).val =
          φ.conj ((TensorProduct.assoc ℂ V V V).symm.conj
            (LinearMap.lTensor V E.R.toLinearMap)) :=
  ⟨⟨pairEquiv ℂ V, pairEquiv_tmul, braidRep_two_σ E _ pairEquiv_tmul⟩,
    tripleEquiv ℂ V, tripleEquiv_tmul, braidRep_three_σ_zero E _ tripleEquiv_tmul,
    braidRep_three_σ_one E _ tripleEquiv_tmul⟩

/-- The operator of the three-strand braid `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` is
`(R ⊗ id) (id ⊗ R⁻¹) (R ⊗ id) (id ⊗ R⁻¹)`. -/
theorem braidRep_three_figureEight (E : EnhancedYangBaxterOperator V)
    (φ : (V ⊗[ℂ] V) ⊗[ℂ] V ≃ₗ[ℂ] ⨂[ℂ]^3 V)
    (hφ : ∀ x y z : V, φ ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) = PiTensorProduct.tprod ℂ ![x, y, z]) :
    (E.braidRep 3 (Braid.BraidGroup.σ (n := 3) 0 * (Braid.BraidGroup.σ (n := 3) 1)⁻¹ *
        Braid.BraidGroup.σ (n := 3) 0 * (Braid.BraidGroup.σ (n := 3) 1)⁻¹)).val =
      φ.conj (LinearMap.rTensor V E.R.toLinearMap ∘ₗ
        (TensorProduct.assoc ℂ V V V).symm.conj (LinearMap.lTensor V E.R.symm.toLinearMap) ∘ₗ
        LinearMap.rTensor V E.R.toLinearMap ∘ₗ
        (TensorProduct.assoc ℂ V V V).symm.conj (LinearMap.lTensor V E.R.symm.toLinearMap)) := by
  have h : φ = tripleEquiv ℂ V :=
    LinearEquiv.toLinearMap_injective (TensorProduct.ext_threefold fun x y z => by
      simp [hφ, tripleEquiv_tmul])
  rw [h, E.braidRep_three_figureEight]
  rfl

/-- The number `T` of the three-strand braid `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹`, whose exponent sum is `0`, is
`b⁻³` times the trace of the operator of the braid composed with `μ ⊗ μ ⊗ μ`; by the preceding
test this operator is `(R ⊗ id) (id ⊗ R⁻¹) (R ⊗ id) (id ⊗ R⁻¹)`. -/
theorem invariant_figureEight_eq_trace_braidRep (E : EnhancedYangBaxterOperator V)
    (φ : (V ⊗[ℂ] V) ⊗[ℂ] V ≃ₗ[ℂ] ⨂[ℂ]^3 V)
    (hφ : ∀ x y z : V, φ ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) = PiTensorProduct.tprod ℂ ![x, y, z]) :
    E.invariant (Braid.BraidGroup.σ (n := 3) 0 * (Braid.BraidGroup.σ (n := 3) 1)⁻¹ *
        Braid.BraidGroup.σ (n := 3) 0 * (Braid.BraidGroup.σ (n := 3) 1)⁻¹) =
      (E.b : ℂ) ^ (-(3 : ℤ)) *
        LinearMap.trace ℂ ((V ⊗[ℂ] V) ⊗[ℂ] V)
          (φ.symm.conj (E.braidRep 3 (Braid.BraidGroup.σ (n := 3) 0 *
              (Braid.BraidGroup.σ (n := 3) 1)⁻¹ * Braid.BraidGroup.σ (n := 3) 0 *
              (Braid.BraidGroup.σ (n := 3) 1)⁻¹)).val ∘ₗ
            TensorProduct.map (TensorProduct.map E.μ.toLinearMap E.μ.toLinearMap)
              E.μ.toLinearMap) := by
  rw [braidRep_three_figureEight E φ hφ, E.invariant_three_figureEight]
  congr 3
  ext x
  simp [lTensorAssoc]

/-! ### General properties -/

/-- The representation only depends on the `R`-matrix. -/
theorem braidRep_congr (E E' : EnhancedYangBaxterOperator V) (h : E.R = E'.R) (n : ℕ) :
    E.braidRep n = E'.braidRep n :=
  Braid.BraidGroup.hom_ext fun i => Units.ext (by rw [E.braidRep_σ, E'.braidRep_σ, h])

/-- The operator of every braid commutes with the tensor power `μ^{⊗ n}`. -/
theorem braidRep_comp_map_μ (E : EnhancedYangBaxterOperator V) (n : ℕ)
    (β : Braid.BraidGroup n) :
    (E.braidRep n β).val ∘ₗ PiTensorProduct.map (fun _ : Fin n => E.μ.toLinearMap) =
      PiTensorProduct.map (fun _ : Fin n => E.μ.toLinearMap) ∘ₗ (E.braidRep n β).val :=
  (E.braidRep_commute_map_μ n β).eq

/-- The representation is homogeneous in the `R`-matrix, of degree the exponent sum: if the
`R`-matrix of `E'` is `c` times the `R`-matrix of `E`, the operator of a braid `β` for `E'` is
`c ^ w(β)` times its operator for `E`. -/
theorem braidRep_of_smul (E E' : EnhancedYangBaxterOperator V) (c : ℂˣ)
    (hR : E'.R.toLinearMap = (c : ℂ) • E.R.toLinearMap) {n : ℕ} (β : Braid.BraidGroup n) :
    (E'.braidRep n β).val =
      (c : ℂ) ^ Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β) •
        (E.braidRep n β).val :=
  E.braidRep_of_smul E' c hR β

/-! ### The number `T` and the Markov moves, through the representation -/

/-- For every number `n` of strands, the number `T (β)` of a braid `β` is
`a^{-w(β)} b^{-n} Tr (Φ (β) ∘ μ^{⊗ n})`, where `Φ` is the representation and `w` the exponent
sum. -/
theorem invariant_eq_trace_braidRep (E : EnhancedYangBaxterOperator V) {n : ℕ}
    (β : Braid.BraidGroup n) :
    E.invariant β =
      (E.a : ℂ) ^ (-Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β)) *
          (E.b : ℂ) ^ (-(n : ℤ)) *
        LinearMap.trace ℂ (⨂[ℂ]^n V)
          ((E.braidRep n β).val ∘ₗ PiTensorProduct.map fun _ : Fin n => E.μ.toLinearMap) :=
  rfl

/-- Conjugation: the trace of `Φ (β) ∘ μ^{⊗ n}` does not change when the braid `β` is replaced
by a conjugate `α⁻¹ β α`. -/
theorem trace_braidRep_conj (E : EnhancedYangBaxterOperator V) {n : ℕ}
    (α γ : Braid.BraidGroup n) :
    LinearMap.trace ℂ (⨂[ℂ]^n V)
        ((E.braidRep n (α⁻¹ * γ * α)).val ∘ₗ
          PiTensorProduct.map fun _ : Fin n => E.μ.toLinearMap) =
      LinearMap.trace ℂ (⨂[ℂ]^n V)
        ((E.braidRep n γ).val ∘ₗ PiTensorProduct.map fun _ : Fin n => E.μ.toLinearMap) := by
  have h := E.invariant_conj α γ
  unfold EnhancedYangBaxterOperator.invariant at h
  have hw : Braid.BraidGroup.exponentSum n (α⁻¹ * γ * α) = Braid.BraidGroup.exponentSum n γ := by
    rw [map_mul, map_mul, map_inv, mul_comm, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [hw] at h
  exact mul_left_cancel₀
    (mul_ne_zero (zpow_ne_zero _ E.a.ne_zero) (zpow_ne_zero _ E.b.ne_zero)) h

/-- Stabilisation: adding a strand and the generator `σ_n` that crosses it with the last strand
of a braid `γ` on `n` strands multiplies the trace of `Φ (γ) ∘ μ^{⊗ n}` by `a b`. -/
theorem trace_braidRep_stabilise (E : EnhancedYangBaxterOperator V) (n : ℕ)
    (γ : Braid.BraidGroup n) (i : Fin n) (hi : i.val + 1 = n) :
    LinearMap.trace ℂ (⨂[ℂ]^(n + 1) V)
        ((E.braidRep (n + 1)
            (Braid.BraidGroup.inclSucc n γ * Braid.BraidGroup.σ (n := n + 1) i)).val ∘ₗ
          PiTensorProduct.map fun _ : Fin (n + 1) => E.μ.toLinearMap) =
      (E.a : ℂ) * (E.b : ℂ) *
        LinearMap.trace ℂ (⨂[ℂ]^n V)
          ((E.braidRep n γ).val ∘ₗ PiTensorProduct.map fun _ : Fin n => E.μ.toLinearMap) := by
  have ht := E.trace_stabilise n γ i hi E.R.toLinearMap ((E.a : ℂ) * (E.b : ℂ)) E.trace_R
  rw [map_mul, Units.val_mul, E.braidRep_σ]
  exact ht

/-- Stabilisation with the inverse generator multiplies the trace by `a⁻¹ b`. -/
theorem trace_braidRep_stabilise_inv (E : EnhancedYangBaxterOperator V) (n : ℕ)
    (γ : Braid.BraidGroup n) (i : Fin n) (hi : i.val + 1 = n) :
    LinearMap.trace ℂ (⨂[ℂ]^(n + 1) V)
        ((E.braidRep (n + 1)
            (Braid.BraidGroup.inclSucc n γ * (Braid.BraidGroup.σ (n := n + 1) i)⁻¹)).val ∘ₗ
          PiTensorProduct.map fun _ : Fin (n + 1) => E.μ.toLinearMap) =
      (E.a : ℂ)⁻¹ * (E.b : ℂ) *
        LinearMap.trace ℂ (⨂[ℂ]^n V)
          ((E.braidRep n γ).val ∘ₗ PiTensorProduct.map fun _ : Fin n => E.μ.toLinearMap) := by
  have ht := E.trace_stabilise n γ i hi E.R.symm.toLinearMap ((E.a : ℂ)⁻¹ * (E.b : ℂ))
    E.trace_R_symm
  rw [map_mul, Units.val_mul, E.braidRep_σ_inv]
  exact ht

/-! ### The flip permutes the tensor factors -/

/-- For the flip, the generator `σ i` exchanges the entries `i` and `i + 1` of a pure tensor. -/
theorem flipOperator_braidRep_σ (n : ℕ) (i : Fin (n - 1)) (v : Fin n → V) :
    ((flipOperator V).braidRep n (Braid.BraidGroup.σ i)).val (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ
        (v ∘ Equiv.swap (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩) := by
  have h := congrArg (fun f : Module.End ℂ (⨂[ℂ]^n V) => f (PiTensorProduct.tprod ℂ v))
    ((flipOperator V).braidRep_σ n i)
  refine h.trans ?_
  rw [adjacentSite_tprod, flipOperator_R, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
    insertTwo_tmul]
  congr 1
  funext a
  by_cases h1 : a = ⟨i.val, by omega⟩
  · subst h1
    simp [Fin.ext_iff]
  · by_cases h2 : a = ⟨i.val + 1, by omega⟩
    · subst h2
      simp
    · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne]

end

/-! ### The operator of the Jones polynomial -/

/-- For the operator of the Jones polynomial on two strands,
`Φ (σ₀) (e₀ ⊗ e₁) = (t - t⁻³) e₀ ⊗ e₁ + t⁻¹ e₁ ⊗ e₀`. -/
theorem jonesOperator_braidRep_two (t : ℂˣ) :
    ((jonesOperator t).braidRep 2 (Braid.BraidGroup.σ (n := 2) 0)).val
        (PiTensorProduct.tprod ℂ ![Pi.single 0 1, Pi.single 1 1]) =
      ((t : ℂ) - (t : ℂ)⁻¹ ^ 3) • PiTensorProduct.tprod ℂ ![Pi.single 0 1, Pi.single 1 1] +
        (t : ℂ)⁻¹ • PiTensorProduct.tprod ℂ ![Pi.single 1 1, Pi.single 0 1] := by
  rw [(jonesOperator t).braidRep_σ, adjacentSite_two, ← pairEquiv_tmul, ← pairEquiv_tmul]
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, jonesOperator_R, jonesR_apply]
  simp [jonesRFun]

/-- For the operator of the Jones polynomial on three strands, the generator `σ₁` acts on the
last two factors: `Φ (σ₁) (e₀ ⊗ e₀ ⊗ e₁) = (t - t⁻³) e₀ ⊗ e₀ ⊗ e₁ + t⁻¹ e₀ ⊗ e₁ ⊗ e₀`. -/
theorem jonesOperator_braidRep_three (t : ℂˣ) :
    ((jonesOperator t).braidRep 3 (Braid.BraidGroup.σ (n := 3) 1)).val
        (PiTensorProduct.tprod ℂ ![Pi.single 0 1, Pi.single 0 1, Pi.single 1 1]) =
      ((t : ℂ) - (t : ℂ)⁻¹ ^ 3) •
          PiTensorProduct.tprod ℂ ![Pi.single 0 1, Pi.single 0 1, Pi.single 1 1] +
        (t : ℂ)⁻¹ • PiTensorProduct.tprod ℂ ![Pi.single 0 1, Pi.single 1 1, Pi.single 0 1] := by
  rw [(jonesOperator t).braidRep_σ, adjacentSite_three_one, ← tripleEquiv_tmul,
    ← tripleEquiv_tmul]
  simp only [LinearEquiv.conj_apply, lTensorAssoc, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, jonesOperator_R, TensorProduct.assoc_tmul,
    LinearMap.lTensor_tmul, jonesR_apply]
  simp [jonesRFun, TensorProduct.tmul_add, TensorProduct.tmul_smul]

/-! ### The operators of the coloured Jones polynomials -/

/-- For the operator `coloredJonesOperator n s` of the coloured Jones polynomial of dimension
`N = n + 1`, on any number of strands, the generator `σ i` acts on a pure tensor whose entries
`i` and `i + 1` are the basis vectors `e_k` and `e_l` by the `R`-matrix: the pure tensor with
these entries replaced by `e_a` and `e_b` gets the coefficient
`∑ m, δ_{l, a + m} δ_{k, b - m} {l}! {n - k}! / ({a}! {m}! {n - b}!) *
  s ^ ((2 a - n) (2 b - n) - 2 m (a - b) - m (m + 1))`,
where `{x}! = ∏_{1 ≤ t ≤ x} (s ^ (2 t) - s ^ (-2 t))`. -/
theorem coloredJonesOperator_braidRep_σ_tprod (n : ℕ) (s : ℂˣ)
    (hs : ∀ j : ℕ, 1 ≤ j → j ≤ n → (s : ℂ) ^ (4 * j) ≠ 1) (r : ℕ) (i : Fin (r - 1))
    (v : Fin r → Fin (n + 1) → ℂ) (k l : Fin (n + 1))
    (hk : v ⟨i.val, by omega⟩ = Pi.single k 1) (hl : v ⟨i.val + 1, by omega⟩ = Pi.single l 1) :
    ((coloredJonesOperator n s hs).braidRep r (Braid.BraidGroup.σ i)).val
        (PiTensorProduct.tprod ℂ v) =
      ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        (∑ m ∈ Finset.range (min (n - (a : ℕ)) (b : ℕ) + 1),
          if (l : ℕ) = (a : ℕ) + m ∧ (k : ℕ) + m = (b : ℕ) then
            (∏ t ∈ Finset.range (l : ℕ), ((s : ℂ) ^ (2 * (t + 1)) - ((s : ℂ) ^ (2 * (t + 1)))⁻¹)) *
                (∏ t ∈ Finset.range (n - (k : ℕ)),
                  ((s : ℂ) ^ (2 * (t + 1)) - ((s : ℂ) ^ (2 * (t + 1)))⁻¹)) /
              ((∏ t ∈ Finset.range (a : ℕ),
                    ((s : ℂ) ^ (2 * (t + 1)) - ((s : ℂ) ^ (2 * (t + 1)))⁻¹)) *
                  (∏ t ∈ Finset.range m, ((s : ℂ) ^ (2 * (t + 1)) - ((s : ℂ) ^ (2 * (t + 1)))⁻¹)) *
                (∏ t ∈ Finset.range (n - (b : ℕ)),
                  ((s : ℂ) ^ (2 * (t + 1)) - ((s : ℂ) ^ (2 * (t + 1)))⁻¹))) *
              (s : ℂ) ^ ((2 * ((a : ℕ) : ℤ) - n) * (2 * ((b : ℕ) : ℤ) - n) -
                2 * (m : ℤ) * (((a : ℕ) : ℤ) - ((b : ℕ) : ℤ)) - (m : ℤ) * ((m : ℤ) + 1))
          else 0) •
          PiTensorProduct.tprod ℂ (Function.update (Function.update v ⟨i.val, by omega⟩
            (Pi.single a 1)) ⟨i.val + 1, by omega⟩ (Pi.single b 1)) := by
  have h := congrArg (fun f : Module.End ℂ (⨂[ℂ]^r (Fin (n + 1) → ℂ)) =>
    f (PiTensorProduct.tprod ℂ v)) ((coloredJonesOperator n s hs).braidRep_σ r i)
  refine h.trans ?_
  rw [adjacentSite_tprod, hk, hl, LinearEquiv.coe_coe, coloredJonesOperator_R_tmul, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, insertTwo_tmul]
  rfl

end BraidRepSanity

end YangBaxter
