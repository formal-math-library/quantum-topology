/-
Tests for the small quantum group of sl₂ at a root of unity of odd order.
-/
import Canon.Lemmas.QuantumGroup.SmallSlTwoCasimir
import Canon.QuantumGroup.SmallSlTwo
import Canon.QuantumGroup.SmallSlTwo.Witnesses.AllWeights
import Canon.QuantumGroup.SmallSlTwo.Witnesses.CentralBasis
import Canon.QuantumGroup.SmallSlTwo.Witnesses.DiagonalPart
import Canon.QuantumGroup.SmallSlTwo.Witnesses.Handedness
import Canon.QuantumGroup.SmallSlTwo.Witnesses.Integral
import Canon.QuantumGroup.SmallSlTwo.Witnesses.RibbonFormula
import Canon.QuantumGroup.SmallSlTwo.Witnesses.Unique
import Canon.Models.QuantumSl2.SmallBridge
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Tests for `u_ζ(sl₂)`, its R-matrix, ribbon element, simple modules and `tr_q^ω`

* The algebra has dimension `ℓ³`, is the library's small quotient of `U_q(sl₂)`, is neither
  commutative nor cocommutative, and `K` has order `ℓ`; a complex `ζ` exists for every odd `ℓ`.
* The coproduct, counit and antipode take the stated values on `E`, `F`, `K`; the source's
  functional on the basis `F^a K^b E^c` and its mirror are the right and the left integral, and
  its element `F^(ℓ-1) π₁ E^(ℓ-1)` is a two-sided integral, so the algebra is unimodular.
* The source's central elements `P_i`, `N_i`, `N'_i` have the source's products, `r^(±1)` is its
  sum of them, and `tr_q(N_j) = tr_q(N'_j) = 0` on every `V_{2i}`.
* `R_ζ` is a universal R-matrix, for this coproduct and not for its flip, and not triangular;
  `r` is its only ribbon element, with associated group-like element `K`, and acts on `V_{2s}` by
  `ζ^(2s(s+1))`.
* `V_n` is simple, and the only simple module of its dimension; `V_0` is the counit; `V_1` by its
  values; `E` and `F` are nilpotent of order `n + 1` on `V_n` and the trace of `K` is `[n + 1]`;
  the Casimir element acts on `V_n` by `b_i` for `2i ≡ n` modulo `ℓ`, so that on every `V_n`, of
  odd or of even `n`, the quantum trace of `P_j` is `[n + 1]` or `0` and that of `N_j` is `0`;
  for `n + 1 < ℓ` it is determined by any two of `E`, `F`, `K`, and by `F` and a weight vector
  `v_0`, so that no slip in one generator gives a representation.
* `tr_q^ω` at `1`, `r`, `r⁻¹` and, for `ℓ = 5`, at `E F`; it is the counit for `ℓ = 3`; its weight
  `u r⁻¹ = K` is pivotal and it is invariant under the adjoint action, which for `ℓ = 5` fails
  for the same sum weighted by `K⁻¹`.  That sum is the trace for the opposite coproduct: it is
  `tr_q^ω` after the exchange of `E` with `F` and of `K` with `K⁻¹`, which reverses the coproduct.
-/

namespace QuantumGroup.SmallSlTwo.Sanity

open TensorProduct Module

attribute [local instance] isSmallRoot

section Examples

/-- Example of the source's kind: a primitive complex root of unity of each odd order. -/
theorem exists_parameter {ℓ : ℕ} (hℓ : Odd ℓ) :
    ∃ ζ : ℂˣ, Fact (Odd ℓ) ∧ Fact (IsPrimitiveRoot (ζ : ℂ) ℓ) :=
  ⟨Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / ℓ)) (Complex.exp_ne_zero _), ⟨hℓ⟩,
    ⟨by simpa using Complex.isPrimitiveRoot_exp ℓ hℓ.pos.ne'⟩⟩

/-- Non-example: an even order is refused, so that no Hopf structure is put on the algebra. -/
theorem not_fact_two : ¬ Fact (Odd (2 : ℕ)) := fun h => by
  exact absurd h.out (by decide)

end Examples

section General

variable {k : Type*} [Field k] (ζ : kˣ) (ℓ : ℕ)
  [hodd : Fact (Odd ℓ)] [hζ : Fact (IsPrimitiveRoot (ζ : k) ℓ)]

/-! ### The algebra and its Hopf structure -/

/-- The relations of the source in the form multiplied out. -/
theorem relations (hℓ : 1 < ℓ) :
    K ζ ℓ ^ ℓ = 1 ∧ E ζ ℓ ^ ℓ = 0 ∧ F ζ ℓ ^ ℓ = 0 ∧
      K ζ ℓ * E ζ ℓ = (ζ : k) ^ 2 • (E ζ ℓ * K ζ ℓ) ∧
      (ζ : k) ^ 2 • (K ζ ℓ * F ζ ℓ) = F ζ ℓ * K ζ ℓ ∧
      ((ζ : k) - (ζ : k)⁻¹) • (E ζ ℓ * F ζ ℓ - F ζ ℓ * E ζ ℓ) =
        K ζ ℓ - K ζ ℓ ^ (ℓ - 1) := by
  refine ⟨K_pow ζ ℓ, E_pow ζ ℓ, F_pow ζ ℓ, K_mul_E ζ ℓ, ?_, ?_⟩
  · rw [K_mul_F, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ ζ.ne_zero), one_smul]
  · rw [E_mul_F_sub, smul_inv_smul₀ ((sub_inv_ne_zero_or ζ ℓ).resolve_right (by omega))]

/-- The dimension is `ℓ³`. -/
theorem dimension :
    Module.Finite k (SmallSlTwo ζ ℓ) ∧ finrank k (SmallSlTwo ζ ℓ) = ℓ ^ 3 :=
  ⟨module_finite ζ ℓ, finrank_eq ζ ℓ⟩

/-- The algebra is the library's small quotient `QuantumGroup.SmallUqsl2` of `U_q(sl₂)`. -/
theorem nonempty_algEquiv_smallUqsl2 :
    Nonempty (SmallSlTwo ζ ℓ ≃ₐ[k] QuantumGroup.SmallUqsl2 ζ ℓ) :=
  ⟨(algEquivQuotient ζ ℓ).trans (UqSl2.equivSmallUqsl2 ζ ℓ)⟩

/-- The comultiplication, counit and antipode on the generators. -/
theorem structure_values :
    Coalgebra.comul (R := k) (E ζ ℓ) = E ζ ℓ ⊗ₜ K ζ ℓ + 1 ⊗ₜ E ζ ℓ ∧
      Coalgebra.comul (R := k) (F ζ ℓ) = F ζ ℓ ⊗ₜ 1 + (K ζ ℓ ^ (ℓ - 1)) ⊗ₜ F ζ ℓ ∧
      Coalgebra.comul (R := k) (K ζ ℓ) = K ζ ℓ ⊗ₜ K ζ ℓ ∧
      Coalgebra.counit (R := k) (E ζ ℓ) = 0 ∧ Coalgebra.counit (R := k) (F ζ ℓ) = 0 ∧
      Coalgebra.counit (R := k) (K ζ ℓ) = 1 ∧
      HopfAlgebra.antipode k (K ζ ℓ) = K ζ ℓ ^ (ℓ - 1) ∧
      ∀ x, HopfAlgebra.antipode k (HopfAlgebra.antipode k x) = K ζ ℓ * x * K ζ ℓ ^ (ℓ - 1) :=
  ⟨comul_E ζ ℓ, comul_F ζ ℓ, comul_K ζ ℓ, counit_E ζ ℓ, counit_F ζ ℓ, counit_K ζ ℓ,
    antipode_K ζ ℓ, antipode_antipode_eq ζ ℓ⟩

/-- The Hopf structure on the generators `E` and `F`: the coproduct for which `R_ζ` is a universal
R-matrix, and the antipode `S E = -E K⁻¹`, `S F = -K F`. -/
theorem hopf_values :
    Coalgebra.comul (R := k) (E ζ ℓ) = E ζ ℓ ⊗ₜ K ζ ℓ + 1 ⊗ₜ E ζ ℓ ∧
      HopfAlgebra.antipode k (E ζ ℓ) = -(E ζ ℓ * K ζ ℓ ^ (ℓ - 1)) ∧
      HopfAlgebra.antipode k (F ζ ℓ) = -(K ζ ℓ * F ζ ℓ) :=
  ⟨comul_E ζ ℓ, antipode_E ζ ℓ, antipode_F ζ ℓ⟩

/-- For `ℓ > 1` the module `V_1` has dimension `2`, with `K = diag(ζ, ζ⁻¹)` and `E`, `F` the
elementary matrices. -/
theorem simpleRep_one (hℓ : 1 < ℓ) (v : Fin 2 → k) :
    simpleRep ζ ℓ 1 hℓ (K ζ ℓ) v = ![(ζ : k) * v 0, (ζ : k)⁻¹ * v 1] ∧
      simpleRep ζ ℓ 1 hℓ (E ζ ℓ) v = ![v 1, 0] ∧
      simpleRep ζ ℓ 1 hℓ (F ζ ℓ) v = ![0, v 0] := by
  refine ⟨funext fun i => ?_, funext fun i => ?_, funext fun i => ?_⟩
  · rw [simpleRep_K_apply]; fin_cases i <;> simp
  · rw [simpleRep_E_apply]; fin_cases i <;> simp [eWeight, balancedInt]
  · rw [simpleRep_F_apply]; fin_cases i <;> simp

/-- For `ℓ > 1` the algebra is not commutative. -/
theorem not_commutative (hℓ : 1 < ℓ) : E ζ ℓ * F ζ ℓ ≠ F ζ ℓ * E ζ ℓ := fun h => by
  have := congrFun (LinearMap.congr_fun (congrArg (simpleRep ζ ℓ 1 hℓ) h) ![1, 0]) 0
  simp [simpleRep_one ζ ℓ hℓ] at this

/-- `K` has order exactly `ℓ`. -/
theorem K_pow_eq_one_iff (j : ℕ) : K ζ ℓ ^ j = 1 ↔ ℓ ∣ j := by
  refine ⟨fun h => ?_, fun ⟨t, ht⟩ => by rw [ht, pow_mul, K_pow, one_pow]⟩
  by_cases h1 : ℓ = 1
  · simp [h1]
  have hℓ : 1 < ℓ := by have := order_pos ℓ; omega
  have hpow : ∀ m : ℕ, simpleRep ζ ℓ 1 hℓ (K ζ ℓ ^ m) ![1, 0] = ![(ζ : k) ^ m, 0] := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', map_mul, Module.End.mul_apply, ih, (simpleRep_one ζ ℓ hℓ _).1]
      simp [pow_succ']
  have h0 := congrFun (hpow j) 0
  rw [h, map_one] at h0
  exact (hζ.out.pow_eq_one_iff_dvd j).mp (by simpa using h0.symm)

/-- For `ℓ > 1` the algebra is not cocommutative. -/
theorem not_cocommutative (hℓ : 1 < ℓ) :
    TensorProduct.comm k _ _ (Coalgebra.comul (R := k) (E ζ ℓ)) ≠
      Coalgebra.comul (R := k) (E ζ ℓ) := by
  intro h
  let ρ := simpleRep ζ ℓ 1 hℓ
  let p : SmallSlTwo ζ ℓ →ₗ[k] k := LinearMap.proj 0 ∘ₗ LinearMap.applyₗ ![1, 0] ∘ₗ ρ.toLinearMap
  let Φ := (TensorProduct.rid k (SmallSlTwo ζ ℓ)).toLinearMap ∘ₗ p.lTensor (SmallSlTwo ζ ℓ)
  have hp : p (K ζ ℓ) = ζ ∧ p (E ζ ℓ) = 0 ∧ p 1 = 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [p, ρ, simpleRep_one ζ ℓ hℓ]
  have h2 := congrArg Φ h
  simp only [comul_E, map_add, TensorProduct.comm_tmul, Φ, LinearMap.comp_apply,
    LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.rid_tmul, hp.1, hp.2.1, hp.2.2,
    zero_smul, zero_add, add_zero, one_smul] at h2
  have h3 := congrFun (LinearMap.congr_fun (congrArg ρ h2) ![0, 1]) 0
  simp [ρ, simpleRep_one ζ ℓ hℓ] at h3
  exact hζ.out.ne_one hℓ h3.symm

/-- The source's values of the integral: with `Δ E = E ⊗ K + 1 ⊗ E` the functional that is `1`
at `F^(ℓ-1) K E^(ℓ-1)` and `0` at the other monomials is the right integral, and the left one
is `1` at `F^(ℓ-1) K⁻¹ E^(ℓ-1)`, the source's functional for the opposite coproduct. -/
theorem integral_values (hℓ : 1 < ℓ) :
    (∃ φ : SmallSlTwo ζ ℓ →ₗ[k] k, Hopf.IsRightIntegralOn k φ ∧
        ∀ a b c : ℕ, a < ℓ → b < ℓ → c < ℓ →
          φ (F ζ ℓ ^ a * K ζ ℓ ^ b * E ζ ℓ ^ c) =
            if a = ℓ - 1 ∧ b = 1 ∧ c = ℓ - 1 then 1 else 0) ∧
      ∃ φ : SmallSlTwo ζ ℓ →ₗ[k] k, Hopf.IsLeftIntegralOn k φ ∧
        ∀ a b c : ℕ, a < ℓ → b < ℓ → c < ℓ →
          φ (F ζ ℓ ^ a * K ζ ℓ ^ b * E ζ ℓ ^ c) =
            if a = ℓ - 1 ∧ b = ℓ - 1 ∧ c = ℓ - 1 then 1 else 0 := by
  have : NeZero ℓ := ⟨by omega⟩
  have hcast : ∀ {b m : ℕ}, b < ℓ → m < ℓ → ((b : ZMod ℓ) = (m : ZMod ℓ) ↔ b = m) :=
    fun hb hm => ⟨fun e => by
      rw [← ZMod.val_natCast_of_lt hb, e, ZMod.val_natCast_of_lt hm], fun e => e ▸ rfl⟩
  refine ⟨⟨pbwCoord ζ ℓ 1, isRightIntegralOn_pbwCoord ζ ℓ, fun a b c _ hb _ => ?_⟩,
    ⟨pbwCoord ζ ℓ (-1), isLeftIntegralOn_pbwCoord ζ ℓ, fun a b c _ hb _ => ?_⟩⟩
  · rw [pbwCoord_monomial, ← Nat.cast_one (R := ZMod ℓ)]
    simp only [hcast hb hℓ]
  · rw [pbwCoord_monomial, show (-1 : ZMod ℓ) = ((ℓ - 1 : ℕ) : ZMod ℓ) by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self]; simp]
    simp only [hcast hb (show ℓ - 1 < ℓ by omega)]

/-- The source's `Λ = F^(ℓ-1) π₁ E^(ℓ-1)`, `π₁ = ℓ⁻¹ ∑ ζ^(2i) K^i`, is a non-zero left and
right integral, and the algebra is unimodular. -/
theorem unimodular :
    let Λ : SmallSlTwo ζ ℓ := F ζ ℓ ^ (ℓ - 1) *
      ((ℓ : k)⁻¹ • ∑ i ∈ Finset.range ℓ, (ζ : k) ^ (2 * i * 1) • K ζ ℓ ^ i) * E ζ ℓ ^ (ℓ - 1)
    Λ ≠ 0 ∧ Hopf.IsLeftIntegral k Λ ∧ Hopf.IsRightIntegral k Λ ∧
      Hopf.IsUnimodular k (SmallSlTwo ζ ℓ) :=
  have : NeZero ℓ := ⟨(order_pos ℓ).ne'⟩
  ⟨twoSidedIntegral_ne_zero ζ ℓ, (isIntegral_twoSidedIntegral ζ ℓ).1,
    (isIntegral_twoSidedIntegral ζ ℓ).2, isUnimodular ζ ℓ⟩

/-- `R_ζ` is a universal R-matrix. -/
theorem isUniversalRMatrix_rMatrix : Hopf.IsUniversalRMatrix k (rMatrix ζ ℓ) :=
  isUniversalRMatrix ζ ℓ

/-- The source's `R_ζ` tells the two coproducts apart: for `ℓ > 1` it is no R-matrix for the
co-opposite coproduct, to which a group-like element `K⁻¹` would belong, as `R Δᵒᵖ(E) ≠ Δ(E) R`. -/
theorem rMatrix_not_coopposite (hℓ : 1 < ℓ) :
    rMatrix ζ ℓ * TensorProduct.comm k _ _ (Coalgebra.comul (R := k) (E ζ ℓ)) ≠
      Coalgebra.comul (R := k) (E ζ ℓ) * rMatrix ζ ℓ :=
  rMatrix_mul_comm_comul_ne ζ ℓ hℓ

/-- `R_ζ = Θ D`, and the source's relations for the diagonal part `D`:
`(E^i ⊗ 1) D = D (E^i ⊗ K^i)`, `(1 ⊗ E^i) D = D (K^i ⊗ E^i)`, and the same for `F` with `K⁻¹`. -/
theorem diagonal_part_relations (i : ℕ) :
    let D : SmallSlTwo ζ ℓ ⊗[k] SmallSlTwo ζ ℓ :=
      (ℓ : k)⁻¹ • ∑ a ∈ Finset.range ℓ, ∑ b ∈ Finset.range ℓ,
        (ζ : k) ^ (2 * a * b) • ((K ζ ℓ ^ a) ⊗ₜ[k] (K ζ ℓ ^ b))
    (∃ θ, rMatrix ζ ℓ = θ * D) ∧
      ((E ζ ℓ ^ i) ⊗ₜ[k] 1) * D = D * ((E ζ ℓ ^ i) ⊗ₜ[k] (K ζ ℓ ^ i)) ∧
      ((1 : SmallSlTwo ζ ℓ) ⊗ₜ[k] (E ζ ℓ ^ i)) * D = D * ((K ζ ℓ ^ i) ⊗ₜ[k] (E ζ ℓ ^ i)) ∧
      ((F ζ ℓ ^ i) ⊗ₜ[k] 1) * D = D * ((F ζ ℓ ^ i) ⊗ₜ[k] ((K ζ ℓ ^ (ℓ - 1)) ^ i)) ∧
      ((1 : SmallSlTwo ζ ℓ) ⊗ₜ[k] (F ζ ℓ ^ i)) * D =
        D * (((K ζ ℓ ^ (ℓ - 1)) ^ i) ⊗ₜ[k] (F ζ ℓ ^ i)) :=
  ⟨⟨_, rfl⟩, (E_pow_mul_diagonal ζ ℓ _ i).1, (E_pow_mul_diagonal ζ ℓ _ i).2,
    (F_pow_mul_diagonal ζ ℓ _ i).1, (F_pow_mul_diagonal ζ ℓ _ i).2⟩

/-- `r` is the only ribbon element of `R_ζ`, and its associated group-like element is `K`. -/
theorem ribbon :
    (∀ v, Hopf.IsRibbonElement k (rMatrix ζ ℓ) v ↔ v = ribbonElement ζ ℓ) ∧
      Hopf.balancingElement k (rMatrix ζ ℓ) (ribbonElement ζ ℓ) = K ζ ℓ :=
  ⟨fun _ => ⟨ribbonElement_unique ζ ℓ, fun h => h ▸ isRibbonElement ζ ℓ⟩,
    balancingElement_eq ζ ℓ⟩

/-- The source's values `r^(±1) = ζ^(±2s(s+1))` on `V_{2s}`. -/
theorem ribbon_values (s : ℕ) (hs : 2 * s < ℓ) :
    simpleRep ζ ℓ (2 * s) hs (ribbonElement ζ ℓ) = (ζ : k) ^ (2 * s * (s + 1)) • 1 ∧
      simpleRep ζ ℓ (2 * s) hs (Ring.inverse (ribbonElement ζ ℓ)) =
        ((ζ : k) ^ (2 * s * (s + 1)))⁻¹ • 1 :=
  ⟨simpleRep_ribbonElement ζ ℓ s hs, simpleRep_inverse_ribbonElement ζ ℓ s hs⟩

/-- For `ℓ > 1` the ribbon element is not `1`. -/
theorem ribbonElement_ne_one (hℓ : 2 < ℓ) : ribbonElement ζ ℓ ≠ 1 := fun h => by
  have h2 := simpleRep_ribbonElement ζ ℓ 1 (by omega)
  rw [h, map_one] at h2
  have h3 := congrFun (LinearMap.congr_fun h2 fun _ => 1) 0
  simp at h3
  have h4 : ℓ ∣ 4 := (hζ.out.pow_eq_one_iff_dvd 4).mp (by linear_combination -h3)
  obtain ⟨t, ht⟩ := hodd.out
  have h5 : ℓ ≤ 4 := Nat.le_of_dvd (by norm_num) h4
  obtain rfl : ℓ = 3 := by omega
  omega

/-- For `ℓ > 1` the structure is not triangular: `R₂₁ R ≠ 1`. -/
theorem not_isTriangular (hℓ : 2 < ℓ) : ¬ Hopf.IsTriangular k (rMatrix ζ ℓ) := fun h => by
  refine ribbonElement_ne_one ζ ℓ hℓ
    (eq_one_of_central_of_isGroupLike ζ ℓ (ribbonElement_central ζ ℓ)
      ⟨counit_ribbonElement ζ ℓ, ?_⟩)
  have h2 := comul_ribbonElement_mul ζ ℓ
  rwa [h.flip_mul, mul_one] at h2

/-! ### The simple modules -/

/-- `V_n` is simple of dimension `n + 1`, and every simple module of that dimension is isomorphic
to it. -/
theorem simple_modules (n : ℕ) (hn : n < ℓ) :
    Hopf.IsIrreducibleRep (simpleRep ζ ℓ n hn) ∧ finrank k (Fin (n + 1) → k) = n + 1 ∧
      ∀ (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
        (ρ : SmallSlTwo ζ ℓ →ₐ[k] Module.End k V), Hopf.IsIrreducibleRep ρ →
        finrank k V = n + 1 →
          ∃ e : (Fin (n + 1) → k) ≃ₗ[k] V, ∀ a x, e (simpleRep ζ ℓ n hn a x) = ρ a (e x) :=
  ⟨isIrreducibleRep_simpleRep ζ ℓ n hn, Module.finrank_fin_fun k,
    fun _ _ _ _ ρ hρ hV => exists_linearEquiv_simpleRep ζ ℓ ρ hρ hn hV⟩

/-- The Casimir element `C = (ζ - ζ⁻¹) F E + (ζ K + ζ⁻¹ K⁻¹) / (ζ - ζ⁻¹)` acts on `V_n` by the
scalar `(ζ^(n+1) + ζ^(-n-1)) / (ζ - ζ⁻¹)`, the source's `b_i` for `n = 2i`. -/
theorem simpleRep_casimir_scalar (hℓ : 1 < ℓ) (n : ℕ) (hn : n < ℓ) :
    simpleRep ζ ℓ n hn (((ζ : k) - (ζ : k)⁻¹) • (F ζ ℓ * E ζ ℓ) + ((ζ : k) - (ζ : k)⁻¹)⁻¹ •
        ((ζ : k) • K ζ ℓ + (ζ : k)⁻¹ • K ζ ℓ ^ (ℓ - 1))) =
      (((ζ : k) ^ (n + 1) + ((ζ : k)⁻¹) ^ (n + 1)) / ((ζ : k) - (ζ : k)⁻¹)) • 1 :=
  (simpleRep_casimir ζ ℓ hℓ n hn).trans (by rw [casimirValue, div_eq_inv_mul])

open Polynomial in
open scoped Classical in
/-- The source's central elements `P_j`, `2j < ℓ`, polynomials in the Casimir element built from
the numbers `b_i`, separate the modules `V_{2i}`: the quantum trace, at `K`, of `P_j` in `V_{2i}`
is `[2i + 1]` for `i = j` and `0` otherwise. -/
theorem quantumTrace_centralProjection (hℓ : 1 < ℓ) (i j : ℕ) (hi : 2 * i < ℓ) (hj : 2 * j < ℓ) :
    let b : ℕ → k := fun m =>
      ((ζ : k) ^ (2 * m + 1) + ((ζ : k)⁻¹) ^ (2 * m + 1)) / ((ζ : k) - (ζ : k)⁻¹)
    let c : SmallSlTwo ζ ℓ := ((ζ : k) - (ζ : k)⁻¹) • (F ζ ℓ * E ζ ℓ) +
      ((ζ : k) - (ζ : k)⁻¹)⁻¹ • ((ζ : k) • K ζ ℓ + (ζ : k)⁻¹ • K ζ ℓ ^ (ℓ - 1))
    let φ : k[X] := ∏ m ∈ (Finset.range ℓ).filter (fun m => b m ≠ b j), (X - C (b m))
    let P : SmallSlTwo ζ ℓ := (φ.eval (b j))⁻¹ • aeval c φ -
      ((derivative φ).eval (b j) / φ.eval (b j) ^ 2) • ((c - algebraMap k _ (b j)) * aeval c φ)
    LinearMap.trace k (Fin (2 * i + 1) → k) (simpleRep ζ ℓ (2 * i) hi (K ζ ℓ * P)) =
      if i = j then balancedInt ζ (2 * (i : ℤ) + 1) else 0 := by
  intro b c φ P
  have hbm : ∀ m, b m = casimirValue ζ (2 * m) := fun m => div_eq_inv_mul _ _
  have hc : simpleRep ζ ℓ (2 * i) hi c = algebraMap k _ (b i) :=
    (simpleRep_casimir ζ ℓ hℓ (2 * i) hi).trans
      (by rw [← hbm, ← Algebra.algebraMap_eq_smul_one])
  have hφ : simpleRep ζ ℓ (2 * i) hi (aeval c φ) = algebraMap k _ (φ.eval (b i)) := by
    rw [← aeval_algHom_apply, hc, aeval_algebraMap_apply_eq_algebraMap_eval]
  have hP : simpleRep ζ ℓ (2 * i) hi P = (if i = j then (1 : k) else 0) • 1 := by
    simp only [P, map_sub, map_smul, map_mul, hc, hφ, AlgHom.commutes]
    simp only [Algebra.algebraMap_eq_smul_one, smul_smul, ← sub_smul, smul_one_mul]
    congr 1
    by_cases hij : i = j
    · subst hij
      have h0 : φ.eval (b i) ≠ 0 := by
        rw [eval_prod, Finset.prod_ne_zero_iff]
        intro m hm
        rw [eval_sub, eval_X, eval_C]
        exact sub_ne_zero.2 (Finset.mem_filter.1 hm).2.symm
      rw [if_pos rfl, sub_self, zero_mul, mul_zero, sub_zero, inv_mul_cancel₀ h0]
    · have hb : b i ≠ b j := fun h =>
        hij (casimirValue_injective ζ ℓ hℓ hi hj (by rw [← hbm, ← hbm, h]))
      have h0 : φ.eval (b i) = 0 := by
        rw [eval_prod]
        exact Finset.prod_eq_zero (i := i) (Finset.mem_filter.2
          ⟨Finset.mem_range.2 (by omega), hb⟩) (by simp)
      rw [if_neg hij, h0, mul_zero, mul_zero, mul_zero, sub_zero]
  rw [map_mul, hP, mul_smul_comm, mul_one, map_smul, trace_simpleRep_K, smul_eq_mul]
  split_ifs <;> simp

/-- `E` and `F` act on `V_n` as nilpotent maps of order exactly `n + 1`. -/
theorem simpleRep_nilpotency (n : ℕ) (hn : n < ℓ) :
    (simpleRep ζ ℓ n hn (E ζ ℓ ^ (n + 1)) = 0 ∧ simpleRep ζ ℓ n hn (E ζ ℓ ^ n) ≠ 0) ∧
      simpleRep ζ ℓ n hn (F ζ ℓ ^ (n + 1)) = 0 ∧ simpleRep ζ ℓ n hn (F ζ ℓ ^ n) ≠ 0 :=
  ⟨⟨simpleRep_E_pow_succ ζ ℓ n hn, simpleRep_E_pow_ne_zero ζ ℓ n hn⟩,
    simpleRep_F_pow_succ ζ ℓ n hn, simpleRep_F_pow_ne_zero ζ ℓ n hn⟩

/-- The quantum dimension of `V_n` is `[n + 1]`, for odd and for even `n`. -/
theorem simpleRep_quantum_dimension (n : ℕ) (hn : n < ℓ) :
    LinearMap.trace k (Fin (n + 1) → k) (simpleRep ζ ℓ n hn (K ζ ℓ)) =
      balancedInt ζ ((n + 1 : ℕ) : ℤ) :=
  trace_simpleRep_K_eq ζ ℓ n hn

/-- The source's Remark on `tr_q^V(x) = tr^V(K x)` for each `V = V_n`: it takes the same value on
`x y` and on `y S²(x)`. -/
theorem simpleRep_quantumTrace_cyclic (n : ℕ) (hn : n < ℓ) (x y : SmallSlTwo ζ ℓ) :
    LinearMap.trace k (Fin (n + 1) → k) (simpleRep ζ ℓ n hn (K ζ ℓ * (x * y))) =
      LinearMap.trace k (Fin (n + 1) → k) (simpleRep ζ ℓ n hn
        (K ζ ℓ * (y * HopfAlgebra.antipode k (HopfAlgebra.antipode k x)))) := by
  rw [antipode_antipode_eq ζ ℓ x]
  simp only [map_mul]
  rw [← mul_assoc (simpleRep ζ ℓ n hn (K ζ ℓ)) (simpleRep ζ ℓ n hn y), ← mul_assoc _ _
    (simpleRep ζ ℓ n hn (K ζ ℓ ^ (ℓ - 1))), LinearMap.trace_mul_comm k _
    (simpleRep ζ ℓ n hn (K ζ ℓ ^ (ℓ - 1)))]
  simp only [← mul_assoc, ← map_mul, K_pow_mul_K, one_mul]
  simp only [map_mul]
  rw [mul_assoc (simpleRep ζ ℓ n hn y), LinearMap.trace_mul_comm k (simpleRep ζ ℓ n hn y)]

/-- For `n + 1 < ℓ`, the source's range, no slip in one generator is a representation: one that
agrees with `V_n` on two of `E`, `F`, `K` is `V_n`, so no other sign, coefficient, weight or index
of the third satisfies the relations. -/
theorem simpleRep_rigid (n : ℕ) (hn : n + 1 < ℓ)
    (ρ : SmallSlTwo ζ ℓ →ₐ[k] Module.End k (Fin (n + 1) → k))
    (h : (ρ (K ζ ℓ) = simpleRep ζ ℓ n (by omega) (K ζ ℓ) ∧
        ρ (F ζ ℓ) = simpleRep ζ ℓ n (by omega) (F ζ ℓ)) ∨
      (ρ (K ζ ℓ) = simpleRep ζ ℓ n (by omega) (K ζ ℓ) ∧
        ρ (E ζ ℓ) = simpleRep ζ ℓ n (by omega) (E ζ ℓ)) ∨
      (ρ (E ζ ℓ) = simpleRep ζ ℓ n (by omega) (E ζ ℓ) ∧
        ρ (F ζ ℓ) = simpleRep ζ ℓ n (by omega) (F ζ ℓ))) :
    ρ = simpleRep ζ ℓ n (by omega) := by
  rcases h with ⟨hK, hF⟩ | ⟨hK, hE⟩ | ⟨hE, hF⟩
  exacts [eq_simpleRep_of_K_F ζ ℓ hn hK hF, eq_simpleRep_of_K_E ζ ℓ hn hK hE,
    eq_simpleRep_of_E_F ζ ℓ hn hE hF]

/-- For `n + 1 < ℓ`, slips of a single weight or index give no representation: if `F` is the shift
and `v_0` is a weight vector, then its weight is `ζ^n` and the module is `V_n`. -/
theorem simpleRep_determined (n : ℕ) (hn : n + 1 < ℓ)
    (ρ : SmallSlTwo ζ ℓ →ₐ[k] Module.End k (Fin (n + 1) → k)) (c : k)
    (hF : ρ (F ζ ℓ) = simpleRep ζ ℓ n (by omega) (F ζ ℓ))
    (hc : ρ (K ζ ℓ) (Pi.single 0 1) = c • Pi.single 0 1) :
    ρ = simpleRep ζ ℓ n (by omega) ∧ c = (ζ : k) ^ n := by
  have h := eq_simpleRep_of_F ζ ℓ hn hF hc
  refine ⟨h, ?_⟩
  have h0 := congrFun (hc.symm.trans (h ▸ simpleRep_K_single ζ ℓ n (by omega) 0)) 0
  simpa using h0

/-- Non-example: in dimension `n + 1 < ℓ` there is no representation with `F` the shift and highest
weight `ζ^m` for an `m` not congruent to `n` modulo `ℓ`, such as `n - 1`, `n + 1` or `-n`. -/
theorem not_exists_shifted_weight (n : ℕ) (hn : n + 1 < ℓ) (m : ℤ)
    (hm : ¬ (ℓ : ℤ) ∣ m - (n : ℤ)) :
    ¬ ∃ ρ : SmallSlTwo ζ ℓ →ₐ[k] Module.End k (Fin (n + 1) → k),
      ρ (F ζ ℓ) = simpleRep ζ ℓ n (by omega) (F ζ ℓ) ∧
        ρ (K ζ ℓ) (Pi.single 0 1) = (ζ : k) ^ m • Pi.single 0 1 := by
  rintro ⟨ρ, hF, hc⟩
  have h := (simpleRep_determined ζ ℓ n hn ρ _ hF hc).2
  refine hm ((hζ.out.zpow_eq_one_iff_dvd _).1 ?_)
  rw [zpow_sub₀ ζ.ne_zero, h, zpow_natCast, div_self (pow_ne_zero _ ζ.ne_zero)]

/-- `V_0` is the trivial module, the counit. -/
theorem simpleRep_trivial (h0 : 0 < ℓ) (x : SmallSlTwo ζ ℓ) :
    simpleRep ζ ℓ 0 h0 x = Coalgebra.counit (R := k) x • 1 :=
  simpleRep_zero_eq_counit ζ ℓ h0 x

omit hζ in
/-- A module of dimension `n + 1` that is not simple: for `0 < n` the counit, on `n + 1` vectors. -/
theorem not_isIrreducibleRep_counit (n : ℕ) (h0 : 0 < n) :
    ¬ Hopf.IsIrreducibleRep
      ((Algebra.ofId k (Module.End k (Fin (n + 1) → k))).comp (counitAlgHom ζ ℓ)) := by
  intro h
  have hW := h.2 (k ∙ (Pi.single 0 1 : Fin (n + 1) → k)) fun a x hx => by
    rw [AlgHom.comp_apply, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, Module.End.one_apply]
    exact Submodule.smul_mem _ _ hx
  rcases hW with hW | hW
  · simp at hW
  · have h1 := congrArg (fun W : Submodule k (Fin (n + 1) → k) => Module.finrank k W) hW
    simp only [finrank_top, Module.finrank_fin_fun] at h1
    rw [finrank_span_singleton (by simp)] at h1
    omega

/-- The Casimir element acts on every `V_n`, `n` odd or even, by the source's `b_i` for every
`i` with `2i ≡ n` modulo `ℓ`. -/
theorem simpleRep_casimir_node (hℓ : 1 < ℓ) (n i : ℕ) (hn : n < ℓ) (h : 2 * i ≡ n [MOD ℓ]) :
    simpleRep ζ ℓ n hn (((ζ : k) - (ζ : k)⁻¹) • (F ζ ℓ * E ζ ℓ) + ((ζ : k) - (ζ : k)⁻¹)⁻¹ •
        ((ζ : k) • K ζ ℓ + (ζ : k)⁻¹ • K ζ ℓ ^ (ℓ - 1))) =
      (((ζ : k) ^ (2 * i + 1) + ((ζ : k)⁻¹) ^ (2 * i + 1)) / ((ζ : k) - (ζ : k)⁻¹)) • 1 :=
  (simpleRep_casimir ζ ℓ hℓ n hn).trans (by
    rw [← centreNode_eq_casimirValue_of_modEq ζ ℓ h, centreNode, casimirValue, div_eq_inv_mul])

open Polynomial in
open scoped Classical in
/-- On every `V_n`, `n < ℓ`, the source's `N_j` and every `t N_j`, so `N'_j = T_j N_j`, act as
zero, so `tr_q^{V_n}(N_j) = tr_q^{V_n}(N'_j) = 0`; and `tr_q^{V_n}(P_j)` is `[n + 1]` when
`2j = n` or `2j + n + 2 = ℓ` and is `0` otherwise. -/
theorem quantumTrace_all_weights (hℓ : 1 < ℓ) (n j : ℕ) (hn : n < ℓ) (hj : 2 * j < ℓ) :
    let b : ℕ → k := fun m =>
      ((ζ : k) ^ (2 * m + 1) + ((ζ : k)⁻¹) ^ (2 * m + 1)) / ((ζ : k) - (ζ : k)⁻¹)
    let c : SmallSlTwo ζ ℓ := ((ζ : k) - (ζ : k)⁻¹) • (F ζ ℓ * E ζ ℓ) +
      ((ζ : k) - (ζ : k)⁻¹)⁻¹ • ((ζ : k) • K ζ ℓ + (ζ : k)⁻¹ • K ζ ℓ ^ (ℓ - 1))
    let φ : k[X] := ∏ m ∈ (Finset.range ℓ).filter (fun m => b m ≠ b j), (X - C (b m))
    let P : SmallSlTwo ζ ℓ := (φ.eval (b j))⁻¹ • aeval c φ -
      ((derivative φ).eval (b j) / φ.eval (b j) ^ 2) • ((c - algebraMap k _ (b j)) * aeval c φ)
    let N : SmallSlTwo ζ ℓ := (φ.eval (b j))⁻¹ • ((c - algebraMap k _ (b j)) * aeval c φ)
    (LinearMap.trace k (Fin (n + 1) → k) (simpleRep ζ ℓ n hn (K ζ ℓ * P)) =
        if 2 * j = n ∨ 2 * j + n + 2 = ℓ then balancedInt ζ ((n + 1 : ℕ) : ℤ) else 0) ∧
      ∀ t : SmallSlTwo ζ ℓ, simpleRep ζ ℓ n hn (t * N) = 0 ∧
        LinearMap.trace k (Fin (n + 1) → k) (simpleRep ζ ℓ n hn (K ζ ℓ * (t * N))) = 0 := by
  intro b c φ P N
  have hbm : b = centreNode ζ := funext fun _ => div_eq_inv_mul _ _
  have hP : P = centralP ζ ℓ j := by
    simp only [P, φ, hbm, (centralP_centralN_eq ζ ℓ j).1, centrePoly]; rfl
  have hN : N = centralN ζ ℓ j := by
    simp only [N, φ, hbm, (centralP_centralN_eq ζ ℓ j).2, centrePoly]; rfl
  obtain ⟨h1, h2, _⟩ := simpleRep_centralBasis ζ ℓ hℓ hn hj
  refine ⟨?_, fun t => ?_⟩
  · rw [hP, map_mul, h1, mul_smul_comm, mul_one, map_smul, trace_simpleRep_K_eq, smul_eq_mul]
    have hiff : halfWeight ℓ n = j ↔ (2 * j = n ∨ 2 * j + n + 2 = ℓ) := by
      obtain ⟨t, ht⟩ := hodd.out
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩ <;> simp [halfWeight] <;> omega
    simp only [hiff, ite_mul, one_mul, zero_mul]
  · have h0 : simpleRep ζ ℓ n hn (t * N) = 0 := by rw [hN, map_mul, h2, mul_zero]
    exact ⟨h0, by rw [map_mul, h0, mul_zero, map_zero]⟩

open Polynomial in
open scoped Classical in
/-- The products of the source's central elements, `2i, 2j < ℓ`:
`P_i P_j = δ_ij P_i`, `P_i N_j = δ_ij N_j`, `N_i N_j = 0`, and, for any `t` in the place of `T_j`,
the products with `t N_j`, among them those with `N'_j = T_j N_j`. -/
theorem centralBasis_products (hℓ : 1 < ℓ) (i j : ℕ) (hi : 2 * i < ℓ) (hj : 2 * j < ℓ) :
    let b : ℕ → k := fun m =>
      ((ζ : k) ^ (2 * m + 1) + ((ζ : k)⁻¹) ^ (2 * m + 1)) / ((ζ : k) - (ζ : k)⁻¹)
    let c : SmallSlTwo ζ ℓ := ((ζ : k) - (ζ : k)⁻¹) • (F ζ ℓ * E ζ ℓ) +
      ((ζ : k) - (ζ : k)⁻¹)⁻¹ • ((ζ : k) • K ζ ℓ + (ζ : k)⁻¹ • K ζ ℓ ^ (ℓ - 1))
    let φ : ℕ → k[X] := fun n =>
      ∏ m ∈ (Finset.range ℓ).filter (fun m => b m ≠ b n), (X - C (b m))
    let P : ℕ → SmallSlTwo ζ ℓ := fun n => ((φ n).eval (b n))⁻¹ • aeval c (φ n) -
      ((derivative (φ n)).eval (b n) / (φ n).eval (b n) ^ 2) •
        ((c - algebraMap k _ (b n)) * aeval c (φ n))
    let N : ℕ → SmallSlTwo ζ ℓ := fun n =>
      ((φ n).eval (b n))⁻¹ • ((c - algebraMap k _ (b n)) * aeval c (φ n))
    P i * P j = (if i = j then P i else 0) ∧ P i * N j = (if i = j then N j else 0) ∧
      N i * N j = 0 ∧ ∀ t t' : SmallSlTwo ζ ℓ,
        P i * (t * N j) = (if i = j then t * N j else 0) ∧ (t' * N i) * (t * N j) = 0 := by
  intro b c φ P N
  have hbm : b = centreNode ζ := funext fun _ => div_eq_inv_mul _ _
  have hφ : φ = centrePoly ζ ℓ := funext fun _ => by simp only [φ, centrePoly, hbm]
  have hP : P = centralP ζ ℓ := funext fun n => by
    simp only [P, hφ, hbm, (centralP_centralN_eq ζ ℓ n).1]; rfl
  have hN : N = centralN ζ ℓ := funext fun n => by
    simp only [N, hφ, hbm, (centralP_centralN_eq ζ ℓ n).2]; rfl
  simp only [hP, hN]
  refine ⟨centralP_mul_centralP ζ ℓ hℓ hi hj, centralP_mul_centralN ζ ℓ hℓ hi hj,
    centralN_mul_centralN ζ ℓ hℓ hi hj, fun t t' => ⟨?_, ?_⟩⟩
  · rw [← mul_assoc, centralP, (commute_aeval_casimir ζ ℓ hℓ _ t).eq, mul_assoc, ← centralP,
      centralP_mul_centralN ζ ℓ hℓ hi hj, mul_ite, mul_zero]
  · rw [mul_assoc, ← mul_assoc (centralN ζ ℓ i), centralN, (commute_aeval_casimir ζ ℓ hℓ _ t).eq,
      mul_assoc t, ← centralN, centralN_mul_centralN ζ ℓ hℓ hi hj, mul_zero, mul_zero]

/-- `∑ P_i = 1`, and the products of `N'_i = T_i N_i` with the others. -/
theorem centralBasis_sum (hℓ : 1 < ℓ) :
    ∑ i ∈ Finset.range ((ℓ + 1) / 2), centralP ζ ℓ i = 1 ∧
      ∀ i j : ℕ, 2 * i < ℓ → 2 * j < ℓ →
        centralP ζ ℓ i * centralN' ζ ℓ j = (if i = j then centralN' ζ ℓ j else 0) ∧
        centralN' ζ ℓ i * centralN ζ ℓ j = 0 ∧ centralN' ζ ℓ i * centralN' ζ ℓ j = 0 :=
  ⟨sum_centralP ζ ℓ hℓ, fun _ _ hi hj =>
    ⟨centralP_mul_centralN' ζ ℓ hℓ hi hj, centralN'_mul_centralN ζ ℓ hℓ hi hj⟩⟩

open Polynomial in
open scoped Classical in
/-- The source's `N_j`, `2j < ℓ`, and with them `t N_j`, so `N'_j = T_j N_j`, act as zero on every
`V_{2i}`, so their quantum traces vanish. -/
theorem quantumTrace_centralNilpotent (hℓ : 1 < ℓ) (i j : ℕ) (hi : 2 * i < ℓ)
    (hj : 2 * j < ℓ) :
    let b : ℕ → k := fun m =>
      ((ζ : k) ^ (2 * m + 1) + ((ζ : k)⁻¹) ^ (2 * m + 1)) / ((ζ : k) - (ζ : k)⁻¹)
    let c : SmallSlTwo ζ ℓ := ((ζ : k) - (ζ : k)⁻¹) • (F ζ ℓ * E ζ ℓ) +
      ((ζ : k) - (ζ : k)⁻¹)⁻¹ • ((ζ : k) • K ζ ℓ + (ζ : k)⁻¹ • K ζ ℓ ^ (ℓ - 1))
    let φ : k[X] := ∏ m ∈ (Finset.range ℓ).filter (fun m => b m ≠ b j), (X - C (b m))
    let N : SmallSlTwo ζ ℓ := (φ.eval (b j))⁻¹ • ((c - algebraMap k _ (b j)) * aeval c φ)
    ∀ t : SmallSlTwo ζ ℓ, simpleRep ζ ℓ (2 * i) hi (t * N) = 0 ∧
      LinearMap.trace k (Fin (2 * i + 1) → k)
        (simpleRep ζ ℓ (2 * i) hi (K ζ ℓ * (t * N))) = 0 := by
  intro b c φ N t
  have hbm : b = centreNode ζ := funext fun _ => div_eq_inv_mul _ _
  have hN : N = centralN ζ ℓ j := by
    simp only [N, φ, hbm, (centralP_centralN_eq ζ ℓ j).2, centrePoly]; rfl
  have h0 : simpleRep ζ ℓ (2 * i) hi (t * N) = 0 := by
    rw [hN, map_mul, (simpleRep_centralN ζ ℓ hℓ hi hj).2.1, mul_zero]
  exact ⟨h0, by rw [map_mul, h0, mul_zero, map_zero]⟩

open Polynomial in
open scoped Classical in
/-- The source's formula for `r^(±1)` in the basis `P_i`, `N_i`, `N'_i = T_i N_i` of the centre,
`r^(±1) = ∑ ζ^(±2i(i+1)) (P_i ± (2i+1-ℓ)/[2i+1] N_i ± ℓ/[2i+1] N'_i)`, with `x / 0 = 0`, in
characteristic other than `2`. -/
theorem ribbon_centralBasis (hℓ : 1 < ℓ) (h2 : (2 : k) ≠ 0) :
    let b : ℕ → k := fun m =>
      ((ζ : k) ^ (2 * m + 1) + ((ζ : k)⁻¹) ^ (2 * m + 1)) / ((ζ : k) - (ζ : k)⁻¹)
    let c : SmallSlTwo ζ ℓ := ((ζ : k) - (ζ : k)⁻¹) • (F ζ ℓ * E ζ ℓ) +
      ((ζ : k) - (ζ : k)⁻¹)⁻¹ • ((ζ : k) • K ζ ℓ + (ζ : k)⁻¹ • K ζ ℓ ^ (ℓ - 1))
    let φ : ℕ → k[X] := fun n =>
      ∏ m ∈ (Finset.range ℓ).filter (fun m => b m ≠ b n), (X - C (b m))
    let P : ℕ → SmallSlTwo ζ ℓ := fun n => ((φ n).eval (b n))⁻¹ • aeval c (φ n) -
      ((derivative (φ n)).eval (b n) / (φ n).eval (b n) ^ 2) •
        ((c - algebraMap k _ (b n)) * aeval c (φ n))
    let N : ℕ → SmallSlTwo ζ ℓ := fun n =>
      ((φ n).eval (b n))⁻¹ • ((c - algebraMap k _ (b n)) * aeval c (φ n))
    let T : ℕ → SmallSlTwo ζ ℓ := fun n => ∑ m ∈ Finset.Icc (n + 1) (ℓ - 1 - n),
      (ℓ : k)⁻¹ • ∑ t ∈ Finset.Icc 1 ℓ, (ζ : k) ^ (2 * t * m) • K ζ ℓ ^ t
    let u : ℕ → k := fun n =>
      (((2 * n + 1 : ℕ) : k) - (ℓ : k)) / balancedInt ζ (2 * (n : ℤ) + 1)
    let v : ℕ → k := fun n => (ℓ : k) / balancedInt ζ (2 * (n : ℤ) + 1)
    ribbonElement ζ ℓ = ∑ n ∈ Finset.range ((ℓ + 1) / 2), (ζ : k) ^ (2 * n * (n + 1)) •
          (P n + u n • N n + v n • (T n * N n)) ∧
      Ring.inverse (ribbonElement ζ ℓ) = ∑ n ∈ Finset.range ((ℓ + 1) / 2),
        ((ζ : k) ^ (2 * n * (n + 1)))⁻¹ • (P n - u n • N n - v n • (T n * N n)) := by
  intro b c φ P N T u v
  have : NeZero ℓ := ⟨(order_pos ℓ).ne'⟩
  have hbm : b = centreNode ζ := funext fun _ => div_eq_inv_mul _ _
  have hφ : φ = centrePoly ζ ℓ := funext fun _ => by simp only [φ, centrePoly, hbm]
  have hP : P = centralP ζ ℓ := funext fun n => by
    simp only [P, hφ, hbm, (centralP_centralN_eq ζ ℓ n).1]; rfl
  have hN : N = centralN ζ ℓ := funext fun n => by
    simp only [N, hφ, hbm, (centralP_centralN_eq ζ ℓ n).2]; rfl
  have hT : ∀ n, T n * centralN ζ ℓ n = centralN' ζ ℓ n := fun n => by
    rw [centralN', cartanSum_eq]
  have hu : ∀ n, u n = (2 * (n : k) + 1 - (ℓ : k)) / balancedInt ζ (2 * (n : ℤ) + 1) := fun n => by
    simp [u]
  simp only [hP, hN, hT, hu]
  exact ⟨ribbonElement_eq_sum ζ ℓ hℓ h2, inverse_ribbonElement_eq_sum ζ ℓ hℓ h2⟩

omit hodd hζ in
/-- A module that is not simple: the zero module. -/
theorem not_isIrreducibleRep_zero {ρ : SmallSlTwo ζ ℓ →ₐ[k] Module.End k (Fin 0 → k)} :
    ¬ Hopf.IsIrreducibleRep ρ := fun h =>
  (not_nontrivial_iff_subsingleton.mpr inferInstance) h.1

/-- The highest weight of `V_n` is `ζ^n`, and `E F` acts on it by `[n]`. -/
theorem simpleRep_highest (n : ℕ) (h0 : 0 < n) (hn : n < ℓ) :
    simpleRep ζ ℓ n hn (K ζ ℓ) (Pi.single ⟨0, by omega⟩ 1) =
        (ζ : k) ^ n • Pi.single ⟨0, by omega⟩ 1 ∧
      simpleRep ζ ℓ n hn (E ζ ℓ * F ζ ℓ) (Pi.single ⟨0, by omega⟩ 1) =
        balancedInt ζ (n : ℤ) • Pi.single ⟨0, by omega⟩ 1 := by
  refine ⟨?_, ?_⟩
  · rw [simpleRep_K_single]; simp
  · rw [map_mul, Module.End.mul_apply, simpleRep_F_single ζ ℓ n hn 0 (by omega),
      simpleRep_E_single_succ ζ ℓ n hn 0 (by omega)]
    simp [eWeight, balancedInt]

/-! ### The quantum trace in `ω` -/

/-- The values on `1` and `r^(±1)`, and the twisted trace property. -/
theorem omegaTrace_values :
    omegaTrace ζ ℓ 1 = ∑ i ∈ Finset.range ((ℓ - 1) / 2), balancedInt ζ (2 * (i : ℤ) + 1) ^ 2 ∧
      omegaTrace ζ ℓ (ribbonElement ζ ℓ) = ∑ i ∈ Finset.range ((ℓ - 1) / 2),
        (ζ : k) ^ (2 * i * (i + 1)) * balancedInt ζ (2 * (i : ℤ) + 1) ^ 2 ∧
      omegaTrace ζ ℓ (Ring.inverse (ribbonElement ζ ℓ)) = ∑ i ∈ Finset.range ((ℓ - 1) / 2),
        ((ζ : k) ^ (2 * i * (i + 1)))⁻¹ * balancedInt ζ (2 * (i : ℤ) + 1) ^ 2 ∧
      ∀ x y, omegaTrace ζ ℓ (x * y) =
        omegaTrace ζ ℓ (y * HopfAlgebra.antipode k (HopfAlgebra.antipode k x)) :=
  ⟨omegaTrace_one ζ ℓ, omegaTrace_ribbonElement ζ ℓ, omegaTrace_inverse_ribbonElement ζ ℓ,
    omegaTrace_mul ζ ℓ⟩

/-- The weight of `tr_q^ω` is the pivotal element `u r⁻¹ = K`, and `tr_q^ω` is invariant under
the left adjoint action, so that it factors through the coinvariants of the algebra. -/
theorem omegaTrace_factors :
    Hopf.balancingElement k (rMatrix ζ ℓ) (ribbonElement ζ ℓ) = K ζ ℓ ∧
      Hopf.IsPivotalElem k (Hopf.balancingElement k (rMatrix ζ ℓ) (ribbonElement ζ ℓ)) ∧
      Hopf.IsAdInvariant k (omegaTrace ζ ℓ) := by
  have hK : Hopf.IsPivotalElem k (K ζ ℓ) :=
    { isGroupLikeElem := ⟨counit_K ζ ℓ, comul_K ζ ℓ⟩
      antipode_antipode := fun x => by rw [antipode_antipode_eq, antipode_K] }
  refine ⟨balancingElement_eq ζ ℓ, (balancingElement_eq ζ ℓ).symm ▸ hK, fun x y => ?_⟩
  simp only [omegaTrace, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum,
    (hK.isAdInvariant_quantumCharacter _) x y]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The weight `K⁻¹` of the source's footnote belongs to the opposite coproduct: the automorphism
that exchanges `E` with `F` and `K` with `K⁻¹` reverses the coproduct, and turns `tr_q^ω` into the
same sum of traces weighted by `K⁻¹`. -/
theorem omegaTrace_exchange :
    ∃ θ : SmallSlTwo ζ ℓ ≃ₐ[k] SmallSlTwo ζ ℓ,
      (θ (E ζ ℓ) = F ζ ℓ ∧ θ (F ζ ℓ) = E ζ ℓ ∧ θ (K ζ ℓ) = K ζ ℓ ^ (ℓ - 1)) ∧
      (∀ x, Coalgebra.comul (R := k) (θ x) = TensorProduct.comm k _ _
        (TensorProduct.map θ.toLinearMap θ.toLinearMap (Coalgebra.comul (R := k) x))) ∧
      ∀ x, omegaTrace ζ ℓ (θ x) = ∑ i : Fin ((ℓ - 1) / 2), balancedInt ζ (2 * (i : ℤ) + 1) *
        LinearMap.trace k (Fin (2 * (i : ℕ) + 1) → k)
          (simpleRep ζ ℓ (2 * (i : ℕ)) (by have := i.isLt; omega) (K ζ ℓ ^ (ℓ - 1) * x)) := by
  let t : SmallSlTwo ζ ℓ →ₐ[k] SmallSlTwo ζ ℓ :=
    lift (F ζ ℓ) (E ζ ℓ) (K ζ ℓ ^ (ℓ - 1)) (by rw [← pow_mul, mul_comm, pow_mul, K_pow, one_pow])
      (F_pow ζ ℓ) (E_pow ζ ℓ) (Kinv_mul_F ζ ℓ) (Kinv_mul_E ζ ℓ)
      (by rw [K_pow_sub_one_pow, ← neg_sub (E ζ ℓ * F ζ ℓ), E_mul_F_sub, ← smul_neg, neg_sub])
  have tE : t (E ζ ℓ) = F ζ ℓ := lift_E ..
  have tF : t (F ζ ℓ) = E ζ ℓ := lift_F ..
  have tK : t (K ζ ℓ) = K ζ ℓ ^ (ℓ - 1) := lift_K ..
  have htt : t.comp t = AlgHom.id k _ := algHom_ext ζ ℓ (by simp [tE, tF]) (by simp [tE, tF])
    (by simp [tK, K_pow_sub_one_pow])
  let θ : SmallSlTwo ζ ℓ ≃ₐ[k] SmallSlTwo ζ ℓ := AlgEquiv.ofAlgHom t t htt htt
  have hθ : ∀ x, θ x = t x := fun _ => rfl
  refine ⟨θ, ⟨tE, tF, tK⟩, fun x => ?_, fun x => ?_⟩
  · have h : (Bialgebra.comulAlgHom k (SmallSlTwo ζ ℓ)).comp t =
        ((Algebra.TensorProduct.comm k _ _).toAlgHom.comp (Algebra.TensorProduct.map t t)).comp
          (Bialgebra.comulAlgHom k (SmallSlTwo ζ ℓ)) :=
      algHom_ext ζ ℓ
        (by simp [tE, tK, comul_E, comul_F, add_comm])
        (by simp [tF, tK, comul_E, comul_F, K_pow_sub_one_pow, add_comm])
        (by simp [tK, comul_K])
    exact DFunLike.congr_fun h x
  · rw [omegaTrace_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have hi : 2 * (i : ℕ) < ℓ := by omega
    have hirr : Hopf.IsIrreducibleRep ((simpleRep ζ ℓ (2 * (i : ℕ)) hi).comp t) := by
      refine ⟨inferInstance, fun W hW => (isIrreducibleRep_simpleRep ζ ℓ _ hi).2 W fun a y hy => ?_⟩
      have := hW (t a) y hy
      rwa [AlgHom.comp_apply, ← AlgHom.comp_apply t t, htt, AlgHom.id_apply] at this
    obtain ⟨e, he⟩ := exists_linearEquiv_simpleRep ζ ℓ _ hirr hi (Module.finrank_fin_fun k)
    have hc : K ζ ℓ * θ x = t (K ζ ℓ ^ (ℓ - 1) * x) := by
      rw [map_mul, map_pow, tK, K_pow_sub_one_pow, hθ]
    rw [hc, ← LinearMap.trace_conj' (simpleRep ζ ℓ (2 * (i : ℕ)) hi (K ζ ℓ ^ (ℓ - 1) * x)) e]
    congr 1
    refine LinearMap.ext fun v => ?_
    rw [LinearEquiv.conj_apply_apply, he, LinearEquiv.apply_symm_apply, AlgHom.comp_apply]

end General

section Small

variable {k : Type*} [Field k] (ζ : kˣ)

/-- The quantum integers `[2] = ζ + ζ⁻¹` and `[3] = ζ² + 1 + ζ⁻²`. -/
theorem balancedInt_two_three :
    balancedInt ζ 2 = (ζ : k) + (ζ : k)⁻¹ ∧
      balancedInt ζ 3 = (ζ : k) ^ 2 + 1 + ((ζ : k) ^ 2)⁻¹ := by
  constructor
  · simp [balancedInt, show (2 : ℤ).sign = 1 from rfl, Finset.sum_range_succ]
  · simp [balancedInt, show (3 : ℤ).sign = 1 from rfl, Finset.sum_range_succ]

/-- Example of the source's kind: for a primitive fifth root of unity in `ℂ` the module `V_3` of
odd weight is simple of dimension `4`, the trace of `K` on it is `[4] = -1`, and `E³ ≠ 0` on it. -/
theorem simpleRep_three_five :
    ∃ (ζ : ℂˣ) (_ : Fact (Odd (5 : ℕ))) (_ : Fact (IsPrimitiveRoot (ζ : ℂ) 5)),
      Hopf.IsIrreducibleRep (simpleRep ζ 5 3 (by norm_num)) ∧
        LinearMap.trace ℂ (Fin 4 → ℂ) (simpleRep ζ 5 3 (by norm_num) (K ζ 5)) = -1 ∧
        simpleRep ζ 5 3 (by norm_num) (E ζ 5 ^ 3) ≠ 0 := by
  obtain ⟨ζ, h5, hp⟩ := exists_parameter (show Odd 5 by decide)
  refine ⟨ζ, h5, hp, isIrreducibleRep_simpleRep ζ 5 3 _, ?_,
    simpleRep_E_pow_ne_zero ζ 5 3 _⟩
  rw [trace_simpleRep_K_eq ζ 5 3]
  have hd := sub_inv_ne_zero ζ 5 (by norm_num)
  refine mul_right_cancel₀ hd ?_
  have h := balancedInt_natCast_mul_sub ζ (3 + 1)
  rw [Units.val_inv_eq_inv_val] at h
  rw [h, show (ζ : ℂ) ^ (3 + 1) = (ζ : ℂ)⁻¹ from
    (inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact hp.out.pow_eq_one)).symm, inv_pow,
    show (ζ : ℂ) ^ (3 + 1) = (ζ : ℂ)⁻¹ from
    (inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact hp.out.pow_eq_one)).symm, inv_inv]
  ring

/-- For `ℓ = 3` the quantum trace in `ω = V_0` is the counit. -/
theorem omegaTrace_three [Fact (Odd (3 : ℕ))] [Fact (IsPrimitiveRoot (ζ : k) 3)]
    (x : SmallSlTwo ζ 3) : omegaTrace ζ 3 x = Coalgebra.counit (R := k) x :=
  omegaTrace_eq_counit x

/-- Value at `ℓ = 3`, where the coefficient of `F² ⊗ E²` is seen: the entry of `R_ζ` from
`v_0 ⊗ v_2` to `v_2 ⊗ v_0` in `V_2 ⊗ V_2` is `3 ζ`. -/
theorem rMatrix_value_three [Fact (Odd (3 : ℕ))] [hζ : Fact (IsPrimitiveRoot (ζ : k) 3)] :
    LinearMap.mul' k k (TensorProduct.map
        (LinearMap.proj (2 : Fin 3) ∘ₗ LinearMap.applyₗ (Pi.single (0 : Fin 3) (1 : k)) ∘ₗ
          (simpleRep ζ 3 2 (by norm_num)).toLinearMap)
        (LinearMap.proj (0 : Fin 3) ∘ₗ LinearMap.applyₗ (Pi.single (2 : Fin 3) (1 : k)) ∘ₗ
          (simpleRep ζ 3 2 (by norm_num)).toLinearMap)
        (rMatrix ζ 3)) = 3 * (ζ : k) := by
  have hp : IsPrimitiveRoot (ζ : k) 3 := Fact.out
  have hE : simpleRep ζ 3 2 (by norm_num) (E ζ 3) = Matrix.toLin' (eMatrix ζ 2) := by
    rw [simpleRep, AlgHom.comp_apply, lift_E]; rfl
  have hF : simpleRep ζ 3 2 (by norm_num) (F ζ 3) = Matrix.toLin' (fMatrix 2) := by
    rw [simpleRep, AlgHom.comp_apply, lift_F]; rfl
  have hK : simpleRep ζ 3 2 (by norm_num) (K ζ 3) = Matrix.toLin' (kMatrix ζ 2) := by
    rw [simpleRep, AlgHom.comp_apply, lift_K]; rfl
  have h0 : (ζ : k) ≠ 0 := ζ.ne_zero
  have hΦ : (ζ : k) ^ 2 + ζ + 1 = 0 := by
    have h := hp.geom_sum_eq_zero (by norm_num)
    simp [Finset.sum_range_succ] at h
    linear_combination h
  have hinv : (ζ : k)⁻¹ = (ζ : k) ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← hp.pow_eq_one]; ring)
  have h3 : (3 : k) ≠ 0 := by
    intro h
    have : NeZero ((3 : ℕ) : k) := hp.neZero'
    exact this.out (by exact_mod_cast h)
  have hb2 : balancedInt ζ 2 = -1 := by
    have : balancedInt ζ 2 = (ζ : k) + (ζ : k)⁻¹ := by
      simp [balancedInt, show (2 : ℤ).sign = 1 from rfl, Finset.sum_range_succ]
    rw [this, hinv]
    linear_combination hΦ
  have hb1 : balancedInt ζ 1 = 1 := by simp [balancedInt]
  have hq : ∀ m, QuantumGroup.qFactorial ζ m = balancedFactorial ζ m := fun _ => rfl
  have hf : QuantumGroup.qFactorial ζ 2 = -1 ∧ QuantumGroup.qFactorial ζ 1 = 1 ∧
      QuantumGroup.qFactorial ζ 0 = 1 := by
    simp [hq, balancedFactorial, Finset.prod_range_succ, hb1, hb2]
  simp only [rMatrix, Finset.sum_mul, Finset.smul_sum, Finset.mul_sum, map_sum, smul_smul,
    smul_mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, map_smul, TensorProduct.map_tmul,
    LinearMap.mul'_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, map_pow,
    LinearMap.applyₗ_apply_apply, Module.End.mul_apply, hE, hF, hK]
  simp [Finset.sum_range_succ, pow_succ, Module.End.mul_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, eMatrix, fMatrix, kMatrix, Matrix.diagonal, eWeight, hb1, hb2,
    hf.1, hf.2.1, hf.2.2, hinv]
  field_simp
  linear_combination ((-10) + (12) * (ζ : k) ^ 1 + (-4) * (ζ : k) ^ 2 + (-6) * (ζ : k) ^ 3
    + (7) * (ζ : k) ^ 4 + (3) * (ζ : k) ^ 5 + (-12) * (ζ : k) ^ 6 + (9) * (ζ : k) ^ 7
    + (ζ : k) ^ 8 + (-6) * (ζ : k) ^ 9 + (3) * (ζ : k) ^ 10 + (3) * (ζ : k) ^ 11
    + (-7) * (ζ : k) ^ 12 + (6) * (ζ : k) ^ 13 + (-1) * (ζ : k) ^ 14 + (-3) * (ζ : k) ^ 15
    + (3) * (ζ : k) ^ 16 + (-3) * (ζ : k) ^ 18 + (3) * (ζ : k) ^ 19
    + (-1) * (ζ : k) ^ 20) * hΦ

/-- Value at `ℓ = 5`: `tr_q^ω(1) = 1 + (ζ² + 1 + ζ⁻²)²`. -/
theorem omegaTrace_one_five [Fact (Odd (5 : ℕ))] [Fact (IsPrimitiveRoot (ζ : k) 5)] :
    omegaTrace ζ 5 1 = 1 + ((ζ : k) ^ 2 + 1 + ((ζ : k) ^ 2)⁻¹) ^ 2 := by
  rw [omegaTrace_one, show ((5 : ℕ) - 1) / 2 = 2 from rfl, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp [(balancedInt_two_three ζ).2, show balancedInt ζ (1 : ℤ) = 1 by simp [balancedInt]]

/-- Value at `ℓ = 5`, where the weight `K` is seen:
`tr_q^ω(E F) = [3] [2] (ζ² + 1)`, with `[2] = ζ + ζ⁻¹`, and not `[3] [2] (ζ⁻² + 1)`. -/
theorem omegaTrace_E_mul_F_five [Fact (Odd (5 : ℕ))] [Fact (IsPrimitiveRoot (ζ : k) 5)] :
    omegaTrace ζ 5 (E ζ 5 * F ζ 5) =
        ((ζ : k) ^ 2 + 1 + ((ζ : k) ^ 2)⁻¹) * ((ζ : k) + (ζ : k)⁻¹) * ((ζ : k) ^ 2 + 1) ∧
      omegaTrace ζ 5 (E ζ 5 * F ζ 5) ≠
        ((ζ : k) ^ 2 + 1 + ((ζ : k) ^ 2)⁻¹) * ((ζ : k) + (ζ : k)⁻¹) *
          (((ζ : k) ^ 2)⁻¹ + 1) := by
  have hp : IsPrimitiveRoot (ζ : k) 5 := Fact.out
  have hv : omegaTrace ζ 5 (E ζ 5 * F ζ 5) =
      ((ζ : k) ^ 2 + 1 + ((ζ : k) ^ 2)⁻¹) * ((ζ : k) + (ζ : k)⁻¹) * ((ζ : k) ^ 2 + 1) := by
    rw [omegaTrace_apply]
    change ∑ i : Fin 2, _ = _
    rw [Fin.sum_univ_two]
    rw [LinearMap.trace_eq_matrix_trace k (Pi.basisFun k (Fin (2 * ((0 : Fin 2) : ℕ) + 1))),
      LinearMap.trace_eq_matrix_trace k (Pi.basisFun k (Fin (2 * ((1 : Fin 2) : ℕ) + 1)))]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_repr,
      Pi.basisFun_apply, map_mul, Module.End.mul_apply, simpleRep_K_apply, simpleRep_E_apply,
      simpleRep_F_apply]
    simp [Fin.sum_univ_succ, eWeight, (balancedInt_two_three ζ).1, (balancedInt_two_three ζ).2,
      show balancedInt ζ (1 : ℤ) = 1 by simp [balancedInt]]
    ring
  refine ⟨hv, fun h => ?_⟩
  rw [hv] at h
  have h4 : (ζ : k) ^ 4 ≠ 1 := hp.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have h2 : (ζ : k) + (ζ : k)⁻¹ ≠ 0 := fun h0 => h4 <| by
    field_simp at h0
    linear_combination ((ζ : k) ^ 2 - 1) * h0
  have h3 : (ζ : k) ^ 2 + 1 + ((ζ : k) ^ 2)⁻¹ ≠ 0 := fun h0 => by
    field_simp at h0
    exact hp.pow_ne_one_of_pos_of_lt (show (1 : ℕ) ≠ 0 by norm_num) (by norm_num)
      (by linear_combination ((ζ : k) ^ 2 - 1) * h0 - (ζ : k) * hp.pow_eq_one)
  have h5 := mul_left_cancel₀ (mul_ne_zero h3 h2) h
  refine h4 ?_
  field_simp at h5
  linear_combination h5

/-- Non-example at `ℓ = 5`: the same sum weighted by `K⁻¹` is not invariant under the adjoint
action, since at `E ▷ F = (1 - K⁻²) / (ζ - ζ⁻¹)` it does not vanish. -/
theorem not_isAdInvariant_weight_inverse_five [Fact (Odd (5 : ℕ))]
    [Fact (IsPrimitiveRoot (ζ : k) 5)] :
    ¬ Hopf.IsAdInvariant k (∑ i : Fin 2, balancedInt ζ (2 * (i : ℤ) + 1) •
      Hopf.quantumCharacter (simpleRep ζ 5 (2 * (i : ℕ)) (by have := i.isLt; omega))
        (K ζ 5 ^ 4)) := by
  intro h
  have hp : IsPrimitiveRoot (ζ : k) 5 := Fact.out
  have h0 : (ζ : k) ≠ 0 := ζ.ne_zero
  have h4 : (ζ : k) ^ 4 ≠ 1 := hp.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have hd : ((ζ : k) - (ζ : k)⁻¹)⁻¹ ≠ 0 := inv_ne_zero (sub_inv_ne_zero ζ 5 (by norm_num))
  have hx : E ζ 5 * F ζ 5 * K ζ 5 ^ 4 + F ζ 5 * -(E ζ 5 * K ζ 5 ^ 4) =
      ((ζ : k) - (ζ : k)⁻¹)⁻¹ • (1 - K ζ 5 ^ 3) := by
    rw [mul_neg, ← mul_assoc, ← sub_eq_add_neg, ← sub_mul, E_mul_F_sub, smul_mul_assoc, sub_mul,
      show (5 : ℕ) - 1 = 4 from rfl, ← pow_add, ← pow_succ', K_pow,
      show K ζ 5 ^ (4 + 4) = K ζ 5 ^ 3 by
        rw [show 4 + 4 = 5 + 3 from rfl, pow_add, K_pow, one_mul]]
  have h1 := h (E ζ 5) (F ζ 5)
  rw [Hopf.adjoint_of_comul_eq (comul_E ζ 5), counit_E, zero_mul, antipode_K, antipode_E,
    show (5 : ℕ) - 1 = 4 from rfl, hx, map_smul, smul_eq_mul, mul_eq_zero, or_iff_right hd,
    map_sub] at h1
  simp only [Fin.sum_univ_two, LinearMap.add_apply, LinearMap.smul_apply,
    Hopf.quantumCharacter_apply', mul_one] at h1
  rw [← pow_add, show 4 + 3 = 5 + 2 from rfl, pow_add, K_pow, one_mul] at h1
  rw [LinearMap.trace_eq_matrix_trace k (Pi.basisFun k (Fin (2 * ((0 : Fin 2) : ℕ) + 1))),
    LinearMap.trace_eq_matrix_trace k (Pi.basisFun k (Fin (2 * ((0 : Fin 2) : ℕ) + 1))),
    LinearMap.trace_eq_matrix_trace k (Pi.basisFun k (Fin (2 * ((1 : Fin 2) : ℕ) + 1))),
    LinearMap.trace_eq_matrix_trace k (Pi.basisFun k (Fin (2 * ((1 : Fin 2) : ℕ) + 1)))] at h1
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_repr,
    Pi.basisFun_apply, pow_succ, pow_zero, one_mul, map_mul, Module.End.mul_apply,
    simpleRep_K_apply] at h1
  simp [Fin.sum_univ_succ, (balancedInt_two_three ζ).2,
    show balancedInt ζ (1 : ℤ) = 1 by simp [balancedInt]] at h1
  field_simp at h1
  rw [mul_zero] at h1
  have h5 := hp.pow_eq_one
  rcases mul_eq_zero.1 h1 with hA | hB
  · exact hp.pow_ne_one_of_pos_of_lt (show (1 : ℕ) ≠ 0 by norm_num) (by norm_num)
      (by linear_combination ((ζ : k) ^ 2 - 1) * hA - (ζ : k) * h5)
  · have hB' : ((ζ : k) - 1) * (((ζ : k) - 1) * ((ζ : k) + 1)) = 0 := by
      linear_combination -(ζ : k) * hB +
        ((ζ : k) ^ 12 - (ζ : k) ^ 8 + (ζ : k) ^ 7 - (ζ : k) ^ 3 + (ζ : k) ^ 2 - 1) * h5
    rcases mul_eq_zero.1 hB' with h | h'
    · exact hp.ne_one (by norm_num) (sub_eq_zero.1 h)
    · rcases mul_eq_zero.1 h' with h | h
      · exact hp.ne_one (by norm_num) (sub_eq_zero.1 h)
      · exact h4 (by linear_combination ((ζ : k) ^ 3 - (ζ : k) ^ 2 + (ζ : k) - 1) * h)

end Small

end QuantumGroup.SmallSlTwo.Sanity
