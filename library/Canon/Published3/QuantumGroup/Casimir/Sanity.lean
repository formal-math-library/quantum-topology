/-
Tests for the quantum Casimir operator.
-/
import Canon.Published3.QuantumGroup.Casimir
import Canon.QuantumGroup.Verma
import Canon.Lemmas.Links3.QuantumGroup.Casimir
import Canon.Lemmas.Links3.QuantumGroup.SingularVector
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.Hopf

/-!
# The quantum Casimir operator, tested

* Verma modules, and all highest weight modules, are positively bounded; the quantum group as a
  module over itself is not.
* The operator fixes the vectors killed by all the `E_i`, commutes with the torus and satisfies
  `K_i Ω E_i = K_i⁻¹ E_i Ω` and `Ω F_i = F_i K_i Ω K_i`.  On a highest weight module it is the only
  linear map that fixes the generator and satisfies the last rule.
* Its values: `Ω F_i x = v^(2 ⟨λ, α_i⟩) F_i Ω x` for a vector `x` of weight `λ`.
* Composed with an operator that undoes the powers of the `K_i`, it commutes with the quantum group.
-/

namespace Published3.QuantumGroup.CasimirSanity

open _root_.QuantumGroup

section Bounded

variable {I : Type*} {C : CartanDatum I} {Λ : Type*} [AddCommGroup Λ] {R : LatticeDatum C Λ}
variable {k : Type*} [Field k] {q : kˣ}

/-- A highest weight module is positively bounded. -/
theorem isPositivelyBounded_of_isHighestWeightModule {M : Type*} [AddCommGroup M] [Module k M]
    [Module (Uq k q R) M] [IsScalarTower k (Uq k q R) M] {wt : Λ →+ ℤ}
    (h : IsHighestWeightModule q R M wt) : IsPositivelyBounded q R M := by
  obtain ⟨v, hv, hspan⟩ := h
  exact isPositivelyBounded_of_span hv.2.1 hv.2.2 hspan

/-- Verma modules are positively bounded. -/
theorem isPositivelyBounded_vermaModule (wt : Λ →+ ℤ) :
    IsPositivelyBounded q R (VermaModuleB q R wt) :=
  isPositivelyBounded_of_span (K_smul_vermaVac q R wt) (E_smul_vermaVac q R wt)
    (span_vermaVac q R wt)

/-- The quantum group, as a module over itself, is not positively bounded: no power of `E_i` kills
the unit. -/
theorem not_isPositivelyBounded_self [Nonempty I] : ¬ IsPositivelyBounded q R (Uq k q R) := by
  classical
  intro h
  obtain ⟨i⟩ := ‹Nonempty I›
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => Finsupp.single i n)
    (Finsupp.single_injective i) (fun n => ?_) (h 1)
  refine ⟨List.replicate n i, ?_, ?_⟩
  · induction n with
    | zero => rw [List.replicate_zero, LusztigFree.weight_nil, Finsupp.single_zero]
    | succ n ih =>
      rw [List.replicate_succ, LusztigFree.weight_cons, ih, ← Finsupp.single_add, add_comm]
  · rw [List.map_replicate, List.prod_replicate, smul_eq_mul, mul_one]
    intro h0
    have h1 := congrArg (Uq.chevalleyHom k q R) h0
    rw [map_pow, Uq.chevalleyHom_E, map_zero] at h1
    exact F_pow_ne_zero i n h1

end Bounded

section Operator

variable {I : Type*} {C : CartanDatum I} {Λ : Type*} [AddCommGroup Λ] (R : LatticeDatum C Λ)
variable {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]
  [Module (Uq (RatFunc ℚ) (genericParameter ℚ)⁻¹ R) M]
  [IsScalarTower (RatFunc ℚ) (Uq (RatFunc ℚ) (genericParameter ℚ)⁻¹ R) M]
variable (hM : IsPositivelyBounded (genericParameter ℚ)⁻¹ R M)

/-- The quantum Casimir operator fixes the vectors killed by all the `E_i`. -/
theorem quantumCasimir_eq_self {m : M}
    (hm : ∀ i, Uq.E (RatFunc ℚ) (genericParameter ℚ)⁻¹ R i • m = 0) :
    quantumCasimir R hM m = m :=
  quantumCasimir_of_E_smul_eq_zero R hM hm

/-- The quantum Casimir operator commutes with the torus. -/
theorem quantumCasimir_K (μ : Λ) (m : M) :
    quantumCasimir R hM (Uq.K (RatFunc ℚ) (genericParameter ℚ)⁻¹ R μ • m) =
      Uq.K (RatFunc ℚ) (genericParameter ℚ)⁻¹ R μ • quantumCasimir R hM m :=
  quantumCasimir_K_smul R hM μ m

/-- The quantum Casimir operator and `E_i`: `K_i Ω E_i = K_i⁻¹ E_i Ω`. -/
theorem K_quantumCasimir_E (i : I) (m : M) :
    Uq.K (RatFunc ℚ) (genericParameter ℚ)⁻¹ R (R.root i) •
        quantumCasimir R hM (Uq.E (RatFunc ℚ) (genericParameter ℚ)⁻¹ R i • m) =
      (Uq.K (RatFunc ℚ) (genericParameter ℚ)⁻¹ R (-R.root i) *
        Uq.E (RatFunc ℚ) (genericParameter ℚ)⁻¹ R i) • quantumCasimir R hM m :=
  K_smul_quantumCasimir_E_smul R hM i m

/-- The quantum Casimir operator and `F_i`: `Ω F_i = F_i K_i Ω K_i`. -/
theorem quantumCasimir_F (i : I) (m : M) :
    quantumCasimir R hM (Uq.F (RatFunc ℚ) (genericParameter ℚ)⁻¹ R i • m) =
      (Uq.F (RatFunc ℚ) (genericParameter ℚ)⁻¹ R i *
        Uq.K (RatFunc ℚ) (genericParameter ℚ)⁻¹ R (R.root i)) •
          quantumCasimir R hM (Uq.K (RatFunc ℚ) (genericParameter ℚ)⁻¹ R (R.root i) • m) :=
  quantumCasimir_F_smul R hM i m

/-- The effect of `F_i` on the values of the quantum Casimir operator: for a vector `x` of weight
`wt`, `Ω F_i x = v^(2 wt(α_i)) F_i Ω x`. -/
theorem quantumCasimir_F_of_mem_weightSpace (i : I) {wt : Λ →+ ℤ} {x : M}
    (hx : x ∈ weightSpace (genericParameter ℚ)⁻¹ R M wt) :
    quantumCasimir R hM (Uq.F (RatFunc ℚ) (genericParameter ℚ)⁻¹ R i • x) =
      (((genericParameter ℚ)⁻¹ ^ (2 * wt (R.root i)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        Uq.F (RatFunc ℚ) (genericParameter ℚ)⁻¹ R i • quantumCasimir R hM x := by
  rw [quantumCasimir_F, hx, map_smul, smul_comm, mul_smul, ← quantumCasimir_K, hx, map_smul,
    smul_comm (Uq.F _ _ _ _), smul_smul, ← Units.val_mul, ← zpow_add, two_mul]

/-- On a module generated by a weight vector `v₀` killed by the `E_i`, the quantum Casimir operator
is the only linear map that fixes `v₀` and satisfies `T F_i = F_i K_i T K_i`. -/
theorem eq_quantumCasimir {wt : Λ →+ ℤ} {v₀ : M}
    (hv : v₀ ∈ weightSpace (genericParameter ℚ)⁻¹ R M wt)
    (hE : ∀ i, Uq.E (RatFunc ℚ) (genericParameter ℚ)⁻¹ R i • v₀ = 0)
    (hspan : Submodule.span (Uq (RatFunc ℚ) (genericParameter ℚ)⁻¹ R) {v₀} = ⊤)
    {T : Module.End (RatFunc ℚ) M} (h0 : T v₀ = v₀)
    (hF : ∀ i m, T (Uq.F (RatFunc ℚ) (genericParameter ℚ)⁻¹ R i • m) =
      (Uq.F (RatFunc ℚ) (genericParameter ℚ)⁻¹ R i *
        Uq.K (RatFunc ℚ) (genericParameter ℚ)⁻¹ R (R.root i)) •
          T (Uq.K (RatFunc ℚ) (genericParameter ℚ)⁻¹ R (R.root i) • m)) :
    T = quantumCasimir R hM := by
  refine LinearMap.ext_on_range (v := fun w : List I =>
    (w.map (Uq.F (RatFunc ℚ) (genericParameter ℚ)⁻¹ R)).prod • v₀)
    (Uq.span_prod_F_eq_top hv hE hspan) fun w => ?_
  induction w with
  | nil => rw [List.map_nil, List.prod_nil, one_smul, h0, quantumCasimir_eq_self R hM hE]
  | cons i w ih =>
    have h1 := Uq.prod_F_smul_mem_weightSpace hv w
    rw [List.map_cons, List.prod_cons, mul_smul, hF, quantumCasimir_F, h1, T.map_smul,
      (quantumCasimir R hM).map_smul, ih]

/-- An operator `Ξ` that commutes with the torus and satisfies `Ξ E_i = K_i² E_i Ξ` and
`Ξ F_i = F_i K_i⁻² Ξ` makes the quantum Casimir operator central: `Ω Ξ` commutes with the action of
the quantum group.  On a sum of weight spaces such a `Ξ` multiplies the vectors of weight `λ` by a
power of `v`. -/
theorem quantumCasimir_comp_smul {Ξ : Module.End (RatFunc ℚ) M}
    (hK : ∀ μ m, Ξ (Uq.K (RatFunc ℚ) (genericParameter ℚ)⁻¹ R μ • m) =
      Uq.K (RatFunc ℚ) (genericParameter ℚ)⁻¹ R μ • Ξ m)
    (hE : ∀ i m, Ξ (Uq.E (RatFunc ℚ) (genericParameter ℚ)⁻¹ R i • m) =
      Uq.K (RatFunc ℚ) (genericParameter ℚ)⁻¹ R (2 • R.root i) •
        Uq.E (RatFunc ℚ) (genericParameter ℚ)⁻¹ R i • Ξ m)
    (hF : ∀ i m, Ξ (Uq.F (RatFunc ℚ) (genericParameter ℚ)⁻¹ R i • m) =
      Uq.F (RatFunc ℚ) (genericParameter ℚ)⁻¹ R i •
        Uq.K (RatFunc ℚ) (genericParameter ℚ)⁻¹ R (-(2 • R.root i)) • Ξ m)
    (u : Uq (RatFunc ℚ) (genericParameter ℚ)⁻¹ R) (m : M) :
    quantumCasimir R hM (Ξ (u • m)) = u • quantumCasimir R hM (Ξ m) := by
  induction u using Uq.induction_on generalizing m with
  | algebraMap r =>
    rw [algebraMap_smul, algebraMap_smul, Ξ.map_smul, (quantumCasimir R hM).map_smul]
  | E i =>
    have h1 : Uq.K (RatFunc ℚ) (genericParameter ℚ)⁻¹ R (2 • R.root i) =
        Uq.K (RatFunc ℚ) (genericParameter ℚ)⁻¹ R (R.root i) *
          Uq.K (RatFunc ℚ) (genericParameter ℚ)⁻¹ R (R.root i) := by
      rw [Uq.K_mul_K, two_nsmul]
    rw [hE, quantumCasimir_K, h1, mul_smul, K_quantumCasimir_E, ← mul_smul, ← mul_assoc,
      Uq.K_mul_K, add_neg_cancel, Uq.K_zero, one_mul]
  | F i =>
    have h1 : R.root i + -(2 • R.root i) = -R.root i := by
      rw [two_nsmul]
      abel
    rw [hF, quantumCasimir_F, ← mul_smul (Uq.K _ _ _ _) (Uq.K _ _ _ _), Uq.K_mul_K, h1,
      quantumCasimir_K, ← mul_smul, mul_assoc, Uq.K_mul_K, add_neg_cancel, Uq.K_zero, mul_one]
  | K μ => rw [hK, quantumCasimir_K]
  | add a b ha hb => rw [add_smul, map_add, map_add, ha, hb, add_smul]
  | mul a b ha hb => rw [mul_smul, ha, hb, mul_smul]

end Operator

section RankOne

variable {I : Type*} [Unique I] {C : CartanDatum I} {Λ : Type*} [AddCommGroup Λ]
variable (R : LatticeDatum C Λ) (wt : Λ →+ ℤ)

/-- The values of the quantum Casimir operator on the basis `F ^ n v` of a Verma module of rank one
with highest weight `wt`, `l = wt(α)` and `(α, α) = 2 d`:
`Ω F ^ n v = v ^ (2 n l - 2 d n (n - 1)) F ^ n v`. -/
theorem quantumCasimir_F_pow_smul_vermaVac
    (hM : IsPositivelyBounded (genericParameter ℚ)⁻¹ R (VermaModuleB (genericParameter ℚ)⁻¹ R wt))
    (n : ℕ) :
    quantumCasimir R hM (Uq.F (RatFunc ℚ) (genericParameter ℚ)⁻¹ R default ^ n •
        vermaVac (genericParameter ℚ)⁻¹ R wt) =
      (((genericParameter ℚ)⁻¹ ^ (2 * n * wt (R.root default) - 2 * C.d default * (n * (n - 1))) :
        (RatFunc ℚ)ˣ) : RatFunc ℚ) •
          Uq.F (RatFunc ℚ) (genericParameter ℚ)⁻¹ R default ^ n •
            vermaVac (genericParameter ℚ)⁻¹ R wt := by
  induction n with
  | zero =>
    rw [pow_zero, one_smul, quantumCasimir_eq_self R hM (E_smul_vermaVac _ R wt)]
    simp
  | succ n ih =>
    have h1 := Uq.F_pow_smul_mem_weightSpace (K_smul_vermaVac (genericParameter ℚ)⁻¹ R wt)
      default n
    have h2 : 2 * (wt - n • R.pairing default) (R.root default) +
        (2 * n * wt (R.root default) - 2 * C.d default * (n * (n - 1))) =
          2 * (n + 1 : ℕ) * wt (R.root default) -
            2 * C.d default * ((n + 1 : ℕ) * ((n + 1 : ℕ) - 1)) := by
      rw [AddMonoidHom.sub_apply, AddMonoidHom.nsmul_apply, R.pairing_root, C.cartan_diag]
      push_cast
      simp only [nsmul_eq_mul]
      ring
    rw [pow_succ', mul_smul, quantumCasimir_F_of_mem_weightSpace R hM default h1, ih,
      smul_comm (Uq.F _ _ _ _), smul_smul, ← Units.val_mul, ← zpow_add, h2]

end RankOne

end Published3.QuantumGroup.CasimirSanity
