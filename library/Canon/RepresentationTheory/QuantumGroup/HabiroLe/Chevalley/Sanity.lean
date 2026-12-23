import Canon.RepresentationTheory.QuantumGroup.HabiroLe.Chevalley

noncomputable section

open scoped Matrix

namespace QuantumGroup.ChevalleyChecks

open DrinfeldJimbo

/-- The Gram matrix of `sl₂`: `(α, α) = 2`.
Checks: qt-def-chevalley-involution-of-the-quantum-group-e-f-swap. -/
def gramSl2 : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ => 2

variable (k : Type*) [Field k]

/-- The natural representation of `U_q(sl₂)` on generators: `E ↦ e₁₂`, `F ↦ e₂₁`,
`K_μ ↦ diag(v^μ, v^{-μ})`.
Checks: qt-def-chevalley-involution-of-the-quantum-group-e-f-swap. -/
def natGen : Generator (Fin 1) (Fin 1) → Matrix (Fin 2) (Fin 2) (RatFunc k)
  | .E _ => Matrix.of ![![0, 1], ![0, 0]]
  | .F _ => Matrix.of ![![0, 0], ![1, 0]]
  | .K μ => Matrix.of ![![RatFunc.X ^ μ 0, 0], ![0, RatFunc.X ^ (-μ 0)]]

variable {k} in
/-- `v - v⁻¹ ≠ 0` in `k(v)`.
Checks: qt-def-chevalley-involution-of-the-quantum-group-e-f-swap. -/
theorem X_sub_X_inv_ne_zero : (RatFunc.X : RatFunc k) - RatFunc.X⁻¹ ≠ 0 := by
  intro h
  have hX : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  have h2 : (RatFunc.X : RatFunc k) * RatFunc.X = 1 := by
    rw [sub_eq_zero] at h
    calc (RatFunc.X : RatFunc k) * RatFunc.X = RatFunc.X * RatFunc.X⁻¹ := by rw [← h]
      _ = 1 := mul_inv_cancel₀ hX
  have h3 : (Polynomial.X * Polynomial.X : Polynomial k) = 1 := by
    apply RatFunc.algebraMap_injective (K := k)
    simpa [RatFunc.algebraMap_X] using h2
  have h4 := congrArg (fun p : Polynomial k => p.coeff 0) h3
  simp at h4

/-- The natural two-dimensional representation of `U_q(sl₂)` exists: `E ↦ e₁₂`, `F ↦ e₂₁`,
`K_{mα} ↦ diag(v^m, v^{-m})`.
Checks: qt-def-chevalley-involution-of-the-quantum-group-e-f-swap. -/
theorem uq_sl2_naturalRep :
    ∃ ρ : UqRoot k gramSl2 →ₐ[RatFunc k] Matrix (Fin 2) (Fin 2) (RatFunc k),
    ρ (E 0) = natGen k (.E 0) ∧ ρ (F 0) = natGen k (.F 0) ∧
      ∀ μ : Fin 1 → ℤ, ρ (K μ) = natGen k (.K μ) := by
  have hX : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  have hne := X_sub_X_inv_ne_zero (k := k)
  refine ⟨RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) (natGen k), ?_⟩,
    (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _),
    (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _),
    fun μ => (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)⟩
  intro x y h
  cases h with
  | K_zero =>
    simp only [map_one, FreeAlgebra.lift_ι_apply]
    ext a b; fin_cases a <;> fin_cases b <;> simp [natGen]
  | K_add μ ν =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [natGen, Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | rfl | (simp only [← zpow_neg, ← zpow_add₀ hX] <;> congr 1 <;> ring)
  | K_E μ i =>
    simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [natGen, Matrix.mul_apply, Fin.sum_univ_two, ratParam, Units.val_zpow_eq_zpow_val,
        Matrix.vecMul, dotProduct, gramSl2]
    simp only [← zpow_neg, ← zpow_add₀ hX]
    congr 1
    ring
  | K_F μ i =>
    simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [natGen, Matrix.mul_apply, Fin.sum_univ_two, ratParam, Units.val_zpow_eq_zpow_val,
        Matrix.vecMul, dotProduct, gramSl2]
    simp only [← zpow_neg, ← zpow_add₀ hX]
    congr 1
    ring
  | E_F i j =>
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp only [map_mul, map_sub, map_smul, FreeAlgebra.lift_ι_apply, if_true]
    have hd : natGen k (.K ((1 : Matrix (Fin 1) (Fin 1) ℤ) 0)) -
        natGen k (.K (-(1 : Matrix (Fin 1) (Fin 1) ℤ) 0)) =
          ((RatFunc.X : RatFunc k) - RatFunc.X⁻¹) •
          (natGen k (.E 0) * natGen k (.F 0) - natGen k (.F 0) * natGen k (.E 0)) := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [natGen]
    have hc : (((ratParam k ^ (gramSl2 0 0 / 2) : (RatFunc k)ˣ) : RatFunc k) -
        ((ratParam k ^ (-(gramSl2 0 0 / 2)) : (RatFunc k)ˣ) : RatFunc k)) =
          RatFunc.X - RatFunc.X⁻¹ := by
      simp [ratParam, gramSl2]
    rw [hd, hc, smul_smul, inv_mul_cancel₀ hne, one_smul]
  | serre_E i j h => exact absurd (Subsingleton.elim i j) h
  | serre_F i j h => exact absurd (Subsingleton.elim i j) h

/-- `E ≠ F` in `U_q(sl₂)`: the natural representation sends them to `e₁₂ ≠ e₂₁`.
Checks: qt-def-chevalley-involution-of-the-quantum-group-e-f-swap. -/
theorem uq_sl2_E_ne_F : (E 0 : UqRoot k gramSl2) ≠ F 0 := by
  obtain ⟨ρ, hE, hF, -⟩ := uq_sl2_naturalRep (k := k)
  intro h
  have h1 : natGen k (.E 0) = natGen k (.F 0) := by rw [← hE, ← hF, h]
  have h2 := congrArg (fun M => M 0 1) h1
  simp [natGen] at h2

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)

/-- On every datum, `ω` swaps `E_i` and `F_i` and sends `K_μ` to `K_{-μ}`.
Checks: qt-def-chevalley-involution-of-the-quantum-group-e-f-swap. -/
theorem chevalleyInvolution_gens (i : ι) (μ : ι → ℤ) :
    (chevalleyInvolution k A).toAlgEquiv (E i) = F i ∧
      (chevalleyInvolution k A).toAlgEquiv (F i) = E i ∧
      (chevalleyInvolution k A).toAlgEquiv (K μ) = K (-μ) :=
  ⟨(chevalleyInvolution k A).map_E i, (chevalleyInvolution k A).map_F i,
    (chevalleyInvolution k A).map_K μ⟩

/-- `ω(K_{α_i}) = K_{α_i}⁻¹`: `ω(K_{α_i}) K_{α_i} = 1`, with `K_{α_i} = K_{C i}` and `C = 1`.
Checks: qt-def-chevalley-involution-of-the-quantum-group-e-f-swap. -/
theorem chevalleyInvolution_K_root_mul (i : ι) :
    (chevalleyInvolution k A).toAlgEquiv (K ((1 : Matrix ι ι ℤ) i)) * K ((1 : Matrix ι ι ℤ) i) =
      1 := by
  have h : (chevalleyInvolution k A).toAlgEquiv (K ((1 : Matrix ι ι ℤ) i)) =
      K (-(1 : Matrix ι ι ℤ) i) :=
    (chevalleyInvolution k A).map_K _
  rw [h, ChevalleyLift.K_mul_K, neg_add_cancel, ChevalleyLift.K_zero_eq_one]

/-- Non-degenerate: on `U_q(sl₂)`, where `E ≠ F`, `ω` is not the identity: it moves `E`.
Checks: qt-def-chevalley-involution-of-the-quantum-group-e-f-swap. -/
theorem chevalley_sl2_ne_refl :
    (chevalleyInvolution k gramSl2).toAlgEquiv ≠ AlgEquiv.refl := by
  intro h
  have h1 : (chevalleyInvolution k gramSl2).toAlgEquiv (E 0) = E 0 := by
    rw [h]
    rfl
  exact uq_sl2_E_ne_F k (((chevalleyInvolution k gramSl2).map_E 0).symm.trans h1).symm

/-- The printed ⸤unique automorphism ω⸥: on every datum `P = A`, `C = 1` the type
`ChevalleyInvolution k A A 1` has exactly one term, `chevalleyInvolution k A`.
Checks: qt-def-chevalley-involution-of-the-quantum-group-e-f-swap. -/
theorem nonempty_unique_chevalleyInvolution :
    Nonempty (Unique (DrinfeldJimbo.ChevalleyInvolution k A A 1)) :=
  ⟨{ default := chevalleyInvolution k A, uniq := fun ω => chevalleyInvolution_unique k A ω }⟩

/-- `ω` on `U_q(sl₂)` is its own inverse, and `ω(ω(E)) = E`.
Checks: qt-def-chevalley-involution-of-the-quantum-group-e-f-swap. -/
theorem chevalley_sl2_apply_apply_E :
    (chevalleyInvolution k gramSl2).toAlgEquiv ((chevalleyInvolution k gramSl2).toAlgEquiv
      (E 0)) = E 0 :=
  chevalleyInvolution_apply_apply k gramSl2 (E 0)

/-- On the simply connected datum too, `ω` swaps `E_i` and `F_i` and is its own inverse.
Checks: qt-def-chevalley-involution-of-the-quantum-group-e-f-swap. -/
theorem chevalleyInvolutionSimplyConnected_E_symm (i : ι) :
    (chevalleyInvolutionSimplyConnected k A).toAlgEquiv (E i) = F i ∧
      (chevalleyInvolutionSimplyConnected k A).toAlgEquiv.symm (E i) = F i :=
  ⟨(chevalleyInvolutionSimplyConnected k A).map_E i,
    (chevalleyInvolutionSimplyConnected k A).map_E i⟩

end QuantumGroup.ChevalleyChecks

