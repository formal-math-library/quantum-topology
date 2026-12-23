import Canon.RingTheory.HopfAlgebra.LarsonSweedler.Statements
import Canon.Lemmas.Hopf.LarsonSweedler
import Canon.Lemmas.Hopf.Maschke

/-!
# Proofs of the Larson–Sweedler theorems

The linear dual of a finite-dimensional Hopf algebra `H` is a Hopf module over `H` whose
coinvariants are the right integrals on `H`. By the fundamental theorem of Hopf modules these
integrals form a line and `h ↦ φ (S h * ·)` identifies `H` with its dual for a non-zero one `φ`,
which gives the bijectivity of the antipode, the Frobenius property and the uniqueness of the
left integrals in `H`. Maschke's theorem comes from the separability tensor `∑ Λ₁ ⊗ S Λ₂` of a
left integral `Λ` of counit `1`.
-/

universe u v

variable (k : Type u) (H : Type v) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

namespace HopfAlgebra

/-- Proof of `finrank_leftIntegrals_eq_one`.

Route: the published proof cites Corollary 6.4.5, that `H` is a Frobenius algebra, which is here
`Hopf.dualAct_apply_bijective`: a left integral goes under that bijection to a multiple of the
counit, so `Hopf.exists_leftIntegral_ne_zero` gives a non-zero one and `Hopf.leftIntegral_eq_smul`
makes all others multiples of it; the antipode carries this to the right integrals
(`Hopf.exists_rightIntegral_ne_zero`, `Hopf.rightIntegral_eq_smul`). -/
theorem finrank_leftIntegrals_eq_one_proved :
    (Module.finrank k (Bialgebra.counitAlgHom k H).leftIntegrals = 1 ∧
      ∃ Λ ∈ (Bialgebra.counitAlgHom k H).leftIntegrals, Λ ≠ 0 ∧
        ∀ Λ' ∈ (Bialgebra.counitAlgHom k H).leftIntegrals, ∃ c : k, Λ' = c • Λ) ∧
    (Module.finrank k (Bialgebra.counitAlgHom k H).rightIntegrals = 1 ∧
      ∃ Λ ∈ (Bialgebra.counitAlgHom k H).rightIntegrals, Λ ≠ 0 ∧
        ∀ Λ' ∈ (Bialgebra.counitAlgHom k H).rightIntegrals, ∃ c : k, Λ' = c • Λ) := by
  have key : ∀ (I : Submodule k H) (Λ : H), Λ ∈ I → Λ ≠ 0 →
      (∀ Λ' ∈ I, ∃ c : k, Λ' = c • Λ) → Module.finrank k I = 1 := by
    intro I Λ hΛ h0 hmul
    have hspan : I = Submodule.span k {Λ} := by
      refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 (Set.singleton_subset_iff.2 hΛ))
      obtain ⟨c, rfl⟩ := hmul x hx
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self Λ)
    rw [hspan, finrank_span_singleton h0]
  obtain ⟨Λ, h0, hΛ⟩ := Hopf.exists_leftIntegral_ne_zero (k := k) (H := H)
  obtain ⟨Γ, g0, hΓ⟩ := Hopf.exists_rightIntegral_ne_zero (k := k) (H := H)
  have hl : ∀ Λ' ∈ (Bialgebra.counitAlgHom k H).leftIntegrals, ∃ c : k, Λ' = c • Λ :=
    fun _ h => Hopf.leftIntegral_eq_smul h0 hΛ h
  have hr : ∀ Λ' ∈ (Bialgebra.counitAlgHom k H).rightIntegrals, ∃ c : k, Λ' = c • Γ :=
    fun _ h => Hopf.rightIntegral_eq_smul g0 hΓ h
  exact ⟨⟨key _ Λ hΛ h0 hl, Λ, hΛ, h0, hl⟩, key _ Γ hΓ g0 hr, Γ, hΓ, g0, hr⟩

/-- Proof of `exists_linearEquiv_dual_and_isFrobeniusTrace`.

Route: a departure from the published proof, which cites Proposition 6.1.3 and the invertibility of
the distinguished object of a finite tensor category; here the fundamental theorem of Hopf modules
(`Hopf.coinvEquiv`), applied to the dual of `H`, gives a right integral `φ` on `H` such that
`x ↦ φ (· * x)` is a bijection (`Hopf.exists_rightIntegralOn_ne_zero`,
`Hopf.mulRight_apply_bijective`). -/
theorem exists_linearEquiv_dual_and_isFrobeniusTrace_proved :
    (∃ e : H ≃ₗ[k] Module.Dual k H, ∀ a x y : H, e (a * x) y = e x (y * a)) ∧
      ∃ θ : H →ₗ[k] k, θ.IsFrobeniusTrace := by
  obtain ⟨φ, h0, hφ⟩ := Hopf.exists_rightIntegralOn_ne_zero (k := k) (H := H)
  have hbij := Hopf.mulRight_apply_bijective h0 hφ
  refine ⟨⟨LinearEquiv.ofBijective ((LinearMap.mul k H).compr₂ φ).flip hbij,
    fun a x y => by simp [mul_assoc]⟩, φ, fun I hI => (Submodule.eq_bot_iff I).2 fun a ha => ?_⟩
  refine hbij.1 (LinearMap.ext fun y => ?_)
  simpa using hI (y * a) (I.mul_mem_left y ha)

/-- Proof of `antipode_bijective_of_finiteDimensional`.

Route: a departure from the published proof, which stabilises the images of the powers of the
antipode; here `Hopf.antipode_bijective` reads injectivity off the bijection `h ↦ φ (S h * ·)`
of `H` with its dual, for a non-zero right integral `φ` on `H`. -/
theorem antipode_bijective_of_finiteDimensional_proved :
    Function.Bijective (HopfAlgebra.antipode k : H →ₗ[k] H) :=
  Hopf.antipode_bijective k H

/-- Proof of `isSemisimpleRing_iff_counit_leftIntegral_ne_zero`.

Route: a departure from the published proof, which cites Corollary 4.2.13, on semisimplicity of a
category with projective unit; here a left integral of non-zero counit gives a separability
tensor (`Hopf.isSemisimpleRing_of_integral_of_counit_ne_zero`), and a semisimple `H` has one of
counit `1` (`Hopf.exists_left_integral_of_isSemisimpleRing`); proportionality is
`Hopf.leftIntegral_eq_smul`, and the square and the idempotent come from
`Λ * Λ = ε Λ • Λ`, as in the source. -/
theorem isSemisimpleRing_iff_counit_leftIntegral_ne_zero_proved :
    (IsSemisimpleRing H ↔
        ∃ Λ ∈ (Bialgebra.counitAlgHom k H).leftIntegrals, Coalgebra.counit (R := k) Λ ≠ 0) ∧
      (IsSemisimpleRing H ↔
        ∀ Λ ∈ (Bialgebra.counitAlgHom k H).leftIntegrals,
          Λ ≠ 0 → Coalgebra.counit (R := k) Λ ≠ 0) ∧
      (IsSemisimpleRing H ↔
        ∀ Λ ∈ (Bialgebra.counitAlgHom k H).leftIntegrals, Λ ≠ 0 → Λ * Λ ≠ 0) ∧
      (IsSemisimpleRing H ↔
        ∀ Λ ∈ (Bialgebra.counitAlgHom k H).leftIntegrals,
          Λ ≠ 0 → ∃ c : k, c ≠ 0 ∧ IsIdempotentElem (c • Λ)) ∧
      ∀ Λ ∈ (Bialgebra.counitAlgHom k H).leftIntegrals,
        ∀ Λ' ∈ (Bialgebra.counitAlgHom k H).leftIntegrals,
          Λ ≠ 0 → ∃ c : k, Λ' = c • Λ := by
  set I := (Bialgebra.counitAlgHom k H).leftIntegrals
  have hex : IsSemisimpleRing H ↔ ∃ Λ ∈ I, Coalgebra.counit (R := k) Λ ≠ 0 := by
    refine ⟨fun _ => ?_, fun ⟨Λ, hΛ, h⟩ =>
      Hopf.isSemisimpleRing_of_integral_of_counit_ne_zero hΛ h⟩
    obtain ⟨Λ, hΛ, h1⟩ :=
      Hopf.exists_left_integral_of_isSemisimpleRing (Bialgebra.counitAlgHom k H)
    exact ⟨Λ, hΛ, ne_of_eq_of_ne h1 one_ne_zero⟩
  have hmul : ∀ Λ ∈ I, ∀ Λ' ∈ I, Λ ≠ 0 → ∃ c : k, Λ' = c • Λ :=
    fun _ hΛ _ hΛ' h0 => Hopf.leftIntegral_eq_smul h0 hΛ hΛ'
  have hall : IsSemisimpleRing H ↔ ∀ Λ ∈ I, Λ ≠ 0 → Coalgebra.counit (R := k) Λ ≠ 0 := by
    refine ⟨fun hs Λ hΛ h0 hε => ?_, fun h => ?_⟩
    · obtain ⟨Λ₁, hΛ₁, h1⟩ := hex.1 hs
      obtain ⟨c, rfl⟩ := hmul Λ hΛ Λ₁ hΛ₁ h0
      exact h1 (by rw [map_smul, hε, smul_zero])
    · obtain ⟨Λ, h0, hΛ⟩ := Hopf.exists_leftIntegral_ne_zero (k := k) (H := H)
      exact hex.2 ⟨Λ, hΛ, h Λ hΛ h0⟩
  have hsq : ∀ Λ ∈ I, Λ * Λ = Coalgebra.counit (R := k) Λ • Λ := fun Λ hΛ => hΛ Λ
  refine ⟨hex, hall, hall.trans (forall₂_congr fun Λ hΛ => imp_congr_right fun h0 => ?_),
    hall.trans (forall₂_congr fun Λ hΛ => imp_congr_right fun h0 => ?_), hmul⟩
  · rw [hsq Λ hΛ, smul_ne_zero_iff, and_iff_left h0]
  · refine ⟨fun h => ⟨(Coalgebra.counit (R := k) Λ)⁻¹, inv_ne_zero h, ?_⟩, ?_⟩
    · rw [IsIdempotentElem, smul_mul_smul_comm, hsq Λ hΛ, smul_smul, mul_assoc,
        inv_mul_cancel₀ h, mul_one]
    · rintro ⟨c, hc, he⟩ hε
      rw [IsIdempotentElem, smul_mul_smul_comm, hsq Λ hΛ, hε, zero_smul, smul_zero] at he
      exact smul_ne_zero hc h0 he.symm

end HopfAlgebra
