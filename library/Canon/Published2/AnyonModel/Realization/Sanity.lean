/-
Tests for realisations of anyon models.
-/
import Canon.Anyon.Basic
import Canon.Lemmas.FusionMat.Braiding
import Canon.Lemmas.FusionMat.FibonacciRules
import Canon.Lemmas.Links2.AnyonModel.Realization
import Canon.Published2.AnyonModel.Realization

/-!
# Tests for realisations of anyon models

* Properties: the F- and R-symbols of a realised model satisfy the pentagon equation and the hexagon
  equations.
* Example: the Fibonacci category realises the Fibonacci model.
* Values: a model that is realised by the Fibonacci category has two labels, `τ` occurs in `τ × τ`,
  and the exchange of two particles `τ` of total charge `1` has the phase `e^{-4πi/5}`.
* Non-example: the model with one label whose F-symbol is not `1` has no realisation.
-/

namespace Published2.AnyonModel.RealizationSanity

open CategoryTheory MonoidalCategory TensorCat FSymbol.Fibonacci

universe w v u

section General

variable {M : Type w} [Fintype M] [DecidableEq M] {N : M → M → M → Prop}
  [∀ a b c, Decidable (N a b c)] {F : M → M → M → M → M → M → ℂ} {R : M → M → M → ℂ}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C]

/-- Property. The F-symbols of a realised model satisfy the pentagon equation. -/
theorem pentagon (ρ : Realization N F R C) : Anyon.Pentagon N F := by
  obtain ⟨_, ρ', -, -, hF, -⟩ := ρ.exists_fSymbol
  have : MonoidalLinear ℂ C := ρ.isFusion.toIsMultifusion.toIsMultitensor.monoidalLinear
  intro x y z w u p q s t h₁ h₂ h₃ h₄ h₅ h₆
  trans ρ'.fSymbol p z w u q t * ρ'.fSymbol x y t u p s
  · split_ifs with h
    · rw [hF _ _ _ _ _ _ h₁ h h₅ h₄, hF _ _ _ _ _ _ h₂ h₃ h₆ h, mul_comm]
    · rw [ρ'.fSymbol_supported.eq_zero fun h' ↦ h h'.2.2.2, zero_mul]
  · rw [ρ'.fSymbol_pentagon]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs with h
    · rw [hF _ _ _ _ _ _ h₁ h₂ h.1 h.2.1, hF _ _ _ _ _ _ h.2.1 h₃ h.2.2 h₄,
        hF _ _ _ _ _ _ h.1 h.2.2 h₆ h₅]
      ring
    · by_contra h'
      simp only [mul_eq_zero, not_or, ← ne_eq] at h'
      have k₁ := ρ'.fSymbol_supported _ _ _ _ _ _ h'.1.1
      exact h ⟨k₁.2.2.1, k₁.2.2.2, (ρ'.fSymbol_supported _ _ _ _ _ _ h'.2).2.1⟩

/-- Property. The F- and R-symbols of a realised model satisfy the hexagon equations. -/
theorem hexagon (ρ : Realization N F R C) : Anyon.Hexagon N F R := by
  obtain ⟨_, ρ', -, -, hF, hR⟩ := ρ.exists_fSymbol
  have : MonoidalLinear ℂ C := ρ.isFusion.toIsMultifusion.toIsMultitensor.monoidalLinear
  have hN (a b c) (h : N a b c) : N b a c := ρ'.symmFusion h
  have hR' (a b c) (h : N a b c) : R a b c ≠ 0 ∧ ρ'.rSymbolInv b a c = (R a b c)⁻¹ := by
    have h' := ρ'.rSymbol_mul_rSymbolInv h
    rw [hR _ _ _ h] at h'
    exact ⟨left_ne_zero_of_mul_eq_one h', eq_inv_of_mul_eq_one_right h'⟩
  have key (R₁ R₂ : M → M → M → ℂ) (h : FSymbol.HexagonForward ρ'.fSymbol R₁)
      (h₀ : ∀ a b c, N a b c → R₁ a b c = R₂ a b c) (x y z u p q : M)
      (h₁ : N x y p) (h₂ : N p z u) (h₃ : N z x q) (h₄ : N y q u) :
      R₂ x z q * F y x z u p q * R₂ x y p = ∑ r : M, if N y z r ∧ N x r u then
        F y z x u r q * R₂ x r u * F x y z u p r else 0 := by
    rw [← hF _ _ _ _ _ _ (hN _ _ _ h₁) h₂ (hN _ _ _ h₃) h₄, ← h₀ _ _ _ h₁,
      ← h₀ _ _ _ (hN _ _ _ h₃), mul_comm (R₁ x z q), mul_right_comm, mul_comm _ (R₁ x y p), ← h]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs with h'
    · rw [hF _ _ _ _ _ _ h₁ h₂ h'.1 h'.2, hF _ _ _ _ _ _ h'.1 (hN _ _ _ h'.2) h₃ h₄,
        h₀ _ _ _ h'.2]
      ring
    · rw [ρ'.fSymbol_supported.eq_zero fun h ↦ h' h.2.2, zero_mul, zero_mul]
  exact ⟨fun a b c h ↦ ⟨hN _ _ _ h, (hR' _ _ _ h).1⟩, key _ _ ρ'.rSymbol_hexagon hR,
    key _ (fun a b c ↦ (R b a c)⁻¹) ρ'.rSymbolInv_hexagon fun a b c h ↦ (hR' _ _ _ (hN _ _ _ h)).2⟩

omit [DecidableEq M] [∀ a b c, Decidable (N a b c)] in
/-- Property. The R-symbol of two equal particles is an eigenvalue of the braiding, which does not
depend on the basis vectors: when the braiding multiplies some non-zero vector of the splitting
space `V_c^{aa}` by `r`, then `c` occurs in `a × a` and the R-symbol is `r`. -/
theorem allowed_and_eq_of_braiding (ρ : Realization N F R C) {a c : M} {X Y : C}
    (ea : ρ.obj a ≅ X) (ec : ρ.obj c ≅ Y) {f : Y ⟶ X ⊗ X} (hf : f ≠ 0) {r : ℂ}
    (h : f ≫ (β_ X X).hom = r • f) : N a a c ∧ R a a c = r :=
  ρ.allowed_and_eq_of_braiding ea ec hf h

end General

/-- Non-example. The model with one label and an F-symbol other than `1` has no realisation: it
violates the pentagon equation. -/
theorem isEmpty_of_ne_one {c : ℂ} (h : c ≠ 1) (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] :
    IsEmpty (Realization (fun _ _ _ : Unit ↦ True) (fun _ _ _ _ _ _ ↦ c) (fun _ _ _ ↦ 1) C) := by
  refine ⟨fun ρ ↦ h ?_⟩
  obtain ⟨_, ρ', -, -, hF, -⟩ := ρ.exists_fSymbol
  have h₀ := ρ'.fSymbol_isInverse.1 () () () () () ()
  have h₁ := pentagon ρ () () () () () () () () () trivial trivial trivial trivial trivial trivial
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, and_self, if_true,
    hF _ _ _ _ _ _ trivial trivial trivial trivial] at h₀ h₁
  have hc := left_ne_zero_of_mul_eq_one h₀
  exact (mul_left_cancel₀ (mul_ne_zero hc hc) ((mul_one _).trans h₁)).symm

section Fibonacci

/-- Example. The Fibonacci category realises the Fibonacci model, with the labels `0` of the vacuum
and `1` of the particle `τ`. -/
theorem nonempty_fibonacci :
    Nonempty (Realization fusion (fSymbol complexDatum.a complexDatum.b)
      (rSymbol (zeta ^ 6) (zeta ^ 3)) (Fib complexDatum)) := by
  have hR : (Fib.realization complexDatum).rSymbol = rSymbol (zeta ^ 6) (zeta ^ 3) := by
    funext s t u
    by_cases h : fusion s t u
    · exact Realization.rSymbol_eq _
        (Fib.realization_v_braiding complexDatum zeta zeta_cyclotomic rfl s t u) (fusion_symm h)
    · rw [FSymbol.Realization.rSymbol_eq_zero _ h, rSymbol, if_neg h]
  exact ⟨Fib.realization_fSymbol complexDatum ▸ hR ▸ .ofFSymbol (Fib.isFusion _) _
    (Fib.realization_generates _)⟩

variable {M : Type} [Fintype M] {N : M → M → M → Prop} {F : M → M → M → M → M → M → ℂ}
  {R : M → M → M → ℂ} (ρ : Realization N F R (Fib complexDatum))

include ρ

/-- Value. A model that is realised by the Fibonacci category has two labels. -/
theorem card_labels : Fintype.card M = 2 := by
  rw [← ρ.card_simpleClass, ← Nat.card_congr (Fib.hasFusionRules complexDatum).simpleClassEquiv,
    Nat.card_fin]

/-- In a realisation by the Fibonacci category every particle occurs in `τ × τ`, and the exchange of
two particles `τ` has the phases of the Fibonacci model. -/
private theorem phase {a c : M} {u : Fin 2} (ea : ρ.obj a ≅ Fib.obj complexDatum 1)
    (ec : ρ.obj c ≅ Fib.obj complexDatum u) :
    N a a c ∧ R a a c = rSymbol (zeta ^ 6) (zeta ^ 3) 1 1 u :=
  allowed_and_eq_of_braiding ρ ea ec
    (((Realization.ofFSymbol (Fib.isFusion _) _
      (Fib.realization_generates complexDatum)).vertex_ne_zero_iff 1 1 u).2 (.inl ⟨rfl, rfl⟩))
    (Fib.realization_v_braiding complexDatum zeta zeta_cyclotomic rfl 1 1 u)

/-- Value. In a realisation by the Fibonacci category the counterclockwise exchange of two particles
`τ` of total charge `1` has the phase `e^{-4πi/5}`. -/
theorem phase_tau_tau_one {a e : M} (ha : Nonempty (ρ.obj a ≅ Fib.obj complexDatum 1))
    (he : Nonempty (ρ.obj e ≅ 𝟙_ (Fib complexDatum))) : R a a e = zeta ^ 6 := by
  obtain ⟨ea⟩ := ha
  obtain ⟨ee⟩ := he
  exact (phase ρ (u := 0) ea ee).2.trans (by simp [rSymbol, fusion])

/-- Value. In a realisation by the Fibonacci category the particle `τ` occurs in `τ × τ`. -/
theorem allowed_tau_tau_tau {a : M} (ha : Nonempty (ρ.obj a ≅ Fib.obj complexDatum 1)) :
    N a a a :=
  ha.elim fun ea ↦ (phase ρ ea ea).1

end Fibonacci

end Published2.AnyonModel.RealizationSanity
