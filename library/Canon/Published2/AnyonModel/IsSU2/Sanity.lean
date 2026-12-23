/-
Tests for the braided fusion categories SU(2)_k.
-/
import Canon.Lemmas.FusionMat.Braiding
import Canon.Lemmas.FusionMat.FibonacciRules
import Canon.Lemmas.Links2.AnyonModel.Semion
import Canon.Published2.AnyonModel.IsSU2

/-!
# Tests for the categories `SU(2)_k`

* Example: a category of semions.
* Non-example: the Fibonacci category, for every `k`.
* Properties: there are `k + 1` particles, and the exchange of two semions is the multiplication by
  `i`.
-/

namespace Published2.AnyonModel.IsSU2Sanity

universe v u

open CategoryTheory MonoidalCategory TensorCat FSymbol.Fibonacci

/-- Example. There is a category of semions. -/
theorem exists_semion :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : Linear ℂ C)
      (_ : MonoidalCategory C) (_ : BraidedCategory C), IsSU2 1 C := by
  have hR : su2R 1 = fun a b c ↦ if su2N 1 a b c then if a = 1 ∧ b = 1 then Complex.I else 1
      else 0 := funext fun a ↦ funext fun b ↦ funext (su2R_one a b)
  have h := AnyonModel.exists_semion Complex.I_mul_I
  rw [← hR] at h
  exact h

variable {k : ℕ} {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C]

/-- Property. The model `SU(2)_k` has `k + 1` particles. -/
theorem card_simpleClass (h : IsSU2 k C) : Nat.card (SimpleClass C) = k + 1 := by
  obtain ⟨ρ⟩ := h
  rw [ρ.card_simpleClass, Fintype.card_fin]

/-- Property. The exchange of two semions is the multiplication by `i`. -/
theorem braiding_semion (h : IsSU2 1 C) (X : C) [Simple X] (hX : IsEmpty (X ≅ 𝟙_ C)) :
    (β_ X X).hom = Complex.I • 𝟙 (X ⊗ X) := by
  obtain ⟨ρ⟩ := h
  have : Simple (𝟙_ C) := ρ.isFusion.simple_unit
  obtain ⟨a, ⟨i⟩⟩ := ρ.exists_iso X inferInstance
  obtain ⟨e, ⟨j⟩⟩ := ρ.exists_iso (𝟙_ C) inferInstance
  obtain rfl := (by decide : ∀ e : Fin 2, su2N 1 e e e → e = 0) e (ρ.allowed_unit j.symm)
  obtain rfl := (by decide : ∀ a : Fin 2, a ≠ 0 → a = 1) a fun h ↦ by
    subst h
    exact hX.false (i ≪≫ j.symm)
  obtain ⟨_, ρ', -, hobj, -, hR⟩ := ρ.exists_fSymbol
  have h₁ := ρ'.braiding_self_eq_smul (s := 1) (c := Complex.I) fun u hu ↦ by
    rw [hR _ _ _ hu, su2R_one, if_pos hu, if_pos ⟨rfl, rfl⟩]
  rw [hobj] at h₁
  rw [← cancel_mono (i.hom ⊗ₘ i.hom), ← BraidedCategory.braiding_naturality, h₁, Linear.comp_smul,
    Category.comp_id, Linear.smul_comp, Category.id_comp]

/-- Non-example. The Fibonacci category is not one of the categories `SU(2)_k`. -/
theorem not_isSU2_fibonacci (k : ℕ) : ¬IsSU2 k (Fib complexDatum) := by
  rintro h
  obtain rfl : k = 1 := by
    have h₁ := card_simpleClass h
    rw [← Nat.card_congr (Fib.hasFusionRules complexDatum).simpleClassEquiv, Nat.card_fin] at h₁
    omega
  let ρ := Realization.ofFSymbol (Fib.isFusion _) _ (Fib.realization_generates complexDatum)
  have : Simple (ρ.obj 1) := ρ.simple_obj 1
  have h₁ := braiding_semion h (ρ.obj 1) ⟨fun i ↦ absurd (ρ.eq_of_iso 1 0 ⟨i⟩) (by decide)⟩
  have h₂ : ρ.vertex 1 1 0 ≫ (β_ (ρ.obj 1) (ρ.obj 1)).hom = _ :=
    Fib.realization_v_braiding complexDatum zeta zeta_cyclotomic rfl 1 1 0
  have h₃ : Complex.I = zeta ^ 6 := by
    refine smul_left_injective ℂ ((ρ.vertex_ne_zero_iff 1 1 0).2 (.inl ⟨rfl, rfl⟩)) ?_
    refine .trans ?_ (h₂.trans (by simp [rSymbol, fusion]; rfl))
    rw [h₁, Linear.comp_smul, Category.comp_id]
  have h₄ := congrArg (· ^ 5) h₃
  simp only [← pow_mul, mul_comm 6 5] at h₄
  rw [pow_mul, zeta_pow_five, pow_succ, Complex.I_pow_four] at h₄
  have := congrArg Complex.re h₄
  norm_num at this

end Published2.AnyonModel.IsSU2Sanity
