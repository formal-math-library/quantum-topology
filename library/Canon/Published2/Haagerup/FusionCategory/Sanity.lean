import Canon.Published2.Haagerup.FusionCategory
import Canon.Lemmas.Links2.Haagerup.FusionCategory
import Canon.Lemmas.TensorCat.VecG.DirectSum
import Canon.Lemmas.TensorCat.VecG.Grading
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Tests for categories with Haagerup fusion rules
-/

namespace Published2.Haagerup.FusionCategory.Sanity

open CategoryTheory MonoidalCategory Limits Published2.Haagerup

universe w v u

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [HasBinaryBiproducts C] {S Y : C}

/-- The dimension of `Y` is `(3 + √13) / 2` for every dimension function: a function on objects that
is invariant under isomorphisms, additive, multiplicative and positive on `Y`. So the dimension of
`1 ⊕ Y` is the index `(5 + √13) / 2` of the Haagerup subfactor. -/
theorem dim_Y (h : HasFusionRules S Y) (d : C → ℝ) (hiso : ∀ A B : C, (A ≅ B) → d A = d B)
    (hone : d (𝟙_ C) = 1) (hadd : ∀ A B : C, d (A ⊞ B) = d A + d B)
    (hmul : ∀ A B : C, d (A ⊗ B) = d A * d B) (hpos : 0 < d Y) :
    d Y = (3 + √13) / 2 ∧ d (𝟙_ C ⊞ Y) = (5 + √13) / 2 := by
  obtain ⟨-, -, -, ⟨e1⟩, -, ⟨e2⟩⟩ := h
  have h1 := hiso _ _ e1
  have h2 := hiso _ _ e2
  simp only [hmul, hadd, hone] at h1 h2
  have h3 : d S = 1 := by
    have h4 : (d S - 1) * (d S ^ 2 + d S + 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 h4 with h5 | h5
    · linarith
    · nlinarith [sq_nonneg (d S + 1 / 2)]
  rw [h3] at h2
  have h4 : √13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have h5 : (d Y - (3 + √13) / 2) * (d Y - (3 - √13) / 2) = 0 := by linear_combination h2 - h4 / 4
  have h6 : d Y = (3 + √13) / 2 := by
    rcases mul_eq_zero.1 h5 with h7 | h7
    · linarith
    · have h8 : (3 : ℝ) < √13 := Real.lt_sqrt_of_sq_lt (by norm_num)
      linarith
  refine ⟨h6, ?_⟩
  rw [hadd, hone, h6]
  ring

/-- The two generators do not commute. -/
theorem isEmpty_comm (h : HasFusionRules S Y) : IsEmpty (S ⊗ Y ≅ Y ⊗ S) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨-, h1, -, -, ⟨e2⟩, -⟩ := h
  -- then `S² Y` and `S Y` would be isomorphic
  have e3 : (S ⊗ S) ⊗ Y ≅ S ⊗ Y :=
    α_ S S Y ≪≫ whiskerLeftIso S e ≪≫ (α_ S Y S).symm ≪≫ whiskerRightIso e S ≪≫ α_ Y S S ≪≫ e2.symm
  simp only [simples, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at h1
  exact (h1.2.2.2.2.1 _ rfl).false e3.symm

/-- The dual statement: `Y S` is isomorphic to `S² Y`. -/
theorem nonempty_Y_S_iso (h : HasFusionRules S Y) : Nonempty (Y ⊗ S ≅ (S ⊗ S) ⊗ Y) := by
  obtain ⟨-, -, -, ⟨e1⟩, ⟨e2⟩, -⟩ := h
  -- `S² Y = S Y S² = Y S⁴ = Y S`
  have e3 : (S ⊗ S) ⊗ S ⊗ S ≅ S :=
    (α_ (S ⊗ S) S S).symm ≪≫ whiskerRightIso (α_ S S S ≪≫ e1) S ≪≫ λ_ S
  exact ⟨(α_ S S Y ≪≫ whiskerLeftIso S e2 ≪≫ (α_ S Y (S ⊗ S)).symm ≪≫ whiskerRightIso e2 (S ⊗ S) ≪≫
    α_ Y (S ⊗ S) (S ⊗ S) ≪≫ whiskerLeftIso Y e3).symm⟩

end

/-- Comparison with the general notion: two objects of a fusion category over an algebraically
closed field obey the fusion rules of the Haagerup subfactor exactly when the products
`S ^ i Y ^ j`, with the labels `(i, j)`, realise the table `fusion` of multiplicities. -/
theorem hasFusionRules_iff {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [TensorCat.IsFusion k C]
    [HasBinaryBiproducts C] (S Y : C) :
    HasFusionRules S Y ↔ TensorCat.HasFusionRules k fusion (word S Y) :=
  hasFusionRules_iff_word

/-- Vector spaces graded by a group do not have these fusion rules: the square of a simple object is
simple. -/
theorem not_hasFusionRules_vecG {k : Type u} [Field k] {G : Type w} [Group G]
    {ω : groupCohomology.mulCocycles₃ G kˣ} [HasBinaryBiproducts (TensorCat.VecG k ω)]
    (S Y : TensorCat.VecG k ω) : ¬ HasFusionRules S Y := by
  rintro ⟨h1, -, -, -, -, ⟨e⟩⟩
  have hS : Simple ((S ⊗ S) ⊗ Y) := h1 _ (by simp [simples])
  have hY : Simple Y := h1 _ (by simp [simples])
  have h0 : Simple (𝟙_ (TensorCat.VecG k ω)) := h1 _ (by simp [simples])
  obtain ⟨i, hi⟩ := TensorCat.VecG.exists_iso_single_of_simple Y
  have e1 := (asIso (TensorCat.VecG.incl Y i)).symm
  have h2 : Simple (Y ⊗ Y) := Simple.of_iso ((e1 ⊗ᵢ e1) ≪≫ TensorCat.VecG.singleTensorIso _ _)
  rcases (indecomposable_of_simple (Y ⊗ Y)).2 _ _ e with h3 | h3
  · exact Simple.not_isZero _ h3
  · exact Simple.not_isZero _ ((biprod_isZero_iff _ _).1 h3).1

end Published2.Haagerup.FusionCategory.Sanity
