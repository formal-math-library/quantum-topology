import Canon.Skein.CharacterVariety.BullockMap
import Canon.Skein.CharacterVariety.GoldmanBracket.SlTwo
import Mathlib.Algebra.Lie.Classical
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

noncomputable section

open Matrix
open scoped Manifold ContDiff
open scoped MatrixGroups Pointwise

namespace Matrix.SpecialLinearGroup

open LieAlgebra.SpecialLinear

/-- The gradient `δf(A) ∈ sl₂` of `f = F|SL₂(ℂ)` at `A`: the unique `Z` with `B(Z, W) = df_A(W)`
for all `W ∈ sl₂`, the tangent space at `A` identified with `sl₂` by left translation
(`W ↦ A W`), `df_A(W) = DF_A(A W)` and `B` the form `sl2NegTraceForm`.
See more: bullock-frohman-kania-bartoszynska-understanding, §3, unnumbered.
Catalogue: qt-def-gradient-with-respect-to-an-invariant-bilinear-form. -/
def gradient (F : Matrix (Fin 2) (Fin 2) ℂ → ℂ) (A : SL(2, ℂ)) : sl (Fin 2) ℂ :=
  ((sl2NegTraceForm ℂ).toDual (by
      have key : ∀ Z : sl (Fin 2) ℂ, (∀ W, sl2NegTraceForm ℂ W Z = 0) → Z = 0 := by
        intro Z hZ
        have hc : Z.val 1 0 = 0 := by
          simpa only [Fin.isValue, sl2NegTraceForm, trace_fin_two, mul_apply, Fin.sum_univ_two,
            neg_add_rev, sl2X, LinearMap.mk₂_apply, val_single, zero_ne_one, and_true,
            not_false_eq_true, single_apply_of_ne, zero_mul, neg_zero, one_ne_zero, and_self,
            add_zero, single_apply_same, one_mul, and_false, zero_add, neg_eq_zero]
            using hZ (sl2X ℂ)
        have hb : Z.val 0 1 = 0 := by
          simpa only [Fin.isValue, sl2NegTraceForm, trace_fin_two, mul_apply, Fin.sum_univ_two,
            neg_add_rev, sl2Y, LinearMap.mk₂_apply, val_single, zero_ne_one, and_false,
            not_false_eq_true, single_apply_of_ne, zero_mul, neg_zero, single_apply_same,
            one_mul, zero_add, one_ne_zero, and_self, and_true, add_zero, neg_eq_zero]
            using hZ (sl2Y ℂ)
        have hH := hZ (sl2H ℂ)
        simp only [sl2NegTraceForm, trace_fin_two, Fin.isValue, mul_apply, Fin.sum_univ_two,
          neg_add_rev, sl2H, LinearMap.mk₂_apply, val_singleSubSingle, Matrix.sub_apply,
          zero_ne_one, and_self, not_false_eq_true, single_apply_of_ne, single_apply_same,
          zero_sub, neg_mul, one_mul, neg_neg, and_true, one_ne_zero, and_false, sub_self,
          zero_mul, neg_zero, add_zero, sub_zero, zero_add] at hH
        have h0 : Z.val 0 0 + Z.val 1 1 = 0 := by rw [← trace_fin_two]; exact Z.2
        have ha : Z.val 0 0 = 0 := by linear_combination (h0 - hH) / 2
        have hd : Z.val 1 1 = 0 := by linear_combination (h0 + hH) / 2
        exact Subtype.ext (by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ha, hb, hc, hd,
              ZeroMemClass.coe_zero, Matrix.zero_apply])
      refine ⟨?_, key⟩
      intro Z hZ
      refine key Z fun W => ?_
      have hW := hZ W
      simp only [sl2NegTraceForm, LinearMap.mk₂_apply] at hW ⊢
      rw [trace_mul_comm]
      exact hW)).symm
    ((fderiv ℂ (F ∘ Matrix.of) (Matrix.of.symm (A : Matrix (Fin 2) (Fin 2) ℂ))).toLinearMap ∘ₗ
      { toFun := fun W => Matrix.of.symm ((A : Matrix (Fin 2) (Fin 2) ℂ) * W)
        map_add' := fun W W' => by exact Matrix.mul_add A.1 W.1 W'.1
        map_smul' := fun c W => by exact Matrix.mul_smul A.1 c W.1 })

end Matrix.SpecialLinearGroup

namespace Algebra

variable {R : Type*} [CommRing R] {K : Type*} [Ring K] [Algebra R K]

open Classical in
/-- The semiclassical bracket on `K / hK` of an `R`-algebra `K` at `h ∈ R`:
`{a, b} = (ā b̄ - b̄ ā) / h mod hK` for lifts `ā, b̄` of `a, b`, i.e. the class `c` such that every
pair of lifts has `ā b̄ - b̄ ā = h z̄` for some lift `z̄` of `c` (`0` if there is none).
See more: bullock-frohman-kania-bartoszynska-understanding, equation (3.11), §3.
Catalogue: qt-def-poisson-structure-on-k0-f-i. -/
def semiclassicalBracket (h : R) (a b : K ⧸ h • (⊤ : Submodule R K)) :
    K ⧸ h • (⊤ : Submodule R K) :=
  if H : ∃ c : K ⧸ h • (⊤ : Submodule R K), ∀ x y : K, Submodule.Quotient.mk x = a →
      Submodule.Quotient.mk y = b → ∃ z : K, Submodule.Quotient.mk z = c ∧ x * y - y * x = h • z
  then H.choose else 0

end Algebra

namespace Kauffman

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {𝓝 : ModelWithCorners ℝ E H}
  (F : Type*) [TopologicalSpace F] [ChartedSpace H F] [IsManifold 𝓝 ∞ F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
  (o : ManifoldOrientation (𝓝.prod 𝓘(ℝ, ℝ)) (F × Set.Ioo (-1 : ℝ) 1))

/-- The Poisson bracket on `K₀(F × I) = K(F × I) / h K(F × I)`, `K(F × I)` the stacking skein
algebra over `ℂ[[h]]` at `A = -t = -e^{h/4}`: `{a, b} = (ā b̄ - b̄ ā) / h mod h`.
See more: bullock-frohman-kania-bartoszynska-understanding, equation (3.11), §3.
Catalogue: qt-def-poisson-structure-on-k0-f-i. -/
def skeinPoissonBracket :
    (SkeinAlgebra F o (HahnSeries ℕ ℂ) (-seriesT) ⧸
      (HahnSeries.single 1 (1 : ℂ) : HahnSeries ℕ ℂ) • (⊤ : Submodule (HahnSeries ℕ ℂ)
        (SkeinAlgebra F o (HahnSeries ℕ ℂ) (-seriesT)))) →
    (SkeinAlgebra F o (HahnSeries ℕ ℂ) (-seriesT) ⧸
      (HahnSeries.single 1 (1 : ℂ) : HahnSeries ℕ ℂ) • (⊤ : Submodule (HahnSeries ℕ ℂ)
        (SkeinAlgebra F o (HahnSeries ℕ ℂ) (-seriesT)))) →
    (SkeinAlgebra F o (HahnSeries ℕ ℂ) (-seriesT) ⧸
      (HahnSeries.single 1 (1 : ℂ) : HahnSeries ℕ ℂ) • (⊤ : Submodule (HahnSeries ℕ ℂ)
        (SkeinAlgebra F o (HahnSeries ℕ ℂ) (-seriesT)))) :=
  Algebra.semiclassicalBracket (HahnSeries.single 1 (1 : ℂ))

end Kauffman
