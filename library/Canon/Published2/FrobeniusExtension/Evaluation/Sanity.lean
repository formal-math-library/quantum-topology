import Canon.Lemmas.Links2.FrobeniusExtension.Duality
import Canon.Lemmas.Links2.FrobeniusExtension.Examples
import Canon.Published2.FrobeniusExtension.Evaluation

/-!
# Tests for the evaluation of a ring extension
-/

namespace Published2.EvaluationTests

open CategoryTheory ModuleCat.Algebra Subfactor

universe w u

variable {k : Type w} [CommRing k] {S A : Type u} [Ring S] [Ring A] [Algebra k S] [Algebra k A]
  (f : S →ₐ[k] A) (E : algBimod f f ⟶ regularBimod k S)

/-- The evaluation of `a ⊗ 1` is `E a`. -/
theorem evaluation_tmul_one (a : A) :
    (evaluation f E).hom (bimodTensor.tmul (algBimod.equiv f f a) (algBimod.equiv f f 1)) =
      E.hom (algBimod.equiv f f a) := by
  rw [evaluation_tmul, mul_one]

/-- The evaluation is invariant: it agrees on `a b ⊗ c` and `a ⊗ b c`. -/
theorem evaluation_mul_tmul (a b c : A) :
    (evaluation f E).hom (bimodTensor.tmul (algBimod.equiv f f (a * b)) (algBimod.equiv f f c)) =
      (evaluation f E).hom
        (bimodTensor.tmul (algBimod.equiv f f a) (algBimod.equiv f f (b * c))) := by
  rw [evaluation_tmul, evaluation_tmul, mul_assoc]

/-- The evaluation determines the bimodule map `E`. -/
theorem evaluation_injective : Function.Injective (evaluation f) := fun E E' h => by
  ext a
  obtain ⟨a, rfl⟩ := (algBimod.equiv f f).surjective a
  rw [← evaluation_tmul_one, h, evaluation_tmul_one]

/-- For the bimodule map of a Frobenius system the evaluation is a non-degenerate pairing. -/
theorem eq_zero_of_evaluation {f : S →ₐ[k] A} (F : FrobeniusSystem f) {a : A}
    (h : ∀ b, (evaluation f F.hom).hom
      (bimodTensor.tmul (algBimod.equiv f f a) (algBimod.equiv f f b)) = 0) : a = 0 := by
  rw [← F.sum_map_mul a]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 := h (F.x i)
  rw [evaluation_tmul, FrobeniusSystem.hom_equiv, map_eq_zero_iff _ (AddEquiv.injective _)] at h1
  rw [h1, map_zero, zero_mul]

/-- For the trace on square matrices the evaluation of the matrix units `e i j` and `e p q` is `1`
if they are transposes of each other, and `0` otherwise. -/
theorem evaluation_single {m : Type u} [Fintype m] [DecidableEq m] (i j p q : m) :
    (evaluation _ (FrobeniusSystem.matrixTrace k S m).hom).hom (bimodTensor.tmul
      (algBimod.equiv _ _ (Matrix.single i j 1)) (algBimod.equiv _ _ (Matrix.single p q 1))) =
      regularBimod.equiv k S (if j = p ∧ i = q then 1 else 0) := by
  rw [evaluation_tmul, FrobeniusSystem.hom_equiv]
  congr 1
  change Matrix.trace _ = _
  by_cases h : j = p
  · subst h
    by_cases h' : i = q <;> simp [h', Matrix.trace_single_eq_of_ne]
  · simp [h]

end Published2.EvaluationTests
