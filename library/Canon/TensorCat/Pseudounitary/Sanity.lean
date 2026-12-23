import Canon.TensorCat.Pseudounitary
import Canon.Lemmas.FusionMat.FibonacciConjugate
import Canon.Lemmas.TensorCat.Equivalence.GlobalDim
import Canon.Lemmas.TensorCat.FPdimCatEquivalence
import Canon.Lemmas.TensorCat.GlobalDimRibbon
import Canon.Lemmas.TensorCat.PositiveTwistFPdim
import Canon.TensorCat.FPdim.Sanity
import Canon.TensorCat.GlobalDim.Sanity

/-!
# Tests for pseudounitary fusion categories

* Examples: finite-dimensional vector spaces and the Fibonacci category of dimension `2 + φ`.
* Non-example: the Galois conjugate of the Fibonacci category, of global dimension `3 - φ`.
* A pseudounitary category is fusion, the property passes to equivalent categories, and a
  category with a positive ribbon structure has it.
-/


namespace TensorCat.PseudounitarySanity

universe v u u₂

open CategoryTheory MonoidalCategory FSymbol.Fibonacci

/-- Example. The category of finite-dimensional vector spaces is pseudounitary. -/
theorem isPseudounitary_vec : IsPseudounitary (FGModuleCat.{0} ℂ) :=
  ⟨fgModuleCat_isFusion, by
    rw [GlobalDimSanity.globalDim_vec, FPdimSanity.FPdimCat_complex, Complex.ofReal_one]⟩

/-- Example. The Fibonacci category of dimension `2 + φ` has right duals and, with them, is
pseudounitary. -/
theorem isPseudounitary_fib :
    ∃ _ : RightRigidCategory (Fib complexDatum), IsPseudounitary (Fib complexDatum) := by
  let _ : RigidCategory (Fib complexDatum) := (Fib.nonempty_rigidCategory complexDatum).some
  have := Fib.isFusion complexDatum
  refine ⟨inferInstance, this, ?_⟩
  rw [Fib.globalDim_complexDatum, FPdimSanity.FPdimCat_fibonacci, add_comm]

/-- Non-example. The conjugate Fibonacci category has right duals and, with them, is a fusion
category that is not pseudounitary. -/
theorem not_isPseudounitary_fib_conjugate :
    ∃ _ : RightRigidCategory (Fib conjugateDatum),
      IsFusion ℂ (Fib conjugateDatum) ∧ ¬ IsPseudounitary (Fib conjugateDatum) := by
  let _ : RigidCategory (Fib conjugateDatum) := (Fib.nonempty_rigidCategory conjugateDatum).some
  refine ⟨inferInstance, Fib.isFusion conjugateDatum, fun ⟨_, h⟩ => ?_⟩
  rw [Fib.globalDim_conjugateDatum, FPdimSanity.FPdimCat_fibonacci, Complex.ofReal_inj] at h
  linarith [Real.one_lt_goldenRatio]

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RightRigidCategory C]

/-- Property. A pseudounitary category is a fusion category. -/
theorem isFusion_of_isPseudounitary (h : IsPseudounitary C) : IsFusion ℂ C :=
  h.1

/-- Property. It passes to equivalent fusion categories, for any right duals. -/
theorem isPseudounitary_of_equivalence {D : Type u₂} [Category.{v} D] [Preadditive D]
    [Linear ℂ D] [MonoidalCategory D] [RightRigidCategory D] [IsFusion ℂ C] [IsFusion ℂ D]
    (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear ℂ] [F.IsEquivalence]
    (e : IsTensorEquivalent ℂ C D) (h : IsPseudounitary C) : IsPseudounitary D := by
  obtain ⟨_, h⟩ := h
  refine ⟨inferInstance, ?_⟩
  rw [globalDim_eq_of_equivalence ℂ F, h, FPdimCat_eq_of_isTensorEquivalent ℂ e]

/-- Property. A category with a ribbon structure of positive dimensions is pseudounitary. -/
theorem isPseudounitary_of_isPositiveTwist [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsPositiveTwist (RingHom.id ℂ) θ) : IsPseudounitary C := by
  have := h.1.1
  refine ⟨this, ?_⟩
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  have := Fintype.ofFinite (SimpleClass C)
  rw [h.1.2.globalDim_eq_sum ℂ, FPdimCat, finsum_eq_sum_of_fintype, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.ofReal_pow, ← h.map_ribbonScalarDim_eq_FPdim a, RingHom.id_apply]

end TensorCat.PseudounitarySanity
