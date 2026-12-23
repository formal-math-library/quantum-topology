import Canon.Lemmas.Frobenius.Basic
import Canon.Lemmas.Frobenius.Examples
import Canon.Published3.Frobenius.Coalgebra
import Canon.Published3.Frobenius.Structures
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# Tests of the coalgebra of a Frobenius algebra

* The coalgebra satisfies the Frobenius law, and every coalgebra structure with this law comes from
  exactly one Frobenius structure.
* Values: the coalgebra of `S_1` is Mathlib's coalgebra on the ground ring, and that of the matrices
  with the trace is the one of the library.
* Non-example: the group algebra of the group of order two with the comultiplication `g ↦ g ⊗ g`.
-/

namespace Published3.Frobenius.CoalgebraTests

open scoped TensorProduct

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- The coalgebra of a Frobenius structure satisfies the Frobenius law. -/
theorem frobeniusAlgebra_coalgebra (F : Algebra.FrobeniusStructure k A) :
    @FrobeniusAlgebra k A _ _ _ (coalgebra F) :=
  let := coalgebra F
  { comul_comp_mul_eq_rTensor := by
      change comul F ∘ₗ _ = _ ∘ₗ _ ∘ₗ (comul F).lTensor A
      rw [comul_eq_comulOf]
      exact _root_.Frobenius.CentralTensor.comulOf_comp_mul'_eq_rTensor _ F.isBimoduleCentral
    comul_comp_mul_eq_lTensor := by
      change comul F ∘ₗ _ = _ ∘ₗ _ ∘ₗ (comul F).rTensor A
      rw [comul_eq_comulOf]
      exact _root_.Frobenius.CentralTensor.comulOf_comp_mul'_eq_lTensor _ }

/-- Every coalgebra structure that satisfies the Frobenius law comes from exactly one Frobenius
structure. -/
theorem existsUnique_coalgebra_eq (c : Coalgebra k A) (h : FrobeniusAlgebra k A) :
    ∃! F : Algebra.FrobeniusStructure k A, coalgebra F = c := by
  refine ⟨{ counit := Coalgebra.counit
            copairing := Coalgebra.comul 1
            isBimoduleCentral w := by
              rw [← FrobeniusAlgebra.comul_mul_eq_tmul_one_mul,
                ← FrobeniusAlgebra.comul_mul_eq_mul_one_tmul, mul_one, one_mul]
            lid_rTensor_copairing := by simp
            rid_lTensor_copairing := by simp }, ?_, fun F hF => ?_⟩
  · exact FrobeniusAlgebra.coalgebra_eq_of_counit_eq _ _ (frobeniusAlgebra_coalgebra _) h rfl
  · subst hF
    have : F.copairing = comul F 1 := by
      rw [comul_eq_comulOf]
      simp [← Algebra.TensorProduct.one_def]
    cases F
    exact (Algebra.FrobeniusStructure.mk.injEq ..).mpr ⟨rfl, this⟩

/-- The coalgebra of `S_1` is Mathlib's coalgebra on the ground ring. -/
theorem coalgebra_groundRing : coalgebra (groundRing (1 : kˣ)) = CommSemiring.toCoalgebra k :=
  FrobeniusAlgebra.coalgebra_eq_of_counit_eq _ _ (frobeniusAlgebra_coalgebra _)
    (FrobeniusAlgebra.self k) (LinearMap.ext fun x => by
      change ((1⁻¹ : kˣ) : k) * x = x
      simp)

/-- The coalgebra of the matrices with the trace is the one of the library. -/
theorem coalgebra_matrix (n : Type*) [Fintype n] [DecidableEq n] :
    coalgebra (matrix k n) = _root_.Frobenius.matrixCoalgebra k n :=
  FrobeniusAlgebra.coalgebra_eq_of_counit_eq _ _ (frobeniusAlgebra_coalgebra _)
    (FrobeniusAlgebra.of_copairing _ _ _ _ _ _) rfl

/-- The comultiplication `g ↦ g ⊗ g` and the counit `g ↦ 1` of the group algebra of the group of
order two do not come from a Frobenius structure. -/
theorem coalgebra_ne_monoidAlgebra
    (F : Algebra.FrobeniusStructure ℤ (MonoidAlgebra ℤ (Multiplicative (ZMod 2)))) :
    coalgebra F ≠ MonoidAlgebra.instCoalgebra ℤ ℤ (Multiplicative (ZMod 2)) := by
  intro h
  have : FrobeniusAlgebra ℤ (MonoidAlgebra ℤ (Multiplicative (ZMod 2))) :=
    h ▸ frobeniusAlgebra_coalgebra F
  have e := FrobeniusAlgebra.eq_counit_smul_one_of_bialgebra (R := ℤ)
    (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℤ))
  have e' := congrArg (fun a => a.coeff (Multiplicative.ofAdd (1 : ZMod 2))) e
  have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  simp [MonoidAlgebra.one_def, hne] at e'

end Published3.Frobenius.CoalgebraTests
