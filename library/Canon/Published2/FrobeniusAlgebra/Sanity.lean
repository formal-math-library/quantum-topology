/-
Tests for the trivial Frobenius algebra and for direct sums of Frobenius algebras.
-/
import Canon.Frobenius.Triple
import Canon.Published2.FrobeniusAlgebra
import Canon.RingTheory.Frobenius.Monoidal

/-!
# Tests for the trivial Frobenius algebra and for direct sums

The values of the counits and of the copairings, on `ℚ` and on `ℚ × ℚ`; the distinguished elements;
the comparison with the two monoidal structures on the category of Frobenius algebras over a field:
the trivial algebra is the unit for the tensor product, and the direct sum is the product for the
other one.
-/

namespace Published2.FrobeniusAlgebraSanity

open FrobeniusAlgebra
open scoped TensorProduct

section Ring

variable (k : Type*) [CommRing k]

/-- Value. The counit of the trivial Frobenius algebra is the identity. -/
theorem ground_counit (a : k) : (ground k).counit a = a := rfl

/-- Value. The distinguished element of the trivial Frobenius algebra, the product of the two
factors of the copairing, is `1`. -/
theorem ground_distinguished : LinearMap.mul' k k (ground k).copairing = 1 := by
  simp [ground]

/-- Property. The trivial Frobenius algebra is a Frobenius algebra in the form of a triple
`(A, ε, e)`. -/
theorem ground_isFrobeniusTriple :
    Frobenius.IsFrobeniusTriple (ground k).counit (ground k).copairing :=
  ⟨(ground k).isBimoduleCentral, (ground k).lid_rTensor_copairing,
    (ground k).rid_lTensor_copairing⟩

variable {k} {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  (F : Algebra.FrobeniusStructure k A) (G : Algebra.FrobeniusStructure k B)

/-- Value. The counit of a direct sum is the sum of the two counits. -/
theorem directSum_counit (a : A) (b : B) :
    (directSum F G).counit (a, b) = F.counit a + G.counit b := rfl

/-- Value. The distinguished element of a direct sum is the pair of the distinguished elements of
the summands. -/
theorem directSum_distinguished : LinearMap.mul' k (A × B) (directSum F G).copairing =
    (LinearMap.mul' k A F.copairing, LinearMap.mul' k B G.copairing) := by
  have h₁ : ∀ x : A ⊗[k] A, LinearMap.mul' k (A × B)
      (TensorProduct.map (LinearMap.inl k A B) (LinearMap.inl k A B) x) =
        (LinearMap.mul' k A x, 0) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]; rfl
    | tmul a b => simp
    | add y z hy hz => simp only [map_add, hy, hz, Prod.mk_add_mk, add_zero]
  have h₂ : ∀ x : B ⊗[k] B, LinearMap.mul' k (A × B)
      (TensorProduct.map (LinearMap.inr k A B) (LinearMap.inr k A B) x) =
        (0, LinearMap.mul' k B x) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]; rfl
    | tmul a b => simp
    | add y z hy hz => simp only [map_add, hy, hz, Prod.mk_add_mk, add_zero]
  rw [directSum, map_add, h₁, h₂, Prod.mk_add_mk, add_zero, zero_add]

/-- Property. The two summands are orthogonal for the pairing `(x, y) ↦ ε (x y)` of the direct
sum. -/
theorem directSum_orthogonal (a : A) (b : B) :
    (directSum F G).counit ((a, 0) * (0, b)) = 0 := by
  simp [directSum]

/-- Value. The copairing of the direct sum of two trivial Frobenius algebras is
`e₁ ⊗ e₁ + e₂ ⊗ e₂`, for the two idempotents `e₁ = (1, 0)` and `e₂ = (0, 1)`. -/
theorem directSum_ground_copairing : (directSum (ground k) (ground k)).copairing =
    ((1, 0) : k × k) ⊗ₜ[k] ((1, 0) : k × k) + ((0, 1) : k × k) ⊗ₜ[k] ((0, 1) : k × k) := by
  simp [directSum, ground]

end Ring

/-- Example. In the direct sum of two copies of the trivial Frobenius algebra `ℚ` the element
`(2, 3)` has the counit `5`. -/
theorem rational_value : (directSum (ground ℚ) (ground ℚ)).counit (2, 3) = 5 := by
  norm_num [directSum, ground]

/-- Non-example. No Frobenius algebra structure on `ℚ × ℚ` has the counit `(a, b) ↦ a` of the first
summand alone: the sum of the two counits is needed. -/
theorem fst_ne_counit (F : Algebra.FrobeniusStructure ℚ (ℚ × ℚ)) :
    F.counit ≠ LinearMap.fst ℚ ℚ ℚ := by
  intro hF
  have h₁ : ∀ x : (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ), TensorProduct.lid ℚ (ℚ × ℚ) (F.counit.rTensor (ℚ × ℚ)
      (((0, 1) : ℚ × ℚ) ⊗ₜ[ℚ] (1 : ℚ × ℚ) * x)) = 0 := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [hF]
    | add y z hy hz => rw [mul_add, map_add, map_add, hy, hz, add_zero]
  have h₂ : ∀ x : (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ), TensorProduct.lid ℚ (ℚ × ℚ) (F.counit.rTensor (ℚ × ℚ)
      (x * (1 : ℚ × ℚ) ⊗ₜ[ℚ] ((0, 1) : ℚ × ℚ))) =
        TensorProduct.lid ℚ (ℚ × ℚ) (F.counit.rTensor (ℚ × ℚ) x) * (0, 1) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add y z hy hz => rw [add_mul, map_add, map_add, hy, hz, map_add, map_add, add_mul]
  have h₃ := h₁ F.copairing
  rw [F.isBimoduleCentral, h₂, F.lid_rTensor_copairing, one_mul] at h₃
  exact one_ne_zero (congrArg Prod.snd h₃)

section Field

variable (K : Type*) [Field K]

/-- Property. The trivial Frobenius algebra over a field is the unit object for the tensor product
of Frobenius algebras. -/
theorem ground_eq_tensorUnit :
    (CommFrobeniusAlgebra.monoidalCategories K).2.tensorUnit.form = (ground K).counit := rfl

/-- Property. Over a field, the direct sum has the same algebra and the same counit as the
product in the category of commutative Frobenius algebras with the direct sum. -/
theorem directSum_eq_tensorObj (A B : CommFrobeniusAlgebra K)
    (F : Algebra.FrobeniusStructure K A) (G : Algebra.FrobeniusStructure K B)
    (hF : F.counit = A.form) (hG : G.counit = B.form) :
    ((CommFrobeniusAlgebra.monoidalCategories K).1.tensorObj A B).form =
      (directSum F G).counit := by
  change A.form.coprod B.form = F.counit.coprod G.counit
  rw [hF, hG]

end Field

end Published2.FrobeniusAlgebraSanity
