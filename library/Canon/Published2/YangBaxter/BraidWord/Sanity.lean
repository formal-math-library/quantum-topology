import Canon.Published2.YangBaxter.BraidWord
import Canon.LinearAlgebra.TensorPowerSite.Sanity
import Canon.RepresentationTheory.QuantumGroup.YangBaxter.Sanity

/-!
# Tests of the operator of a braid word

* For an enhanced Yang–Baxter operator it is the action of the braid of the word.
* For the exchange of the two factors it permutes the factors of the tensor power.
* For an operator that does not satisfy the Yang–Baxter equation the two words of the braid relation
  have different operators.
-/

namespace Published2.YangBaxterSanity.BraidWord

open scoped TensorProduct
open Published2.YangBaxter TensorPower.AdjacentOperatorSanity
open TensorPower (adjacentOperator)

/-! ### Words -/

section Word

variable {k : Type*} [CommSemiring k] {V : Type*} [AddCommMonoid V] [Module k V]
  (R : V ⊗[k] V ≃ₗ[k] V ⊗[k] V) (n : ℕ)

theorem wordOperator_append (w w' : List (Fin (n - 1) × Bool)) :
    wordOperator R n (w ++ w') = wordOperator R n w * wordOperator R n w' := by
  rw [wordOperator, List.map_append, List.prod_append]
  rfl

/-- A letter followed by its inverse acts as the identity. -/
theorem wordOperator_cancel (i : Fin (n - 1)) (b : Bool) :
    wordOperator R n [(i, b), (i, !b)] = 1 := by
  have h : (R.toLinearMap * R.symm.toLinearMap : Module.End k (V ⊗[k] V)) = 1 :=
    LinearMap.ext R.apply_symm_apply
  have h' : (R.symm.toLinearMap * R.toLinearMap : Module.End k (V ⊗[k] V)) = 1 :=
    LinearMap.ext R.symm_apply_apply
  cases b <;> simp [wordOperator, ← adjacentOperator_mul, h, h', adjacentOperator_one]

end Word

/-! ### The braid group -/

section Braid

open Braid

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem mk_cons {n : ℕ} (i : Fin (n - 1)) (b : Bool) (w : List (Fin (n - 1) × Bool)) :
    BraidGroup.mk n (FreeGroup.mk ((i, b) :: w)) =
      (if b then BraidGroup.σ i else (BraidGroup.σ i)⁻¹) * BraidGroup.mk n (FreeGroup.mk w) := by
  have h : FreeGroup.mk ((i, b) :: w) =
      (if b then FreeGroup.of i else (FreeGroup.of i)⁻¹) * FreeGroup.mk w := by
    cases b <;> simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
  rw [h, map_mul]
  cases b <;> rfl

/-- For an enhanced Yang–Baxter operator the operator of a word is the action of its braid. -/
theorem wordOperator_eq_braidRepresentation (S : EnhancedYangBaxterOperator K V) (n : ℕ)
    (w : List (Fin (n - 1) × Bool)) :
    wordOperator S.R n w =
      (S.braidRepresentation n (BraidGroup.mk n (FreeGroup.mk w))).toLinearMap := by
  induction w with
  | nil =>
    rw [show FreeGroup.mk ([] : List (Fin (n - 1) × Bool)) = 1 from rfl, map_one, map_one]
    rfl
  | cons l w ih =>
    obtain ⟨i, b⟩ := l
    rw [mk_cons, map_mul, ← List.singleton_append, wordOperator_append, ih]
    change _ = (S.braidRepresentation n
      (if b then BraidGroup.σ i else (BraidGroup.σ i)⁻¹)).toLinearMap * _
    congr 1
    rw [wordOperator, List.map_singleton, List.prod_singleton, adjacentOperator_eq_adjacentSite]
    cases b
    · exact (EnhancedYangBaxterSanity.braidRepresentation_σ_inv S n i).symm
    · exact (EnhancedYangBaxterSanity.braidRepresentation_σ S n i).symm

end Braid

/-! ### Examples -/

section Example

variable {k : Type*} [CommSemiring k] {V : Type*} [AddCommMonoid V] [Module k V]

/-- For the exchange of the two factors the words permute the factors. -/
theorem wordOperator_comm_tprod (f : Fin 3 → V) :
    wordOperator (TensorProduct.comm k V V) 3 [(0, true), (1, false)] (PiTensorProduct.tprod k f) =
      PiTensorProduct.tprod k ![f 2, f 0, f 1] := by
  have h : wordOperator (TensorProduct.comm k V V) 3 [(0, true), (1, false)] =
      adjacentOperator k V 3 0 (TensorProduct.comm k V V) *
        adjacentOperator k V 3 1 (TensorProduct.comm k V V) := by
    simp [wordOperator]
  rw [h, Module.End.mul_apply, adjacentOperator_comm_tprod 3 1 1 2 rfl rfl,
    adjacentOperator_comm_tprod 3 0 0 1 rfl rfl]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- An operator `S ⊗ id` acts on a pure tensor by `S` on one factor. -/
theorem adjacentOperator_congr_tprod (S : V ≃ₗ[k] V) (n : ℕ) (i : Fin (n - 1)) (a : Fin n)
    (ha : (a : ℕ) = i) (f : Fin n → V) :
    adjacentOperator k V n i (TensorProduct.congr S (LinearEquiv.refl k V))
      (PiTensorProduct.tprod k f) = PiTensorProduct.tprod k (Function.update f a (S (f a))) := by
  have hi := i.isLt
  have h := adjacentOperator_map_tprod n i a ⟨i + 1, by omega⟩ ha rfl S.toLinearMap LinearMap.id f
  have hb : f ⟨i + 1, by omega⟩ = Function.update f a (S (f a)) ⟨i + 1, by omega⟩ := by
    rw [Function.update_of_ne]
    intro h
    rw [← h] at ha
    simp at ha
  refine h.trans ?_
  rw [LinearMap.id_apply, hb]
  exact congrArg _ (Function.update_eq_self _ _)

/-- For the operator `S ⊗ id`, which does not satisfy the Yang–Baxter equation, the two words of
the braid relation have different operators. -/
theorem wordOperator_braid_ne (S : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ))
    (hS : ∀ x, S x = ![2 * x 0, x 1]) :
    wordOperator (TensorProduct.congr S (LinearEquiv.refl ℚ _)) 3
      [(0, true), (1, true), (0, true)] ≠
    wordOperator (TensorProduct.congr S (LinearEquiv.refl ℚ _)) 3
      [(1, true), (0, true), (1, true)] := by
  intro h
  have h1 := congrArg (coordProd 3 ![0, 1, 0])
    (LinearMap.congr_fun h (PiTensorProduct.tprod ℚ ![![1, 0], ![0, 1], ![1, 0]]))
  simp only [wordOperator, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Module.End.mul_apply, Module.End.one_apply, if_true] at h1
  rw [adjacentOperator_congr_tprod S 3 0 0 rfl, adjacentOperator_congr_tprod S 3 1 1 rfl,
    adjacentOperator_congr_tprod S 3 0 0 rfl, adjacentOperator_congr_tprod S 3 1 1 rfl,
    adjacentOperator_congr_tprod S 3 0 0 rfl, adjacentOperator_congr_tprod S 3 1 1 rfl] at h1
  simp [coordProd_tprod, hS, Fin.prod_univ_three] at h1

end Example

end Published2.YangBaxterSanity.BraidWord
