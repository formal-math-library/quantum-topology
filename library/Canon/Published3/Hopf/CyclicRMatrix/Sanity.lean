/-
Tests for the universal R-matrix of the group algebra of a finite cyclic group.
-/
import Canon.Published3.Hopf.CyclicRMatrix
import Canon.Hopf.Ribbon
import Canon.Lemmas.Hopf.Ribbon

/-!
# Tests for the R-matrix of a finite cyclic group

* It is a universal R-matrix, and its Drinfeld element is a ribbon element.
* Its value at two characters of the group.
* The group of order two.
-/

namespace Published3

open TensorProduct Coalgebra HopfAlgebra Hopf HandleCalculus

variable {k : Type*} [Field k] {N : ℕ} [NeZero N]

/-- For a primitive character the R-matrix is universal. -/
theorem isUniversalRMatrix_cyclicRMatrix {ψ : AddChar (ZMod N) k} (hψ : ψ.IsPrimitive)
    (hN : (N : k) ≠ 0) : IsUniversalRMatrix k (cyclicRMatrix ψ) :=
  HandleCalculus.isUniversalRMatrix_cyclicRMatrix hψ hN

/-- The Drinfeld element is `N⁻¹ ∑ ψ(a b) [a - b]`. -/
theorem drinfeldElement_cyclicRMatrix (ψ : AddChar (ZMod N) k) :
    drinfeldElement k (cyclicRMatrix ψ) =
      (N : k)⁻¹ • ∑ a : ZMod N, ∑ b : ZMod N, ψ (a * b) • cyclicElt k (a - b) := by
  have hS : ∀ b : ZMod N, antipode k (cyclicElt k b) = cyclicElt k (-b) := fun b => by
    simp [cyclicElt]
  unfold drinfeldElement cyclicRMatrix HandleCalculus.cyclicRMatrix
  simp only [map_smul, map_sum, LinearMap.lTensor_tmul, hS, TensorProduct.comm_tmul,
    LinearMap.mul'_apply, single_ofAdd_mul]
  simp only [neg_add_eq_sub]

/-- The Drinfeld element is a ribbon element, so the group algebra is a ribbon Hopf algebra. -/
theorem isRibbonElement_cyclicRMatrix {ψ : AddChar (ZMod N) k} (hψ : ψ.IsPrimitive)
    (hN : (N : k) ≠ 0) :
    IsRibbonElement k (cyclicRMatrix ψ) (drinfeldElement k (cyclicRMatrix ψ)) := by
  refine (isUniversalRMatrix_cyclicRMatrix hψ hN).isRibbonElement_drinfeldElement
    (fun x => mul_comm _ _) ?_
  have hS : ∀ b : ZMod N, antipode k (cyclicElt k b) = cyclicElt k (-b) := fun b => by
    simp [cyclicElt]
  rw [drinfeldElement_cyclicRMatrix]
  simp only [map_smul, map_sum, hS, neg_sub]
  rw [Finset.sum_comm]
  simp only [mul_comm]

/-- The character `[a] ↦ ψ(p a)` of the group algebra. -/
noncomputable def groupCharacter (ψ : AddChar (ZMod N) k) (p : ZMod N) :
    MonoidAlgebra k (Multiplicative (ZMod N)) →ₐ[k] k :=
  MonoidAlgebra.lift k k (Multiplicative (ZMod N)) (ψ.mulShift p).toMonoidHom

/-- The value of the R-matrix at the characters `[a] ↦ ψ(p a)` and `[a] ↦ ψ(q a)` is `ψ(-p q)`, a
bicharacter of the group of characters. -/
theorem groupCharacter_cyclicRMatrix {ψ : AddChar (ZMod N) k} (hψ : ψ.IsPrimitive)
    (hN : (N : k) ≠ 0)
    (p q : ZMod N) :
    LinearMap.mul' k k (TensorProduct.map (groupCharacter ψ p).toLinearMap
      (groupCharacter ψ q).toLinearMap (cyclicRMatrix ψ)) = ψ (-(p * q)) := by
  have v : ∀ p a : ZMod N, groupCharacter ψ p (cyclicElt k a) = ψ (p * a) := fun p a => by
    simp [groupCharacter, cyclicElt]
  unfold cyclicRMatrix HandleCalculus.cyclicRMatrix
  simp only [map_smul, map_sum, TensorProduct.map_tmul, AlgHom.toLinearMap_apply, v,
    LinearMap.mul'_apply, smul_eq_mul]
  calc (N : k)⁻¹ * ∑ a, ∑ b, ψ (a * b) * (ψ (p * a) * ψ (q * b))
      = (N : k)⁻¹ * ∑ b, ψ (q * b) * ∑ a, ψ (a * (b + p)) := by
        rw [Finset.sum_comm]
        refine congrArg _ (Finset.sum_congr rfl fun b _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
        exact congrArg ψ (by ring)
    _ = ψ (-(p * q)) := by
        simp only [sum_addChar_mul hψ, add_eq_zero_iff_eq_neg, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [mul_neg, mul_comm q p]
        field_simp

/-- The R-matrix of the group of order two with generator `g`:
`2⁻¹ (1 ⊗ 1 + 1 ⊗ g + g ⊗ 1 - g ⊗ g)`. -/
theorem cyclicRMatrix_two (ψ : AddChar (ZMod 2) k) (hψ : ψ 1 = -1) :
    cyclicRMatrix ψ = (2 : k)⁻¹ • (cyclicElt k 0 ⊗ₜ cyclicElt k 0 + cyclicElt k 0 ⊗ₜ cyclicElt k 1 +
      cyclicElt k 1 ⊗ₜ cyclicElt k 0 - cyclicElt k 1 ⊗ₜ[k] cyclicElt k (1 : ZMod 2)) := by
  unfold cyclicRMatrix HandleCalculus.cyclicRMatrix
  have h : ∀ f : ZMod 2 → MonoidAlgebra k (Multiplicative (ZMod 2)) ⊗[k]
      MonoidAlgebra k (Multiplicative (ZMod 2)), ∑ a, f a = f 0 + f 1 := fun f => Fin.sum_univ_two f
  have h' : ∀ x : MonoidAlgebra k (Multiplicative (ZMod 2)) ⊗[k]
      MonoidAlgebra k (Multiplicative (ZMod 2)), (-1 : k) • x = -x := fun x => by
    rw [eq_neg_iff_add_eq_zero]
    nth_rw 2 [← one_smul k x]
    rw [← add_smul, neg_add_cancel, zero_smul]
  simp only [h, mul_zero, mul_one, AddChar.map_zero_eq_one, one_smul, hψ, Nat.cast_ofNat]
  refine congrArg _ ?_
  rw [h']
  abel

end Published3
