import Canon.Other.Proofs.QuantumInvariant.Hennings.FormalWords
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Computation rules for tensors of formal words

The operations on elementary tensors, reading from the first letter, and the product of the
values of a character on several words.
-/

noncomputable section

open scoped TensorProduct

namespace Canon.BeadCalculus

open SlicedTangle SlicedTangle.StrandTrace

section Rules

variable (k : Type*) {H : Type*} [CommRing k] [Ring H] [Algebra k H]

lemma putBead_tprod {n : ℕ} (i : Fin n) (up : Bool) (a : TensorAlgebra k H)
    (f : Fin n → TensorAlgebra k H) :
    putBead k i up a (PiTensorProduct.tprod k f) =
      PiTensorProduct.tprod k (Function.update f i (if up then a * f i else f i * a)) := by
  change PiTensorProduct.map _ (PiTensorProduct.tprod k f) = _
  rw [PiTensorProduct.map_tprod]
  congr 1
  funext j
  by_cases h : j = i
  · subst h
    cases up <;> simp
  · simp [h]

lemma appendPiece_tprod {n : ℕ} (w : TensorAlgebra k H) (f : Fin n → TensorAlgebra k H) :
    appendPiece k w (PiTensorProduct.tprod k f) = PiTensorProduct.tprod k (Fin.snoc f w) := by
  simp only [appendPiece, LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
    LinearEquiv.coe_coe, PiTensorProduct.tmulEquiv_apply]
  erw [PiTensorProduct.reindex_tprod]
  congr 1
  funext j
  induction j using Fin.lastCases with
  | last => simp [finSumFinEquiv_symm_last]
  | cast j =>
    rw [Fin.snoc_castSucc, show j.castSucc = finSumFinEquiv (Sum.inl j) by ext; simp,
      Equiv.symm_apply_apply]
    rfl

lemma recount_tprod {n m : ℕ} (h : n = m) (f : Fin n → TensorAlgebra k H) :
    recount k h (PiTensorProduct.tprod k f) = PiTensorProduct.tprod k (f ∘ Fin.cast h.symm) := by
  subst h
  simp [recount]

lemma joinPieces_tprod {n : ℕ} (i j : Fin (n + 1)) (h : i ≠ j) (up : Bool)
    (c : TensorAlgebra k H) (f : Fin (n + 1) → TensorAlgebra k H) :
    joinPieces k i j h up c (PiTensorProduct.tprod k f) =
      PiTensorProduct.tprod k (Function.update (f ∘ j.succAbove) (absorb i j h i)
        (if up then f j * c * f (j.succAbove (absorb i j h i))
         else f (j.succAbove (absorb i j h i)) * (c * f j))) := by
  simp only [joinPieces, LinearMap.comp_apply, LinearEquiv.coe_coe]
  erw [PiTensorProduct.reindex_tprod]
  rw [PiTensorProduct.tmulEquiv_symm_apply, TensorProduct.map_tmul, TensorProduct.lift.tmul,
    LinearMap.id_apply, LinearMap.flip_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    PiTensorProduct.subsingletonEquiv_apply_tprod]
  cases up <;>
    simp [putBead_tprod, Equiv.optionEquivSumPUnit, Function.comp_def, mul_assoc]

lemma readFrom_tprod (b : ℕ) {n : ℕ} (x : Fin n → H) :
    readFrom (k := k) b (TensorAlgebra.tprod k H n x) =
      (List.ofFn fun i => x (((finRotate n) ^ b) i)).prod := by
  simp only [readFrom, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    TensorAlgebra.toDirectSum_tensorPower_tprod, ← DirectSum.lof_eq_of k,
    DirectSum.toModule_lof, LinearEquiv.coe_coe]
  erw [PiTensorProduct.reindex_tprod]
  simp [TensorPower.toTensorAlgebra_tprod, TensorAlgebra.tprod_apply, map_list_prod,
    List.map_ofFn, Function.comp_def]

/-- A word of one letter reads as that letter from every base point. -/
lemma readFrom_ι (b : ℕ) (x : H) : readFrom (k := k) b (TensorAlgebra.ι k x) = x := by
  have h : TensorAlgebra.ι k x = TensorAlgebra.tprod k H 1 fun _ => x := by
    simp [TensorAlgebra.tprod_apply]
  rw [h, readFrom_tprod]
  simp

/-- For one factor the tensor product is linear in that factor. -/
lemma tprod_sum_one {M : Type*} [AddCommMonoid M] [Module k M] {ι : Type*} (S : Finset ι)
    (x : ι → M) :
    ∑ e ∈ S, PiTensorProduct.tprod k (fun _ : Fin 1 => x e) =
      PiTensorProduct.tprod k fun _ : Fin 1 => ∑ e ∈ S, x e := by
  have h : ∀ y : M, PiTensorProduct.tprod k (fun _ : Fin 1 => y) =
      (PiTensorProduct.subsingletonEquiv (R := k) (0 : Fin 1)).symm y := fun y => by
    rw [PiTensorProduct.subsingletonEquiv_symm_apply']
  simp only [h, map_sum]

/-- Read from the beginning, a word gives the product of its letters. -/
lemma readFrom_zero :
    readFrom (k := k) (H := H) 0 =
      (TensorAlgebra.lift k (LinearMap.id : H →ₗ[k] H)).toLinearMap := by
  apply LinearMap.ext
  intro w
  conv_rhs => rw [← TensorAlgebra.ofDirectSum_toDirectSum w]
  simp only [readFrom, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  induction (TensorAlgebra.toDirectSum (R := k) (M := H) w) using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | of n t =>
    rw [← DirectSum.lof_eq_of k, DirectSum.toModule_lof]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AlgHom.toLinearMap_apply, pow_zero]
    have : (1 : Equiv.Perm (Fin n)).symm = Equiv.refl _ := rfl
    rw [this, PiTensorProduct.reindex_refl, LinearEquiv.refl_apply]
    congr 1
    exact (DirectSum.toAddMonoid_of
      (fun _ ↦ LinearMap.toAddMonoidHom TensorPower.toTensorAlgebra) _ _).symm

end Rules

variable {k H : Type*} [CommRing k] [Ring H] [Algebra k H] (χ : H →ₐ[k] k)

/-- A character on formal words. -/
def wordChar : TensorAlgebra k H →ₐ[k] k := TensorAlgebra.lift k χ.toLinearMap

/-- The product of the values of a character on several words. -/
def wordsValue (n : ℕ) : (⨂[k] _ : Fin n, TensorAlgebra k H) →ₗ[k] k :=
  PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra k (Fin n) k).compLinearMap fun _ => (wordChar χ).toLinearMap)

lemma wordsValue_tprod {n : ℕ} (f : Fin n → TensorAlgebra k H) :
    wordsValue χ n (PiTensorProduct.tprod k f) = ∏ i, wordChar χ (f i) := by
  simp [wordsValue]

lemma wordsValue_putBead {n : ℕ} (i : Fin n) (up : Bool) (a : TensorAlgebra k H)
    (w : ⨂[k] _ : Fin n, TensorAlgebra k H) :
    wordsValue χ n (putBead k i up a w) = wordChar χ a * wordsValue χ n w := by
  induction w using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    simp only [map_smul, smul_eq_mul]
    refine (congrArg (r * ·) ?_).trans (mul_left_comm _ _ _)
    change wordsValue χ n (PiTensorProduct.map _ (PiTensorProduct.tprod k f)) = _
    rw [PiTensorProduct.map_tprod, wordsValue_tprod, wordsValue_tprod]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => wordChar χ (f j)) (Finset.mem_univ i), ← mul_assoc]
    refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun j hj => ?_)
    · cases up <;> simp [mul_comm]
    · simp [Finset.ne_of_mem_erase hj]
  | add x y hx hy => simp [map_add, hx, hy, mul_add]

lemma wordsValue_appendPiece {n : ℕ} (c : TensorAlgebra k H)
    (w : ⨂[k] _ : Fin n, TensorAlgebra k H) :
    wordsValue χ (n + 1) (appendPiece k c w) = wordChar χ c * wordsValue χ n w := by
  induction w using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    simp only [map_smul, smul_eq_mul]
    refine (congrArg (r * ·) ?_).trans (mul_left_comm _ _ _)
    rw [appendPiece_tprod, wordsValue_tprod, wordsValue_tprod, Fin.prod_univ_castSucc, mul_comm]
    simp [Fin.snoc_castSucc, Fin.snoc_last]
  | add x y hx hy => simp [map_add, hx, hy, mul_add]

lemma wordsValue_recount {n m : ℕ} (h : n = m) (w : ⨂[k] _ : Fin n, TensorAlgebra k H) :
    wordsValue χ m (recount k h w) = wordsValue χ n w := by
  subst h
  simp [recount]

lemma wordsValue_joinPieces {n : ℕ} (i j : Fin (n + 1)) (h : i ≠ j) (up : Bool)
    (c : TensorAlgebra k H) (w : ⨂[k] _ : Fin (n + 1), TensorAlgebra k H) :
    wordsValue χ n (joinPieces k i j h up c w) = wordChar χ c * wordsValue χ (n + 1) w := by
  induction w using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    simp only [map_smul, smul_eq_mul]
    refine (congrArg (r * ·) ?_).trans (mul_left_comm _ _ _)
    rw [joinPieces_tprod, wordsValue_tprod, wordsValue_tprod, Fin.prod_univ_succAbove _ j,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ (absorb i j h i)),
      ← Finset.mul_prod_erase _ (fun l => wordChar χ (f (j.succAbove l)))
        (Finset.mem_univ (absorb i j h i))]
    rw [Finset.prod_congr rfl (g := fun l => wordChar χ (f (j.succAbove l))) fun l hl => by
      simp [Finset.ne_of_mem_erase hl]]
    cases up <;> simp [mul_assoc, mul_left_comm]
  | add x y hx hy => simp [map_add, hx, hy, mul_add]

end Canon.BeadCalculus

end
