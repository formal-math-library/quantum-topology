import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Canon.Published3.QuantumSl2.TensorWeight
import Canon.QuantumSl2.Tensor

/-!
# Tests of the weights of tensors of basis vectors

* `K` acts on a tensor of basis vectors by `q` to its weight, in a tensor product of any number of
  weight modules;
* the formula for irreducible modules, by their highest weights and by their dimensions;
* in the official tensor powers of a weight module the basis vectors have these weights;
* the highest and the lowest weight, and the step between neighbouring labels;
* values in `V₁ ⊗ V₁ ⊗ V₁` and in `V₂ ⊗ V₁`; the weight is not the number of factors.
-/

namespace Published3

open CategoryTheory MonoidalCategory
open _root_.QuantumSl2

variable {k : Type*} [Field k] {q : kˣ} {J : Type*} [Fintype J]

/-- Property. The generator `K` multiplies the tensor of the basis vectors `x j` by `q` to the power
`tensorWeight X x`. -/
theorem map_K_tprod (X : J → WeightModuleB q) (x : ∀ j, (X j).ι) :
    PiTensorProduct.map (fun j => (X j).K.mulVecLin)
        (PiTensorProduct.tprod k fun j => (Pi.single (x j) 1 : (X j).ι → k)) =
      ((q ^ tensorWeight X x : kˣ) : k) •
        PiTensorProduct.tprod k fun j => (Pi.single (x j) 1 : (X j).ι → k) := by
  have h : ∀ j, (X j).K.mulVecLin (Pi.single (x j) 1 : (X j).ι → k) =
      ((q ^ (X j).wt (x j) : kˣ) : k) • (Pi.single (x j) 1 : (X j).ι → k) := by
    intro j
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, WeightModuleB.K]
    funext i
    rw [Matrix.col_apply, Matrix.diagonal_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hi : i = x j
    · rw [if_pos hi, if_pos hi, hi, mul_one]
    · rw [if_neg hi, if_neg hi, mul_zero]
  rw [PiTensorProduct.map_tprod, funext h, MultilinearMap.map_smul_univ, tensorWeight]
  congr 1
  rw [← Units.coe_prod]
  congr 1
  exact (map_sum (zmultiplesHom (Additive kˣ) (Additive.ofMul q)) _ _).symm

/-- Property. In a tensor product of irreducible modules of the highest weights `n j` the tensor
with the labels `x j` has the weight `∑ j, (n j - 2 * x j)`. -/
theorem tensorWeight_weylModule (n : J → ℕ) (x : ∀ j, Fin (n j + 1)) :
    tensorWeight (fun j => weylModule q (n j)) x = ∑ j, ((n j : ℤ) - 2 * (x j : ℕ)) :=
  rfl

/-- Property. The formula of the source, for `m` irreducible modules of the dimensions `n j`: the
exponent `n_1 + ⋯ + n_m - 2 i_1 - ⋯ - 2 i_m - m`. -/
theorem tensorWeight_dim {m : ℕ} (n : Fin m → ℕ) (hn : ∀ j, 1 ≤ n j)
    (i : ∀ j, Fin (n j - 1 + 1)) :
    tensorWeight (fun j => weylModule q (n j - 1)) i =
      ∑ j, (n j : ℤ) - ∑ j, 2 * ((i j : ℕ) : ℤ) - m := by
  have h : ∀ j, ((n j - 1 : ℕ) : ℤ) - 2 * ((i j : ℕ) : ℤ) =
      (n j : ℤ) - 2 * ((i j : ℕ) : ℤ) - 1 := fun j => by
    rw [Nat.cast_sub (hn j), Nat.cast_one]
    ring
  rw [tensorWeight_weylModule, Finset.sum_congr rfl fun j _ => h j, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]

/-- Property. The basis of the `m`-th tensor power of a weight module in the monoidal category of
weight modules is indexed by the families of `m` basis vectors, the first factor being split off at
each step, and the weight of a basis vector of the tensor power is `tensorWeight`. -/
theorem exists_equiv_tensorPow (X : WeightModuleB q) :
    ∃ e : ∀ m : ℕ, (Fin m → X.ι) ≃ (BraidRep.tensorPow X m).ι,
      (∀ m (i : X.ι) (x : Fin m → X.ι), e (m + 1) (Fin.cons i x) = (i, e m x)) ∧
        ∀ m (x : Fin m → X.ι),
          (BraidRep.tensorPow X m).wt (e m x) = tensorWeight (fun _ => X) x := by
  let e : ∀ m : ℕ, (Fin m → X.ι) ≃ (BraidRep.tensorPow X m).ι := fun m =>
    Nat.rec (motive := fun m => (Fin m → X.ι) ≃ (BraidRep.tensorPow X m).ι)
      (Equiv.ofUnique (Fin 0 → X.ι) Unit)
      (fun m e => (Fin.consEquiv fun _ : Fin (m + 1) => X.ι).symm.trans
        ((Equiv.refl X.ι).prodCongr e)) m
  have he : ∀ m (i : X.ι) (x : Fin m → X.ι), e (m + 1) (Fin.cons i x) = (i, e m x) :=
    fun m i x => rfl
  refine ⟨e, he, fun m => ?_⟩
  induction m with
  | zero => exact fun x => rfl
  | succ m ih =>
    intro x
    obtain ⟨i, y, rfl⟩ : ∃ i y, x = Fin.cons i y := ⟨x 0, Fin.tail x, (Fin.cons_self_tail x).symm⟩
    rw [he, tensorWeight, Fin.sum_univ_succ]
    change X.wt i + (BraidRep.tensorPow X m).wt (e m y) = _
    rw [ih y]
    rfl

/-- Property. The weight of a tensor splits off one factor: with the first factor `X 0` the rest is
the weight in the tensor product of the other factors. -/
theorem tensorWeight_succ {m : ℕ} (X : Fin (m + 1) → WeightModuleB q) (x : ∀ j, (X j).ι) :
    tensorWeight X x =
      (X 0).wt (x 0) + tensorWeight (fun j : Fin m => X j.succ) fun j => x j.succ :=
  Fin.sum_univ_succ _

/-- Property. Changing one factor of the tensor changes the weight by the difference of the weights
of the old and the new factor. For an irreducible module, a label greater by one gives a weight less
by two. -/
theorem tensorWeight_update [DecidableEq J] (X : J → WeightModuleB q) (x : ∀ j, (X j).ι) (j : J)
    (i : (X j).ι) :
    tensorWeight X (Function.update x j i) = tensorWeight X x - (X j).wt (x j) + (X j).wt i := by
  have h : ∀ l, (X l).wt (Function.update x j i l) =
      Function.update (fun l => (X l).wt (x l)) j ((X j).wt i) l := by
    intro l
    by_cases hl : l = j
    · subst hl
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hl, Function.update_of_ne hl]
  rw [tensorWeight, Finset.sum_congr rfl fun l _ => h l, Finset.sum_update_of_mem
    (Finset.mem_univ j), tensorWeight, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
    Finset.sdiff_singleton_eq_erase]
  ring

/-- Property. In the tensor power `V_n^{⊗m}` the weights lie between `-m n` and `m n`; the greatest
is that of `v_0 ⊗ ⋯ ⊗ v_0` and the least that of `v_n ⊗ ⋯ ⊗ v_n`. -/
theorem tensorWeight_range (m n : ℕ) (x : Fin m → Fin (n + 1)) :
    tensorWeight (fun _ : Fin m => weylModule q n) (fun _ => (0 : Fin (n + 1))) = m * n ∧
      tensorWeight (fun _ : Fin m => weylModule q n) (fun _ => Fin.last n) = -(m * n) ∧
        |tensorWeight (fun _ : Fin m => weylModule q n) x| ≤ m * n := by
  refine ⟨?_, ?_, ?_⟩
  · rw [tensorWeight_weylModule]
    simp
  · rw [tensorWeight_weylModule]
    simp only [Fin.val_last, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · rw [tensorWeight_weylModule]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (n : ℤ) fun j _ => ?_).trans_eq ?_
    · have := (x j).is_lt
      exact abs_le.2 ⟨by omega, by omega⟩
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Value. In `V_1 ⊗ V_1 ⊗ V_1` the tensor `v_0 ⊗ v_1 ⊗ v_0` has the weight `1`, and
`v_1 ⊗ v_1 ⊗ v_0` the weight `-1`. -/
theorem tensorWeight_three :
    tensorWeight (fun _ : Fin 3 => weylModule q 1) (![0, 1, 0] : Fin 3 → Fin 2) = 1 ∧
      tensorWeight (fun _ : Fin 3 => weylModule q 1) (![1, 1, 0] : Fin 3 → Fin 2) = -1 := by
  constructor <;> rw [tensorWeight_weylModule] <;> simp [Fin.sum_univ_three]

/-- Value. In `V_2 ⊗ V_1` the tensor `v_0 ⊗ v_1` has the weight `2 - 1 = 1`. -/
theorem tensorWeight_two_one (x : ∀ j : Fin 2, Fin ((![2, 1] : Fin 2 → ℕ) j + 1))
    (h0 : (x 0 : ℕ) = 0) (h1 : (x 1 : ℕ) = 1) :
    tensorWeight (fun j : Fin 2 => weylModule q ((![2, 1] : Fin 2 → ℕ) j)) x = 1 := by
  rw [tensorWeight_weylModule, Fin.sum_univ_two, h0, h1]
  simp

/-- Degenerate case. The empty tensor product has one basis vector, of weight `0`. -/
theorem tensorWeight_empty [IsEmpty J] (X : J → WeightModuleB q) (x : ∀ j, (X j).ι) :
    tensorWeight X x = 0 :=
  Finset.sum_of_isEmpty _

/-- Non-example. The weight is not the number of raised labels, nor does it only depend on which
labels are zero: in `V_2 ⊗ V_2` the tensors `v_0 ⊗ v_1` and `v_0 ⊗ v_2` have the weights `2` and
`0`. -/
theorem tensorWeight_ne :
    tensorWeight (fun _ : Fin 2 => weylModule q 2) (![0, 1] : Fin 2 → Fin 3) ≠
      tensorWeight (fun _ : Fin 2 => weylModule q 2) (![0, 2] : Fin 2 → Fin 3) := by
  rw [tensorWeight_weylModule, tensorWeight_weylModule]
  simp [Fin.sum_univ_two]

end Published3
