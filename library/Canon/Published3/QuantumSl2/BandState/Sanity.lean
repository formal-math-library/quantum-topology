/-
Tests for the states of a band of coloured strands.
-/
import Canon.Published3.QuantumSl2.BandState
import Canon.QuantumSl2.Tensor
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.StdBasis

namespace Published3

namespace QuantumSl2

namespace BandStateSanity

open _root_.QuantumSl2 _root_.QuantumSl2.WeightModuleB

open scoped TensorProduct

/-! ### The standard basis of the tensor product -/

/-- The tensor product `V_{j 0} ⊗ (V_{j 1} ⊗ ⋯)` of the irreducible modules of the colours of a
band, in the library's category of weight modules of quantum `sl₂`. -/
def bandModule {k : Type*} [Field k] (q : kˣ) : {m : ℕ} → (Fin m → ℕ) → WeightModuleB q
  | 0, _ => WeightModuleB.unit
  | _ + 1, j => tensorObj (weylModule q (j 0)) (bandModule q (Fin.tail j))

/-- The states of a band label the basis vectors of the tensor product of the irreducible modules
of its colours, and the weight of a state is the weight of its basis vector. -/
theorem exists_equiv_bandModule {k : Type*} [Field k] (q : kˣ) {m : ℕ} (j : Fin m → ℕ) :
    ∃ e : BandState j ≃ (bandModule q j).ι, ∀ x, (bandModule q j).wt (e x) = bandWeight x := by
  induction m with
  | zero =>
    refine ⟨⟨fun _ => (), fun _ i => i.elim0, fun x => funext fun i => i.elim0, fun _ => rfl⟩,
      fun x => ?_⟩
    simp [bandWeight, bandModule]
  | succ m ih =>
    obtain ⟨e, he⟩ := ih (Fin.tail j)
    refine ⟨(Fin.consEquiv fun i => Fin (j i + 1)).symm.trans
      (Equiv.prodCongr (Equiv.refl _) e), fun x => ?_⟩
    have h := he (Fin.tail x)
    change ((j 0 : ℤ) - 2 * (x 0 : ℕ)) + (bandModule q (Fin.tail j)).wt (e (Fin.tail x)) = _
    rw [h]
    exact (Fin.sum_univ_succ fun i => (j i : ℤ) - 2 * (x i : ℕ)).symm

/-- The states of a band label a basis of the tensor product of spaces with bases `e_0, …, e_n`:
the state `x` labels the tensor product of the vectors `e_{x i}`. -/
theorem exists_basis {k : Type*} [Field k] {m : ℕ} (j : Fin m → ℕ) :
    ∃ b : Module.Basis (BandState j) k (⨂[k] i, (Fin (j i + 1) → k)),
      ∀ x, b x = ⨂ₜ[k] i, (Pi.single (x i) 1 : Fin (j i + 1) → k) :=
  ⟨Basis.piTensorProduct fun i => Pi.basisFun k (Fin (j i + 1)), fun x => by
    simp [Basis.piTensorProduct_apply, Pi.basisFun_apply]⟩

/-- The number of states is the product of the dimensions of the modules. -/
theorem card_bandState {m : ℕ} (j : Fin m → ℕ) :
    Fintype.card (BandState j) = ∏ i, (j i + 1) :=
  (Fintype.card_pi).trans (by simp)

/-- Two strands of the colours `2` and `1` have `3 * 2` states. -/
theorem card_two_one : Fintype.card (BandState ![2, 1]) = 6 := by decide

/-! ### Weights -/

/-- The state with all labels `0` has the highest weight, the sum of the colours. -/
theorem bandWeight_zero {m : ℕ} (j : Fin m → ℕ) :
    bandWeight (fun _ => 0 : BandState j) = ∑ i, (j i : ℤ) := by
  simp [bandWeight]

/-- The weight of a state is at most the sum of the colours. -/
theorem bandWeight_le {m : ℕ} {j : Fin m → ℕ} (x : BandState j) :
    bandWeight x ≤ ∑ i, (j i : ℤ) :=
  Finset.sum_le_sum fun i _ => by omega

/-- The state with the labels `j i - x i` has the opposite weight. -/
theorem bandWeight_rev {m : ℕ} {j : Fin m → ℕ} (x : BandState j) :
    bandWeight (fun i => (x i).rev : BandState j) = -bandWeight x := by
  unfold bandWeight
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ((x i).rev : ℕ) = j i + 1 - (x i + 1) := Fin.val_rev (x i)
  have hx := (x i).is_lt
  change (j i : ℤ) - 2 * ((x i).rev : ℕ) = -((j i : ℤ) - 2 * (x i : ℕ))
  omega

/-- The states of two strands of colour `1` have the weights `2`, `0`, `0` and `-2`. -/
theorem weights_one_one :
    (bandWeight (![0, 0] : BandState fun _ : Fin 2 => 1),
      bandWeight (![0, 1] : BandState fun _ : Fin 2 => 1),
      bandWeight (![1, 0] : BandState fun _ : Fin 2 => 1),
      bandWeight (![1, 1] : BandState fun _ : Fin 2 => 1)) = (2, 0, 0, -2) := by decide

end BandStateSanity

end QuantumSl2

end Published3
