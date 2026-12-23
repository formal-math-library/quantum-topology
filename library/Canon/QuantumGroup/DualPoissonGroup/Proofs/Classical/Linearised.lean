/-
The linearisation of the standard bracket at the unit of the dual group.
-/
import Canon.QuantumGroup.DualPoissonGroup.Proofs.Classical.RMatrix

/-!
# The standard bracket at the unit

A tangent vector of `G*` at the unit is a pair `(x + η, y - η)`; both parts are images of the
difference `d = x - y + 2η` under `R'` and `-R`.  In the pairing with `d` the linearised bracket
of two coefficients becomes the Lie bracket of the two images under `R` and `-R'`.

* `QuantumGroup.CartanDatum.factorHalfAdjoint_sub`: the tangent vectors as images of `d`.
* `QuantumGroup.CartanDatum.invariantForm_factorHalfAdjoint`: the linearised coefficient.
* `QuantumGroup.CartanDatum.pairTensor_linearised`: the linearised bracket.
* `QuantumGroup.CartanDatum.invariantForm_half_lie_sub`: the cocycle of the r-matrix.
-/

noncomputable section

open TensorProduct

namespace QuantumGroup.CartanDatum

variable {I : Type*} [DecidableEq I] [Fintype I] (C : CartanDatum I) (hC : C.IsFiniteType)

/-- The maps `R` and `-R'` of the two factors. -/
def factorHalf (s : Fin 2) : Module.End ℂ (Matrix.ToLieAlgebra ℂ C.cartan) :=
  if s = 0 then C.negHalf hC else -C.posHalf hC

/-- Their adjoints `R'` and `-R`. -/
def factorHalfAdjoint (s : Fin 2) : Module.End ℂ (Matrix.ToLieAlgebra ℂ C.cartan) :=
  if s = 0 then C.posHalf hC else -C.negHalf hC

/-- The coefficient of the factor `s` at the tangent vector of `d`. -/
theorem invariantForm_factorHalfAdjoint (s : Fin 2) (d w : Matrix.ToLieAlgebra ℂ C.cartan) :
    C.invariantForm hC (C.factorHalfAdjoint hC s d) w =
      C.invariantForm hC d (C.factorHalf hC s w) := by
  fin_cases s <;>
    simp [factorHalf, factorHalfAdjoint, C.invariantForm_negHalf, C.invariantForm_posHalf]

/-- The tangent vector `(x + η, y - η)` of `G*` comes from `d = x - y + 2η`. -/
theorem factorHalfAdjoint_sub {x y η : Matrix.ToLieAlgebra ℂ C.cartan}
    (hx : x ∈ CartanMatrix.posNilradical C.cartan) (hy : y ∈ CartanMatrix.negNilradical C.cartan)
    (hη : η ∈ CartanMatrix.cartanSpan C.cartan) :
    C.factorHalfAdjoint hC 0 (x - y + (2 : ℂ) • η) = x + η ∧
      C.factorHalfAdjoint hC 1 (x - y + (2 : ℂ) • η) = y - η := by
  obtain ⟨a1, a2, a3⟩ := C.proj_of_mem_pos hC hx
  obtain ⟨b1, b2, b3⟩ := C.proj_of_mem_neg hC hy
  obtain ⟨c1, c2, c3⟩ := C.proj_of_mem_cartan hC hη
  constructor <;>
    simp [factorHalfAdjoint, negHalf, posHalf, a1, a2, a3, b1, b2, b3, c1, c2, c3,
      sub_eq_add_neg, add_comm]

/-- The invariance in the second argument. -/
theorem invariantForm_lie_right (u x w : Matrix.ToLieAlgebra ℂ C.cartan) :
    C.invariantForm hC u ⁅x, w⁆ = -C.invariantForm hC x ⁅u, w⁆ := by
  rw [C.invariantForm_comm hC u, C.invariantForm_lie hC, ← lie_skew u w, map_neg, neg_neg]

/-- **The linearised standard bracket**: with `ρ = r₂₁`, or `-r` for the first factor against the
second, the derivative of the pairing is `B d [aₛ w, aₛ' w']`. -/
theorem pairTensor_linearised (s s' : Fin 2) (d w w' : Matrix.ToLieAlgebra ℂ C.cartan) :
    C.pairTensor hC ⁅C.factorHalfAdjoint hC s d, w⁆ w'
          (if s = 0 ∧ s' = 1 then -C.rMatrix hC else TensorProduct.comm ℂ _ _ (C.rMatrix hC)) +
        C.pairTensor hC w ⁅C.factorHalfAdjoint hC s' d, w'⁆
          (if s = 0 ∧ s' = 1 then -C.rMatrix hC else TensorProduct.comm ℂ _ _ (C.rMatrix hC)) =
      C.invariantForm hC d ⁅C.factorHalf hC s w, C.factorHalf hC s' w'⁆ := by
  rcases em (s = 0 ∧ s' = 1) with ⟨rfl, rfl⟩ | h
  · rw [if_pos ⟨rfl, rfl⟩, map_neg, map_neg, C.pairTensor_rMatrix, C.pairTensor_rMatrix,
      C.invariantForm_negHalf hC _ w', C.invariantForm_lie hC,
      C.invariantForm_lie_right hC (C.negHalf hC w),
      C.invariantForm_factorHalfAdjoint, C.invariantForm_factorHalfAdjoint,
      ← map_neg (C.invariantForm hC d), ← map_neg (C.invariantForm hC d),
      ← map_neg (C.invariantForm hC d), ← map_add]
    refine congrArg (C.invariantForm hC d) ?_
    simp only [factorHalf, one_ne_zero, if_false, if_true, LinearMap.neg_apply, lie_neg,
      posHalf_eq_sub, lie_sub, map_sub]
    linear_combination (norm := module) C.negHalf_lie hC w w'
  · rw [if_neg h, C.pairTensor_comm_rMatrix, C.pairTensor_comm_rMatrix,
      C.invariantForm_posHalf hC _ w', C.invariantForm_lie hC,
      C.invariantForm_lie_right hC (C.posHalf hC w),
      C.invariantForm_factorHalfAdjoint, C.invariantForm_factorHalfAdjoint,
      ← map_neg (C.invariantForm hC d), ← map_add]
    refine congrArg (C.invariantForm hC d) ?_
    fin_cases s <;> fin_cases s' <;>
      first
      | exact absurd ⟨rfl, rfl⟩ h
      | simp only [factorHalf, Fin.zero_eta, Fin.mk_one, one_ne_zero, if_false, if_true,
          LinearMap.neg_apply, neg_lie, lie_neg, posHalf_eq_sub, sub_lie, lie_sub, map_sub]
        linear_combination (norm := module) C.negHalf_lie hC w w'

/-- **The cocycle of the r-matrix** as a difference of the brackets of `R'` and `R`. -/
theorem invariantForm_half_lie_sub (a u v : Matrix.ToLieAlgebra ℂ C.cartan) :
    C.invariantForm hC a (⁅C.posHalf hC u, C.posHalf hC v⁆ - ⁅C.negHalf hC u, C.negHalf hC v⁆) =
      C.invariantForm hC (C.negHalf hC ⁅a, u⁆) v +
        C.invariantForm hC (C.negHalf hC u) ⁅a, v⁆ := by
  rw [C.invariantForm_negHalf hC ⁅a, u⁆, C.invariantForm_lie hC,
    ← C.invariantForm_lie hC (C.negHalf hC u) a v, ← lie_skew (C.negHalf hC u) a, map_neg,
    LinearMap.neg_apply, C.invariantForm_lie hC, ← map_neg, ← map_add]
  congr 1
  simp only [posHalf_eq_sub, sub_lie, lie_sub]
  abel

end QuantumGroup.CartanDatum

end
