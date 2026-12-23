/-
The leading coefficient of the singular vectors in a tensor product of representations of a quantum
group.
-/
import Canon.Published3.QuantumGroup.SimpleHighestWeight
import Canon.Published3.QuantumGroup.WeightRepTensorObj

/-!
# The leading coefficient of a singular vector

Let `M = L(x)` be a simple representation of a quantum group with the highest weight vector `v`.  A
singular vector of a tensor product `M ⊗ N`, one that all the `E_i` kill, is `v ⊗ w` plus terms with
vectors of lower weight in the first factor.  If the weight `x` is big enough, `w` can be any vector
of `N` that has a weight, and it determines the singular vector.

## Main definitions

* `Published3.QuantumGroup.WeightRep.highestWeightSpace M x`: the singular vectors of weight `x`.
* `Published3.QuantumGroup.WeightRep.singularCoefficient hφ N y`: the map from the singular vectors
  of weight `x + y` to the vectors of weight `y` of `N` that sends a singular vector to `w`.
-/

universe u

open TensorProduct

noncomputable section

namespace Published3.QuantumGroup.WeightRep

open _root_.QuantumGroup

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [Field k] {q : kˣ}

/-- The **highest weight space** of weight `x` of a weight representation `M`: the space of its
singular vectors of weight `x`, which are the vectors of weight `x` that all the `E_i` kill. -/
def highestWeightSpace (M : WeightRep D k q) (x : X) : Submodule k M.V :=
  M.weight x ⊓ ⨅ i, LinearMap.ker (M.E i)

variable {M : WeightRep D k q} {x : X} {v : M.V} {φ : Module.Dual k M.V}

/-- The coefficient of a highest weight vector of weight `x` sends the tensors of weight `x + y` to
vectors of weight `y`. -/
theorem IsHighestCoefficient.lid_rTensor_mem (hφ : M.IsHighestCoefficient x v φ)
    (N : WeightRep D k q) {y : X} {t : M.V ⊗[k] N.V} (ht : t ∈ (tensorObj M N).weight (x + y)) :
    TensorProduct.lid k N.V (φ.rTensor N.V t) ∈ N.weight y := by
  refine Submodule.tensorGrading_induction
    (p := fun t => TensorProduct.lid k N.V (φ.rTensor N.V t) ∈ N.weight y) ?_ ?_ ?_ ?_ ht
  · rw [map_zero, map_zero]
    exact zero_mem _
  · intro a b hab m hm n hn
    rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
    by_cases ha : a = x
    · subst ha
      exact Submodule.smul_mem _ _ (add_left_cancel hab ▸ hn)
    · rw [hφ.apply_eq_zero a ha m hm, zero_smul]
      exact zero_mem _
  · intro s t hs ht
    rw [map_add, map_add]
    exact add_mem hs ht
  · intro c t ht
    rw [map_smul, map_smul]
    exact Submodule.smul_mem _ c ht

/-- The **leading coefficient** of the singular vectors of weight `x + y` in a tensor product `M ⊗
N` of representations of a quantum group, where `M` is the simple representation of highest weight
`x`, with the highest weight vector `v`, whose coefficient in the vectors of `M` is the linear form
`φ`. The leading coefficient of `v ⊗ w + ∑ v_j ⊗ w_j`, where the `v_j` have other weights than `x`,
is `w`; it is a vector of weight `y` of `N`.

See more: standard notion (Etingof–Varchenko, Exchange dynamical quantum groups, §2)
Convention: a singular vector of `M ⊗ N` stands for the source's intertwining operator that sends the highest weight vector of a highest weight module to it; the source takes for `M` a Verma module of generic weight, which is simple. -/
def singularCoefficient (hφ : M.IsHighestCoefficient x v φ) (N : WeightRep D k q) (y : X) :
    (tensorObj M N).highestWeightSpace (x + y) →ₗ[k] N.weight y :=
  ((TensorProduct.lid k N.V).toLinearMap ∘ₗ φ.rTensor N.V).restrict fun _ ht =>
    hφ.lid_rTensor_mem N ht.1

end Published3.QuantumGroup.WeightRep

end
