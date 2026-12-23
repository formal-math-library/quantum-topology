/-
Tensor products of representations of a Lie algebra, and spaces of highest weight vectors.
-/
import Canon.Published2.KacMoody.TriangularParts
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Highest weight vectors in tensor products

A Lie algebra acts on the tensor product of finitely many representations by the Leibniz rule. In a
representation of the Lie algebra of a Cartan matrix the highest weight vectors of a given weight,
with zero, form a subspace.

## Main definitions

* `Published2.HighestWeightVectors.tensorProduct ρ`: the tensor product of representations `ρ j`.
  For one representation repeated `n` times it is the `n`-th tensor power.
* `Published2.HighestWeightVectors.highestWeightVectors ρ μ`: the space of the highest weight
  vectors of weight `μ`.
-/

open scoped TensorProduct
open QuantumGroup.ReductiveDatum.lieAlgebra

namespace Published2.HighestWeightVectors

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

section TensorProduct

variable {J : Type*} [DecidableEq J] {V : J → Type*} [∀ j, AddCommGroup (V j)]
  [∀ j, Module R (V j)]

/-- The operator `1 ⊗ ⋯ ⊗ A ⊗ ⋯ ⊗ 1` on a tensor product, with `A` on the factor `j`. -/
noncomputable def onFactor (j : J) : Module.End R (V j) →ₗ[R] Module.End R (⨂[R] i, V i) where
  toFun A := PiTensorProduct.map (Function.update (fun _ => LinearMap.id) j A)
  map_add' A B := PiTensorProduct.map_update_add _ j A B
  map_smul' c A := PiTensorProduct.map_update_smul _ j c A

private theorem onFactor_mul (j : J) (A B : Module.End R (V j)) :
    onFactor j (A * B) = onFactor j A * onFactor j B := by
  change PiTensorProduct.map _ = PiTensorProduct.map _ ∘ₗ PiTensorProduct.map _
  rw [← PiTensorProduct.map_comp]
  congr 1
  funext i
  by_cases h : i = j
  · subst h
    simp only [Function.update_self]
    rfl
  · simp only [Function.update_of_ne h, LinearMap.comp_id]

private theorem onFactor_comm {i j : J} (hij : i ≠ j) (A : Module.End R (V i))
    (B : Module.End R (V j)) : onFactor i A * onFactor j B = onFactor j B * onFactor i A := by
  change PiTensorProduct.map _ ∘ₗ PiTensorProduct.map _ =
    PiTensorProduct.map _ ∘ₗ PiTensorProduct.map _
  rw [← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp]
  congr 1
  funext l
  by_cases hi : l = i
  · subst hi
    simp only [Function.update_self, Function.update_of_ne hij, LinearMap.comp_id,
      LinearMap.id_comp]
  · simp only [Function.update_of_ne hi, LinearMap.comp_id, LinearMap.id_comp]

/-- The **tensor product of representations** `ρ j` of a Lie algebra: an element `x` acts on the
tensor product of the modules `V j` by the Leibniz rule, as the sum of the operators
`1 ⊗ ⋯ ⊗ ρ j x ⊗ ⋯ ⊗ 1`.

See more: kirillov-jr-lie-groups-lie-algebras p.41 -/
noncomputable def tensorProduct [Fintype J] (ρ : ∀ j, L →ₗ⁅R⁆ Module.End R (V j)) :
    L →ₗ⁅R⁆ Module.End R (⨂[R] j, V j) where
  toFun x := ∑ j, onFactor j (ρ j x)
  map_add' x y := by simp only [map_add, Finset.sum_add_distrib]
  map_smul' c x := by simp only [map_smul, Finset.smul_sum, RingHom.id_apply]
  map_lie' {x y} := by
    simp only [LieRing.of_associative_ring_bracket, LieHom.map_lie, map_sub, onFactor_mul,
      Finset.sum_mul_sum]
    rw [Finset.sum_comm (f := fun i j => onFactor i (ρ i y) * onFactor j (ρ j x)),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · exact fun j _ hji => sub_eq_zero.2 (onFactor_comm hji.symm _ _)
    · exact fun hi => absurd (Finset.mem_univ i) hi

end TensorProduct

variable {K I V : Type*} [Field K] [DecidableEq I] {A : Matrix I I ℤ} [AddCommGroup V] [Module K V]

/-- The **space of highest weight vectors** of weight `μ` of a representation `ρ` of the Lie algebra
of a Cartan matrix `A`, with zero: the vectors that every element of the positive part `n⁺` kills
and on which the simple coroots `h i` act as the numbers `μ i`.

See more: kirillov-jr-lie-groups-lie-algebras p.112
Convention: the vectors need not generate the representation; the Lie algebra is that of Serre's generators and relations for any integer matrix over any field, and a weight is given by its values at the simple coroots. -/
def highestWeightVectors (ρ : A.ToLieAlgebra K →ₗ⁅K⁆ Module.End K V) (μ : I → K) :
    Submodule K V where
  carrier := {v | (∀ x ∈ KacMoody.positivePart K A, ρ x v = 0) ∧
    ∀ i, ρ (serreH K A i) v = μ i • v}
  zero_mem' := by simp
  add_mem' hv hw := ⟨fun x hx => by rw [map_add, hv.1 x hx, hw.1 x hx, add_zero],
    fun i => by rw [map_add, hv.2 i, hw.2 i, smul_add]⟩
  smul_mem' c v hv := ⟨fun x hx => by rw [map_smul, hv.1 x hx, smul_zero],
    fun i => by rw [map_smul, hv.2 i, smul_comm]⟩

end Published2.HighestWeightVectors
