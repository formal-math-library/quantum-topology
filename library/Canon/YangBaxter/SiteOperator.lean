import Canon.Lemmas.YangBaxter.PartialTrace
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.LinearAlgebra.TensorPower.Basic

/-!
# Operators acting on chosen tensor factors

For a module `V` and an index type `ι`, an endomorphism `A` of `V` acts on the tensor product
`⨂[k] _ : ι, V` through any one factor, and, when `V` is finite free, an endomorphism `X` of
`V ⊗ V` acts through any ordered pair of distinct factors.

## Main definitions

* `YangBaxter.oneSite`: `A ↦ A` acting on the factor `i`, the identity on the other factors.
* `YangBaxter.twoSite`: `X ↦ X` acting on the factors `(i, j)`.
* `YangBaxter.lTensorAssoc`: `X ↦ id ⊗ X` on `(V ⊗ V) ⊗ V`.
* `YangBaxter.adjacentSite`: `X ↦ Id^{⊗ i} ⊗ X ⊗ Id^{⊗ (n - i - 2)}` on the tensor power
  `⨂[k]^n V`.
-/

open TensorProduct

namespace YangBaxter

variable {ι : Type*} [DecidableEq ι] (k : Type*) [CommRing k] (V : Type*) [AddCommGroup V]
  [Module k V]

/-- `oneSite k V i A` acts by the endomorphism `A` on the tensor factor with index `i` of
`⨂[k] _ : ι, V` and by the identity on all the other factors; `oneSite k V i` is a homomorphism
of algebras. -/
noncomputable def oneSite (i : ι) : Module.End k V →ₐ[k] Module.End k (⨂[k] _ : ι, V) :=
  AlgHom.ofLinearMap
    ((PiTensorProduct.mapMultilinear k (fun _ : ι => V) (fun _ : ι => V)).toLinearMap
      (fun _ => LinearMap.id) i)
    (by
      simp only [MultilinearMap.toLinearMap_apply, PiTensorProduct.mapMultilinear_apply]
      rw [Module.End.one_eq_id,
        Function.update_eq_self i (fun _ : ι => (LinearMap.id : V →ₗ[k] V))]
      exact PiTensorProduct.map_id)
    (by
      intro A B
      simp only [MultilinearMap.toLinearMap_apply, PiTensorProduct.mapMultilinear_apply]
      rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← PiTensorProduct.map_comp]
      congr 1
      funext j
      by_cases h : j = i
      · subst h
        simp
      · simp [h])

/-- On a pure tensor, `oneSite k V i A` replaces the entry `v i` by `A (v i)`. -/
theorem oneSite_tprod (i : ι) (A : Module.End k V) (v : ι → V) :
    oneSite k V i A (PiTensorProduct.tprod k v) =
      PiTensorProduct.tprod k (Function.update v i (A (v i))) := by
  change PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i A)
    (PiTensorProduct.tprod k v) = _
  rw [PiTensorProduct.map_tprod]
  congr 1
  funext j
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

/-- Operators acting on two different tensor factors commute. -/
theorem oneSite_commute {i j : ι} (h : i ≠ j) (A B : Module.End k V) :
    Commute (oneSite k V i A) (oneSite k V j B) := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply, oneSite_tprod]
  rw [Function.update_of_ne h, Function.update_of_ne h.symm, Function.update_comm h]

variable [Module.Free k V] [Module.Finite k V]

/-- `twoSite k V h X`, for two distinct indices `i ≠ j`, acts by the endomorphism `X` of `V ⊗ V`
on the pair of tensor factors `(i, j)` of `⨂[k] _ : ι, V` (the first factor of `V ⊗ V` being
the factor `i`) and by the identity on the other factors. It is the homomorphism of algebras
`End (V ⊗ V) → End (⨂[k] _ : ι, V)` that sends a tensor product of maps `A ⊗ B` to
`oneSite k V i A * oneSite k V j B`. -/
noncomputable def twoSite {i j : ι} (h : i ≠ j) :
    Module.End k (V ⊗[k] V) →ₐ[k] Module.End k (⨂[k] _ : ι, V) :=
  (Algebra.TensorProduct.lift (oneSite k V i) (oneSite k V j) (oneSite_commute k V h)).comp
    (endTensorEndAlgEquiv k V V).symm.toAlgHom

/-- The endomorphism `id ⊗ X` of `V ⊗ (V ⊗ V)`, for an endomorphism `X` of `V ⊗ V`, read as an
endomorphism of `(V ⊗ V) ⊗ V` through the associativity isomorphism of the tensor product. -/
noncomputable def lTensorAssoc (X : Module.End k (V ⊗[k] V)) :
    Module.End k ((V ⊗[k] V) ⊗[k] V) :=
  (TensorProduct.assoc k V V V).symm.toLinearMap ∘ₗ LinearMap.lTensor V X ∘ₗ
    (TensorProduct.assoc k V V V).toLinearMap

/-- `adjacentSite k V n i X` is the operator `Id^{⊗ i} ⊗ X ⊗ Id^{⊗ (n - i - 2)}` on the tensor
power `⨂[k]^n V`: the endomorphism `X` of `V ⊗ V` acts on the neighbouring tensor factors `i`
and `i + 1` (factors are numbered from `0`), the identity on the others. -/
noncomputable def adjacentSite (n : ℕ) (i : Fin (n - 1)) :
    Module.End k (V ⊗[k] V) →ₐ[k] Module.End k (⨂[k]^n V) :=
  twoSite k V (i := (⟨i.val, by omega⟩ : Fin n)) (j := (⟨i.val + 1, by omega⟩ : Fin n))
    (by simp [Fin.ext_iff])

end YangBaxter
