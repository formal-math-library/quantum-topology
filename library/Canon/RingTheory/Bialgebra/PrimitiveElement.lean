/-
Primitive elements of a bialgebra.
-/
import Mathlib.RingTheory.Bialgebra.Basic

/-!
# Primitive elements of a bialgebra

An element `x` of a bialgebra `H` over a commutative ring `A` is primitive when its
comultiplication is `x ⊗ 1 + 1 ⊗ x`.  The primitive elements form a submodule `Prim(H)` of `H`.

## Main definitions

* `Bialgebra.IsPrimitiveElem A x`: the element `x` is primitive.
* `Bialgebra.primitiveSubmodule A H`: the submodule `Prim(H)` of all primitive elements.
-/

open scoped TensorProduct

namespace Bialgebra

variable (A : Type*) [CommRing A]

/-- An element `x` of a bialgebra `H` over a commutative ring `A` is primitive when its image
under the comultiplication `Δ : H → H ⊗ H` is `x ⊗ 1 + 1 ⊗ x`.

See more: egno-tensor-categories p.116
See more: cdm-vassiliev-book p.474; egno-tensor-categories p.116 ; cdm-vassiliev-book p.474 -/
def IsPrimitiveElem {H : Type*} [Ring H] [Bialgebra A H] (x : H) : Prop :=
  Coalgebra.comul (R := A) x = x ⊗ₜ[A] (1 : H) + (1 : H) ⊗ₜ[A] x

/-- The space `Prim(H)` of the primitive elements of a bialgebra `H` over a commutative ring `A`,
as a submodule of `H`: the elements `x` whose comultiplication is `x ⊗ 1 + 1 ⊗ x`.

See more: egno-tensor-categories p.116
See more: cdm-vassiliev-book p.474; egno-tensor-categories p.116 ; cdm-vassiliev-book p.474 -/
def primitiveSubmodule (H : Type*) [Ring H] [Bialgebra A H] : Submodule A H where
  carrier := {x | IsPrimitiveElem A x}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, IsPrimitiveElem] at ha hb ⊢
    rw [map_add, ha, hb]
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add]
    abel
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, IsPrimitiveElem, map_zero, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, add_zero]
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, IsPrimitiveElem] at hx ⊢
    rw [map_smul, hx]
    simp only [smul_add, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']

end Bialgebra
