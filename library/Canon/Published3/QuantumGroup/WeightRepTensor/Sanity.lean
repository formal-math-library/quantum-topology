/-
Tests for the monoidal category of weight representations of a quantum group.
-/
import Mathlib
import Canon.Lemmas.Links3.QuantumGroup.WeightRepModels
import Canon.Published3.QuantumGroup.WeightRepTensor

/-!
# Tests for `Published3.QuantumGroup.WeightRep.monoidalCategory`

* The generators act on tensors of weight vectors by the formulas of the coproduct
  (`monoidalCategory_E_tmul`, `monoidalCategory_F_tmul`), and the unit object has rank `1`
  (`finrank_monoidalCategory_tensorUnit`).
* The structure isomorphisms are those of modules (`monoidalCategory_associator_tmul`,
  `monoidalCategory_leftUnitor_tmul`, `monoidalCategory_rightUnitor_tmul`).
-/

noncomputable section

namespace Published3.QuantumGroup.WeightRep

universe u

open CategoryTheory TensorProduct _root_.QuantumGroup

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [CommRing k] {q : kˣ} {M N : WeightRep D k q}

/-- In the monoidal category the generator `E_i` acts on a tensor `v ⊗ w`, for `w` of weight `y`, by
the formula of the coproduct. -/
theorem monoidalCategory_E_tmul (i : I) {y : X} (v : M.V) {w : N.V} (hw : w ∈ N.weight y) :
    (monoidalCategory.tensorObj M N).E i (v ⊗ₜ[k] w) =
      (((q ^ C.d i) ^ h i y : kˣ) : k) • (M.E i v ⊗ₜ[k] w) + v ⊗ₜ[k] N.E i w :=
  tensorE_apply_tmul M N i v hw

/-- In the monoidal category the generator `F_i` acts on a tensor `v ⊗ w`, for `v` of weight `x`, by
the formula of the coproduct. -/
theorem monoidalCategory_F_tmul (i : I) {x : X} {v : M.V} (hv : v ∈ M.weight x) (w : N.V) :
    (monoidalCategory.tensorObj M N).F i (v ⊗ₜ[k] w) =
      M.F i v ⊗ₜ[k] w + (((q ^ C.d i) ^ (-h i x) : kˣ) : k) • (v ⊗ₜ[k] N.F i w) :=
  tensorF_apply_tmul M N i hv w

/-- The unit object of the monoidal category has rank `1`. -/
theorem finrank_monoidalCategory_tensorUnit [Nontrivial k] :
    Module.finrank k (monoidalCategory.tensorUnit : WeightRep D k q).V = 1 :=
  Module.finrank_self k

/-- In the monoidal category the tensor product of two morphisms is that of the linear maps. -/
theorem monoidalCategory_tensorHom_tmul {M' N' : WeightRep D k q} (f : M ⟶ M') (g : N ⟶ N')
    (v : M.V) (w : N.V) : (monoidalCategory.tensorHom f g).1 (v ⊗ₜ[k] w) = f.1 v ⊗ₜ[k] g.1 w :=
  rfl

/-- In the monoidal category the associativity isomorphism is `(u ⊗ v) ⊗ w ↦ u ⊗ (v ⊗ w)`. -/
theorem monoidalCategory_associator_tmul {P : WeightRep D k q} (u : M.V) (v : N.V) (w : P.V) :
    (monoidalCategory.associator M N P).hom.1 ((u ⊗ₜ[k] v) ⊗ₜ[k] w) = u ⊗ₜ[k] (v ⊗ₜ[k] w) :=
  rfl

/-- In the monoidal category the left unit isomorphism is `c ⊗ v ↦ c • v`. -/
theorem monoidalCategory_leftUnitor_tmul (c : k) (v : M.V) :
    (monoidalCategory.leftUnitor M).hom.1 (c ⊗ₜ[k] v) = c • v :=
  rfl

/-- In the monoidal category the right unit isomorphism is `v ⊗ c ↦ c • v`. -/
theorem monoidalCategory_rightUnitor_tmul (c : k) (v : M.V) :
    (monoidalCategory.rightUnitor M).hom.1 (v ⊗ₜ[k] c) = c • v :=
  rfl

end Published3.QuantumGroup.WeightRep

end
