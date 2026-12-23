/-
Duals in the tensor category of weight modules of the unrolled quantum group of `sl(2)`.
-/
import Canon.QuantumGroup.UnrolledWeight
import Canon.Hopf.FDRep.Dual
import Canon.Lemmas.QuantumGroup.UnrolledClosure
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Duals of weight modules of `U_q^H sl(2)`

The weight modules of the unrolled quantum group at `q = exp (π i / r)` on which `E ^ r` and
`F ^ r` vanish form the tensor category `WeightModuleB r`: the algebra acts on `V ⊗ W` through the
coproduct and on the unit object `ℂ` through the counit. They are closed under duals (the algebra
acts on the dual space through the antipode), which makes `WeightModuleB r` a monoidal category
with right duals.

## Main definitions

* `QuantumGroup.UnrolledSl2.WeightModuleB.instRightRigidCategory`: the dual `V*` of `V` with the
  coevaluation `ℂ → V ⊗ V*` and the evaluation `V* ⊗ V → ℂ` of vector spaces.
-/

open CategoryTheory MonoidalCategory

namespace QuantumGroup

namespace UnrolledSl2

namespace WeightModuleB

variable {r : ℕ} [NeZero r]

/-- The category of weight modules of the unrolled quantum group has right duals: the dual of
`V` is the dual space `V*`, on which `x` acts by the transpose of the action of the antipode
`S x`, with the duality morphisms `b_V : ℂ → V ⊗ V*`, `1 ↦ ∑ eᵢ ⊗ eᵢ*` for a basis `eᵢ` of `V`
with dual basis `eᵢ*`, and `d_V : V* ⊗ V → ℂ`, `φ ⊗ v ↦ φ v`. These are the dual object and the
duality morphisms of `V` in the category of all finite-dimensional representations.

Convention: the source takes `r ≥ 2`; the same dual and duality morphisms are kept for `r = 1`, outside that range, where `q = -1` and `E` and `F` act by zero.

See more: costantino-geer-patureau-surgery-non-semisimple p.38 -/
noncomputable instance instRightRigidCategory : RightRigidCategory (WeightModuleB r) where
  rightDual X :=
    { rightDual :=
        ⟨{ V := Module.Dual ℂ X.obj.V, ρ := Hopf.dualRep X.obj.ρ }, isWeightModule_dual X.property⟩
      exact :=
        { coevaluation' := ObjectProperty.homMk
            ⟨_root_.coevaluation ℂ X.obj.V, Hopf.isRepHom_coevaluation X.obj.ρ⟩
          evaluation' := ObjectProperty.homMk
            ⟨TensorProduct.lift LinearMap.id, Hopf.FDRep.evaluation_isRepHom X.obj⟩
          coevaluation_evaluation' := by
            ext1
            exact Hopf.FDRep.hom_ext (Hopf.FDRep.coevaluation_evaluation X.obj)
          evaluation_coevaluation' := by
            ext1
            exact Hopf.FDRep.hom_ext (Hopf.FDRep.evaluation_coevaluation X.obj) } }

end WeightModuleB

end UnrolledSl2

end QuantumGroup
