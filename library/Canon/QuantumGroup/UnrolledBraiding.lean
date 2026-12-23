/-
The braiding of the category of weight modules of the unrolled quantum group of `sl(2)`.
-/
import Canon.QuantumGroup.UnrolledRMatrix
import Canon.QuantumGroup.UnrolledTensor
import Canon.Lemmas.QuantumGroup.UnrolledHexagon
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The braiding of the weight modules of `U_q^H sl(2)`

The R-matrix of the unrolled quantum group at `q = exp (π i / r)` makes the tensor category of
its weight modules on which `E ^ r` and `F ^ r` vanish a braided category: the braiding
`V ⊗ W → W ⊗ V` is the R-matrix followed by the flip of the two tensor factors.

## Main definitions

* `QuantumGroup.UnrolledSl2.WeightModuleB.rMatrixEquiv`: the R-matrix as a linear automorphism of
  `V ⊗ W`.
* `QuantumGroup.UnrolledSl2.WeightModuleB.instBraidedCategory`: the braiding `v ⊗ w ↦ τ (R (v ⊗ w))`.
-/

open scoped TensorProduct
open CategoryTheory MonoidalCategory

namespace QuantumGroup

namespace UnrolledSl2

namespace WeightModuleB

variable {r : ℕ} [NeZero r]

/-- The R-matrix of two weight modules `V` and `W`, as a linear automorphism of `V ⊗ W`. -/
noncomputable def rMatrixEquiv (V W : WeightModuleB r) :
    (V.obj.V ⊗[ℂ] W.obj.V) ≃ₗ[ℂ] (V.obj.V ⊗[ℂ] W.obj.V) :=
  LinearEquiv.ofBijective (rMatrix V W) ((Module.End.isUnit_iff _).mp (isUnit_rMatrix V W))

/-- The braiding of the tensor category of weight modules of the unrolled quantum group at
`q = exp (π i / r)`, `r ≠ 0`: for weight modules `V` and `W` the isomorphism
`c_{V,W} : V ⊗ W → W ⊗ V` is `v ⊗ w ↦ τ (R (v ⊗ w))`, where `R` is the R-matrix
`WeightModuleB.rMatrix V W` on `V ⊗ W` and `τ` is the flip `x ⊗ y ↦ y ⊗ x`.

The source takes `r ≥ 2`; the construction uses only `r ≠ 0`.  For `r = 1` a weight module is a
finite-dimensional `ℂ`-graded vector space on which `E` and `F` are zero, and the braiding is
the flip twisted by the bicharacter `(μ, ν) ↦ exp (π i μ ν / 2)` of the weights.

See more: costantino-geer-patureau-surgery-non-semisimple p.38
Convention: the source takes `r ≥ 2`; the same formula is kept for `r = 1`, outside that range: there `q = -1`, `E` and `F` act by zero, and the braiding is the flip times `q ^ (μ ν / 2)` on weight vectors of weights `μ`, `ν`. -/
noncomputable instance instBraidedCategory : BraidedCategory (WeightModuleB r) where
  braiding V W := (isWeightModule r).isoMk (Hopf.FDRep.isoOfLinearEquiv
    ((rMatrixEquiv V W).trans (TensorProduct.comm ℂ V.obj.V W.obj.V))
    (isRepHom_comm_comp_rMatrix V W))
  braiding_naturality_right X {Y Z} f := by
    apply ObjectProperty.hom_ext
    apply Hopf.FDRep.hom_ext
    change ((TensorProduct.comm ℂ X.obj.V Z.obj.V).toLinearMap ∘ₗ rMatrix X Z) ∘ₗ
        TensorProduct.map LinearMap.id f.hom.1 =
      TensorProduct.map f.hom.1 LinearMap.id ∘ₗ
        ((TensorProduct.comm ℂ X.obj.V Y.obj.V).toLinearMap ∘ₗ rMatrix X Y)
    rw [LinearMap.comp_assoc, ← map_comp_rMatrix (Hopf.IsRepHom.id X.obj.ρ) f.hom.2,
      ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, TensorProduct.map_comp_comm_eq]
  braiding_naturality_left {X Y} f Z := by
    apply ObjectProperty.hom_ext
    apply Hopf.FDRep.hom_ext
    change ((TensorProduct.comm ℂ Y.obj.V Z.obj.V).toLinearMap ∘ₗ rMatrix Y Z) ∘ₗ
        TensorProduct.map f.hom.1 LinearMap.id =
      TensorProduct.map LinearMap.id f.hom.1 ∘ₗ
        ((TensorProduct.comm ℂ X.obj.V Z.obj.V).toLinearMap ∘ₗ rMatrix X Z)
    rw [LinearMap.comp_assoc, ← map_comp_rMatrix f.hom.2 (Hopf.IsRepHom.id Z.obj.ρ),
      ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, TensorProduct.map_comp_comm_eq]
  hexagon_forward X Y Z := by
    apply ObjectProperty.hom_ext
    apply Hopf.FDRep.hom_ext
    exact hexagon_forward_linear X Y Z
  hexagon_reverse X Y Z := by
    apply ObjectProperty.hom_ext
    apply Hopf.FDRep.hom_ext
    exact hexagon_reverse_linear X Y Z

end WeightModuleB

end UnrolledSl2

end QuantumGroup
