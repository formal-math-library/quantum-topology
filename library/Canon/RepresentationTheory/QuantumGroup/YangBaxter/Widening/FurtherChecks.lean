import Canon.RepresentationTheory.QuantumGroup.YangBaxter
import Mathlib.LinearAlgebra.TensorProduct.Matrix

open TensorProduct

namespace LinearMap

variable (R A V : Type*) [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]
  [Module.Projective R A] [Module.Finite R A] [Module.Free R V] [Module.Finite R V]

/-- In bases `bA` of `A` and `bV` of `V`, the `(i, i')` entry of the partial trace of `f` is
`∑_j f^{i, j}_{i', j}`, the sum over the repeated last index of the entries of `f` in the product
basis of `A ⊗ V`: `LinearMap.partialTrace` is the sources' partial trace.
See more: 2.2, Definition 2.3.
See more: Murakami–Murakami, The colored Jones polynomials and the simplicial volume of a knot, §1,
unnumbered.
Catalogue: qt-con-partial-trace-over-the-last-tensor-factor. -/
theorem partialTrace_toMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (bA : Module.Basis ι R A) (bV : Module.Basis κ R V)
    (f : Module.End R (A ⊗[R] V)) (i i' : ι) :
    LinearMap.toMatrix bA bA (LinearMap.partialTrace R A V f) i i' =
      ∑ j, LinearMap.toMatrix (bA.tensorProduct bV) (bA.tensorProduct bV) f (i, j) (i', j) := by
  obtain ⟨x, rfl⟩ := (homTensorHomEquiv R A V A V).surjective f
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, Matrix.zero_apply, Finset.sum_const_zero]
  | tmul g h =>
    have hp : LinearMap.partialTrace R A V (homTensorHomEquiv R A V A V (g ⊗ₜ h)) =
        LinearMap.trace R V h • g := by
      simp only [LinearMap.partialTrace, LinearMap.coe_comp, Function.comp_apply,
        LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearMap.lTensor_tmul,
        TensorProduct.rid_tmul]
    rw [hp, homTensorHomEquiv_apply, homTensorHomMap_apply, TensorProduct.toMatrix_map,
      map_smul, Matrix.smul_apply, LinearMap.trace_eq_matrix_trace R bV, Matrix.trace,
      smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.kronecker_apply, Matrix.diag_apply, mul_comm]
  | add x y hx hy =>
    simp only [map_add, Matrix.add_apply, Finset.sum_add_distrib, hx, hy]

end LinearMap
