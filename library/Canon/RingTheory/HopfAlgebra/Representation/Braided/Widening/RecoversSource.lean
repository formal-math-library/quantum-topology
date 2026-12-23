import Canon.RingTheory.HopfAlgebra.Representation.Braided.Sanity

open CategoryTheory MonoidalCategory HopfAlgebra
open scoped TensorProduct

namespace HopfAlgebra.BraidedFDRep

universe u

/-- The regular module of a Hopf algebra `U` finite over `k`: `U` itself, acting on itself by
left multiplication. This is the object `H` of the source's `Rep H`, here only for such `U`.

Catalogue: qt-con-braided-category-of-finite-dimensional-modules-from-an-r-matrix. -/
noncomputable abbrev regularRep (k U : Type u) [Field k] [Ring U] [HopfAlgebra k U]
    [Module.Finite k U] : FDRep k U where
  carrier := U
  ρ := Algebra.lmul k U

/-- On the regular module, `t ∈ U ⊗ U` acts on `U ⊗ U` by left multiplication.

Catalogue: qt-con-braided-category-of-finite-dimensional-modules-from-an-r-matrix. -/
theorem act_regularRep {k U : Type u} [Field k] [Ring U] [HopfAlgebra k U] [Module.Finite k U]
    (t w : U ⊗[k] U) : FDRep.act (regularRep k U) (regularRep k U) t w = t * w := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply, zero_mul]
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht, add_mul]
  | tmul b c =>
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero, mul_zero]
    | add w w' hw hw' => simp only [map_add, hw, hw', mul_add]
    | tmul x y =>
      simp only [FDRep.act, AlgHom.coe_comp, Function.comp_apply, Algebra.TensorProduct.map_tmul,
        Module.endTensorEndAlgHom_apply, TensorProduct.AlgebraTensorModule.map_tmul,
        Algebra.TensorProduct.tmul_mul_tmul]
      rfl

/-- Where `U` is finite over `k`, on the regular module `H`: in `BraidedFDRep hR`,
`c∨_{H,H} = σ ∘ c_{H,H}` is the operator of left multiplication by `R` on `H ⊗ H`.
Stated under `Module.Finite k U`, at the one pair `(H, H)`. It says nothing where `U` is not
finite over `k`, nor of a module that is not finite-dimensional.
Where `U` is not finite over `k`, `BraidedFDRep hR` has no object `H`.
The source makes no such restriction and reads `R` off `c_{H,H}` in its `Rep H`.
See more: egno-tensor-categories, §8.3, unnumbered (before Definition 8.3.1).
Catalogue: qt-con-braided-category-of-finite-dimensional-modules-from-an-r-matrix. -/
theorem comm_braiding_regularRep {k U : Type u} [Field k] [Ring U] [HopfAlgebra k U]
    [Module.Finite k U] {R : U ⊗[k] U} (hR : IsQuasitriangular R) (w : U ⊗[k] U) :
    TensorProduct.comm k U U (FDRep.Hom.toLinearMap (BraidedCategory.braiding
      (C := BraidedFDRep hR) (regularRep k U) (regularRep k U)).hom w) = R * w := by
  have hcc (z : U ⊗[k] U) : TensorProduct.comm k U U (TensorProduct.comm k U U z) = z := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul x y => simp only [TensorProduct.comm_tmul]
    | add z z' hz hz' => simp only [map_add, hz, hz']
  change TensorProduct.comm k U U (TensorProduct.comm k U U
    (FDRep.act (regularRep k U) (regularRep k U) R w)) = R * w
  rw [hcc, act_regularRep]

end HopfAlgebra.BraidedFDRep

