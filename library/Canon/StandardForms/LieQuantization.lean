import Canon.Algebra.Lie.Bialgebra.Quantization.RMatrix

/-!
# Triangular QUE algebras, in coefficients

A quasitriangular QUE algebra `(A, R)` is triangular when the flip `R₂₁` of `R` is inverse to `R`
in the completed tensor square of `A`. The structure maps of `A` and the element `R` are given by
their coefficients in `h`.

## Main definitions

* `StandardForms.LieQuantization.IsTriangular`: the pair `(A, R)` is a triangular QUE algebra.
-/

noncomputable section

universe u v

open scoped TensorProduct

open FormalLinearMap (seriesComp seriesTensor seriesConst seriesPairMul seriesProd)

namespace StandardForms.LieQuantization

/-- The pair `(A, R)` is a triangular QUE algebra: it is a quasitriangular one, so that `R` is a
universal R-matrix of the Hopf algebra `A` and is `1` modulo `h`, and `R₂₁ R = 1` in the completed
tensor square of `A`, for `R₂₁` the series whose coefficients are the flips of those of `R`.

See more: standard; etingof-kazhdan-quantization-lie-bialgebras p.20
Convention: the ground ring is any commutative ring, the page's being the complex numbers; `R` is given by its coefficients in `h`. The condition is written `R₂₁ R = 1`, which is the page's `R R₂₁ = 1` as `R` is invertible. -/
structure IsTriangular {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]
    (A : QUEAlgebra k g)
    (R : ℕ → UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g) : Prop where
  /-- `(A, R)` is a quasitriangular QUE algebra. -/
  isQuasitriangular : A.IsQuasitriangular R
  /-- `R₂₁ R = 1`. -/
  comm_mul :
    let r : ℕ → k →ₗ[k] _ := fun n => LinearMap.toSpanSingleton k _ (R n)
    let r₂₁ : ℕ → k →ₗ[k] _ := fun n => LinearMap.toSpanSingleton k _
      (TensorProduct.comm k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g) (R n))
    let one₂ := seriesComp (seriesTensor A.unit A.unit)
      (seriesConst (TensorProduct.lid k k).symm.toLinearMap)
    seriesProd (seriesPairMul A.mul A.mul) r₂₁ r = one₂

end StandardForms.LieQuantization

end
