import Canon.Published3.Nichols.SkewDerivation

/-!
# The braided adjoint action on the free algebra

For a braiding `c` of diagonal type with the matrix `q`, which sends `x i ⊗ x j` to
`q i j • x j ⊗ x i`, the generators of the free algebra act on it by braided commutators. The
quantum Serre elements arise by iterating this action.

## Main definition

* `Published3.Nichols.braidedAdjoint q i`: the braided adjoint action of the generator `x i`.
-/

namespace Published3.Nichols

variable {k I : Type*} [Field k]

/-- The **braided adjoint action** `ad_c (x i)` of a generator `x i` on the free algebra, for the
braiding `c` of diagonal type with the matrix `q`: the linear map `y ↦ x i * y - σ i y * x i`, where
`σ i` is the automorphism with `x j ↦ q i j • x j`.

See more: mpsw-cohomology-finite-dimensional p.5
Convention: the source has `q i j = χ_j (g_i)`, so that `σ i` is the action of the group element `g_i`. -/
def braidedAdjoint (q : I → I → kˣ) (i : I) : FreeAlgebra k I →ₗ[k] FreeAlgebra k I :=
  LinearMap.mulLeft k (FreeAlgebra.ι k i) -
    LinearMap.mulRight k (FreeAlgebra.ι k i) ∘ₗ (rescale (q i)).toLinearMap

end Published3.Nichols
