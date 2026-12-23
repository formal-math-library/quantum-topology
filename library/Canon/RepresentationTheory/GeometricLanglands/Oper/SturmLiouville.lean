import Canon.RepresentationTheory.GeometricLanglands.Oper.Local

open scoped TensorProduct

universe w v u

noncomputable section

namespace ComplementaryLemmas

/-- `u² · (u^{-1/2} P u^{1/2})` for a differential operator `P : M → N` of order at most 2 between
`R`-modules. For such a `P` the operator `u^{-s} P u^s` is a quadratic polynomial in `s`, with the
values `P`, `u⁻¹ P u`, `u⁻² P u²` at `s = 0, 1, 2`, so its value at `s = 1/2` is
`(3 P + 6 u⁻¹ P u − u⁻² P u²) / 8`. No square root and no inverse of `u` is needed here, and for
`u = r²` the operator is `r³ P r`.
See more: beilinson-drinfeld-hitchin, Example 3.1.6.
Catalogue: rt-def-equivalent-sturm-liouville-operators. -/
def sqrtConjugate {R M N : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (u : R) (P : M → N) (x : M) : N :=
  (⅟2 ^ 3 : R) • ((3 * u ^ 2) • P x + (6 * u) • P (u • x) - P (u ^ 2 • x))

end ComplementaryLemmas

variable {k : Type*} {R : Type u} {A : Type v} {A' : Type w} [CommRing k] [CommRing R] [Algebra k R]
  [AddCommGroup A] [Module k A] [Module R A] [IsScalarTower k R A] [Module.Invertible R A]
  [AddCommGroup A'] [Module k A'] [Module R A'] [IsScalarTower k R A'] [Module.Invertible R A']

/-- The Sturm–Liouville operators `(A, ∂)` and `(A', ∂')` on the chart `Spec R` of a curve are
equivalent: `(A', ∂')` is isomorphic to the tensor product of `(A, ∂)` with a line bundle `M` that
has an isomorphism `q : M ⊗ M ≅ R`, for the connection on `M` that makes `q` horizontal. Here
`φ : A ⊗ M ≅ A'` is the isomorphism. A section `m` of `M` with square `u = q(m ⊗ m)` is `√u` times
a horizontal section (of square 1, on a double cover of the chart), so `∂'` pairs `a ⊗ m` with
`b ⊗ m` as `√u ∂ √u` pairs `a` with `b`; the condition below is this equation times `u`.
See more: beilinson-drinfeld-hitchin, Example 3.1.6.
Catalogue: rt-def-equivalent-sturm-liouville-operators. -/
def SturmLiouville.Equivalent [Invertible (2 : R)]
    (D : AlgebraicGeometry.SturmLiouvilleOperator k R A)
    (D' : AlgebraicGeometry.SturmLiouvilleOperator k R A') : Prop :=
  ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M) (q : M ⊗[R] M ≃ₗ[R] R)
    (φ : A ⊗[R] M ≃ₗ[R] A'), ∀ (m : M) (a b : A),
      q (m ⊗ₜ m) • dualTensorHom R A' Ω[R⁄k] (D'.toLinearMap (φ (a ⊗ₜ m))) (φ (b ⊗ₜ m)) =
        dualTensorHom R A Ω[R⁄k]
          (ComplementaryLemmas.sqrtConjugate (q (m ⊗ₜ m)) D.toLinearMap a) b
