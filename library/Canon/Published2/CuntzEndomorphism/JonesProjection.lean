import Canon.Published2.CuntzEndomorphism
import Mathlib.Analysis.Complex.Basic

/-!
# Jones projections from a Cuntz family

Let `v` be a Cuntz family with `n` members. The products `v i * v j * star (v k * v l)` span a copy
of the tensor square of the algebra of `n` by `n` matrices, which contains the Jones projection of
the inclusion of the scalars in the matrices. Its images under the powers of the canonical
endomorphism are the Jones projections of a tower of index `n ^ 2`.

## Main definition

* `Published2.IsCuntzFamily.jonesProjection`
-/

namespace Published2.IsCuntzFamily

/-- The **Jones projections** `e 0, e 1, …` that belong to a Cuntz family `v` with `n` members in a
complex star algebra: `e 0 = n⁻¹ w w⋆` for `w = ∑ i, v i * v i`, and `e (k + 1)` is the image of
`e k` under the canonical endomorphism.

See more: standard notion (R. Longo, A duality for Hopf algebras and for subfactors I) -/
noncomputable def jonesProjection {ι A : Type*} [Fintype ι] [Semiring A] [StarRing A] [Algebra ℂ A]
    {v : ι → A} (hv : IsCuntzFamily v) (k : ℕ) : A :=
  (hv.endomorphism ℂ)^[k]
    ((Fintype.card ι : ℂ)⁻¹ • ((∑ i, v i * v i) * star (∑ i, v i * v i)))

end Published2.IsCuntzFamily
