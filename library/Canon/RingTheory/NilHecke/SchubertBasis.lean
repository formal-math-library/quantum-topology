import Canon.RingTheory.NilHecke.Schubert.Leaves

noncomputable section

open Equiv

namespace MvPolynomial

variable (A : Type*) [CommRing A]
variable [IsDomain A] (m : ℕ)

/-- Linear independence of the Schubert polynomials over `Λ_{m+1}`. It holds for all `m` and with
coefficients in any integral domain `A`; the source takes coefficients in `ℤ`.

Proposition 3.4 does not state this in so many words. Combined with
`schubertPolynomial_span_eq_top`, it yields the paragraph following that proposition, apart from
the grading.

See more: Lauda, A categorification of quantum sl(2), §3.2, the paragraph after Proposition 3.4
(independence part). -/
theorem schubertPolynomial_linearIndependent : LinearIndependent
    (symmetricSubalgebra (Fin (m + 1)) A) (schubertPolynomial A (n := m)) :=
  (Schubert.leaves A m).li

/-- Every element of `P_{m+1}` is a `Λ_{m+1}`-combination of Schubert polynomials. It holds for
all `m` and with coefficients in any integral domain `A`; the source takes coefficients in `ℤ`.
The statement has the form `⊤ ≤ span`, which amounts to `span = ⊤`.

Proposition 3.4 does not state this in so many words. Combined with
`schubertPolynomial_linearIndependent`, it yields the paragraph following that proposition, apart
from the grading.

See more: Lauda, A categorification of quantum sl(2), §3.2, the paragraph after Proposition 3.4
(spanning part). -/
theorem schubertPolynomial_span_eq_top : ⊤ ≤ Submodule.span
    (symmetricSubalgebra (Fin (m + 1)) A) (Set.range (schubertPolynomial A (n := m))) :=
  (Schubert.leaves A m).sp

/-- The family `w ↦ 𝔖_w` as a basis of the free `Λ_{m+1}`-module `P_{m+1}`, unconditionally. It is
`schubertBasis` with its two hypotheses supplied by `schubertPolynomial_linearIndependent` and
`schubertPolynomial_span_eq_top`, so it is available for all `m` and any integral domain `A`
(the source has `ℤ`).

The graded rank, `H_a` and the tensor isomorphism are not claimed here.
The choices made along the way do not matter: for `Schubert.stepWord` see `hWordSpec`, `hGenMul`,
`hDesc2`, `hDesc3`; see also `Schubert.demazure_unique` and `(Schubert.hLongest m).1`.

See more: Lauda, A categorification of quantum sl(2), §3.2, the paragraph after Proposition 3.4
(freeness with the Schubert basis; the remaining statements of that paragraph are not claimed).
Catalogue: qt-con-pa-as-a-free-a-module-and-the-homomorphism-nha-mat-a-q-2-a. -/
def schubertBasis' : Module.Basis (Perm (Fin (m + 1)))
    (symmetricSubalgebra (Fin (m + 1)) A) (MvPolynomial (Fin (m + 1)) A) :=
  schubertBasis (schubertPolynomial_linearIndependent A m) (schubertPolynomial_span_eq_top A m)

/-- Matrices of the generators `χᵢ`, `uⱼ` of `NH_{m+1}` acting on `P_{m+1}`, written in the
Schubert basis and extended to an algebra map from the FREE algebra on those generators to the
`(m+1)! × (m+1)!` matrices over `Λ_{m+1}`. It is unconditional, being `nilHeckeMatrix` with its
hypotheses supplied by `schubertPolynomial_linearIndependent` and
`schubertPolynomial_span_eq_top`.

This is not yet Lauda's `φ : NH_{m+1} → Mat((m+1)!_{q²}; Λ_{m+1})`. Not claimed are: the nilHecke
relations between these matrices, the resulting factorization through `NH_{m+1}`, the grading, and
injectivity. Multiplicativity carries no content when the source is a free algebra.

See more: Lauda, A categorification of quantum sl(2), §3.2, unnumbered (paragraph after
Proposition 3.4, before Proposition 3.5).
Catalogue: qt-con-pa-as-a-free-a-module-and-the-homomorphism-nha-mat-a-q-2-a. -/
def nilHeckeMatrix' : FreeAlgebra A (Fin (m + 1) ⊕ Fin m) →ₐ[A] Matrix
    (Perm (Fin (m + 1))) (Perm (Fin (m + 1)))
    (symmetricSubalgebra (Fin (m + 1)) A) :=
  nilHeckeMatrix A (schubertPolynomial_linearIndependent A m)
    (schubertPolynomial_span_eq_top A m)

/-- At a permutation `σ`, the basis `schubertBasis'` takes the value `𝔖_σ`.

See more: Lauda, A categorification of quantum sl(2), §3.2, the paragraph after Proposition 3.4,
with Definition 3.3 (3.15). -/
theorem schubertBasis'_apply (σ : Perm (Fin (m + 1))) : schubertBasis' A m σ =
    schubertPolynomial A σ := by
  unfold schubertBasis' schubertBasis
  exact Module.Basis.mk_apply _ _ σ

end MvPolynomial
