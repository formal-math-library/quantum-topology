/-
The localization formula for torus actions with finitely many fixed points.
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The fixed point formula

Let a torus act on a closed oriented manifold with finitely many fixed points.  By the localization
formula the integral of an equivariant class is the sum over the fixed points of its restrictions,
divided by the Euler classes of the tangent spaces.  The Euler class at a fixed point is the product
of the weights of the torus on the tangent space.

The equivariant cohomology of the manifold is an algebra `R` over the equivariant cohomology `S` of
a point, and the inclusion of a fixed point gives a homomorphism of algebras from `R` to `S`.

## Main definitions

* `Published3.fixedPointSum K i w η`: the sum for an equivariant class `η`, for the restrictions
  `i p` to the fixed points and the weights `w p` at them.
* `Published3.fixedPointIntegral i w η h`: the integral of the ordinary class below `η`.
-/

namespace Published3

variable {P : Type*} [Fintype P]

/-- The integral over a closed oriented manifold of a torus equivariant class `η` by the
localization formula: the sum `∑ i_p^* η / e_p` over the fixed points `p`.  The equivariant
cohomology ring `R` of the manifold is an algebra over that of a point, `S`, and `i p` is the
restriction `i_p^*` from `R` to the fixed point `p`.  The Euler class `e_p` of the tangent space at
`p` is the product of the weights `w p` of the torus on it, counted with multiplicity.  The sum lies
in a field `K` over `S`.

See more: jeffrey-kirwan-intersection-theory-moduli p.15
Convention: the case of the formula of the source where all components of the fixed point set are points; then no `e p` is zero. -/
noncomputable def fixedPointSum (K : Type*) [Field K] {S R : Type*} [CommRing S] [CommRing R]
    [Algebra S R] [Algebra S K] (i : P → R →ₐ[S] S) (w : P → Multiset S) (η : R) : K :=
  ∑ p, algebraMap S K (i p η) / algebraMap S K (w p).prod

/-- The integral of an ordinary cohomology class by the localization formula: the constant
coefficient of the integral of an equivariant class `η` above it.  On a closed manifold that
integral is a polynomial in the coordinates of the Lie algebra of the torus, which is the condition
`h`.

See more: standard notion (M. F. Atiyah, R. Bott, The moment map and equivariant cohomology)
Convention: the manifold and the class enter only through the data at the fixed points. -/
noncomputable def fixedPointIntegral {σ k R : Type*} [Field k] [CommRing R]
    [Algebra (MvPolynomial σ k) R] (i : P → R →ₐ[MvPolynomial σ k] MvPolynomial σ k)
    (w : P → Multiset (MvPolynomial σ k)) (η : R) (h : ∃ F : MvPolynomial σ k,
      algebraMap _ (FractionRing (MvPolynomial σ k)) F = fixedPointSum _ i w η) : k :=
  MvPolynomial.constantCoeff h.choose

end Published3
