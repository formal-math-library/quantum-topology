/-
The space `W` of common eigenvectors in the skein algebra of the twice-punctured disc.
-/
import Canon.Skein.TwicePuncturedDisc.ArcBoundaryOperators
import Canon.Skein.TwicePuncturedDisc.DegreeSubmodule
import Canon.Skein.TwicePuncturedDisc.Generators
import Canon.Skein.TwicePuncturedDisc.Lambda
import Canon.Skein.TwicePuncturedDisc.PhiFour
import Canon.Skein.TwicePuncturedDisc.Rotation

/-!
# The space `W` of common eigenvectors

To compute the threading of the figure-eight curves of the twice-punctured disc `D` by the
Chebyshev polynomial `T_N`, Lê shows that it lies in a small subspace `W` of the skein algebra
`S_ξ(D) = ℂ[x₁, x₂, y]`: the elements of `V_N` which are fixed by the rotation `σ` of the disc
and are eigenvectors of the operators of the boundary curves `Φ₀`, `Φ₁`, `Φ₃` and `Φ₄`, with the
eigenvalues that the transparency of `T_N` gives to a threaded link.

The operator of a closed curve on the boundary of the thickened disc adds the curve, pushed a
little into the thickened disc and framed parallel to the boundary, to a link that has first
been moved away from the boundary.  The operators of `Φ₀`, `Φ₁`, `Φ₃` are
`Skein.TwicePuncturedDisc.phiZero`, `phiOne`, `phiThree`, and the operator of `Φ₄` is
`Skein.TwicePuncturedDisc.phiFour`.

## Main definitions

* `Skein.TwicePuncturedDisc.monomialMap R A`: the linear map from `R[x₁, x₂, y]` to the skein
  algebra which sends a monomial to the product of the powers of the loops `x₁`, `x₂`, `y`.
* `Skein.TwicePuncturedDisc.commonEigenspace ξ N`: the subspace `W`.
-/

open Set TopologicalSpace

noncomputable section

namespace Skein.TwicePuncturedDisc

/-- The monomials in the loops `x₁`, `x₂`, `y` of the skein algebra of the twice-punctured disc:
the linear map from the polynomial ring `R[x₁, x₂, y]` to the skein algebra which sends the
monomial with the exponents `m` to the product `x₁ ^ m 0 * x₂ ^ m 1 * y ^ m 2` of the powers of
the three loops, taken in the order of their indices. -/
def monomialMap (R : Type*) [CommRing R] (A : Rˣ) :
    MvPolynomial (Fin 3) R →ₗ[R] SkeinAlgebra orientation R A :=
  (MvPolynomial.basisMonomials (Fin 3) R).constr R fun m =>
    (List.ofFn fun i : Fin 3 => generator R A i ^ m i).prod

/-- The subspace `W` of the skein algebra `S_ξ(D)` of the twice-punctured disc `D` over `ℂ`, at
a nonzero complex number `ξ` and for a natural number `N`: the elements `E` of `V_N` such that

* `σ(E) = E`, for the automorphism `σ` induced by the rotation of the disc by `180°`;
* `Φ₀(E) = λ₀ E` and `Φ₃(E) = λ₀ E`, where `λ₀ = -(ξ² + ξ⁻²)`;
* `Φ₁(E) = ξ^(2N) λ₀ E`;
* `Φ₄(E) = ξ^(2N) x₁ E`, the product of `ξ^(2N) x₁` and `E` in the skein algebra.

Here `V_N` is the image in the skein algebra of the submodule `V_N` of the polynomial ring
`ℂ[x₁, x₂, y]` under `monomialMap`, which sends a monomial to the product of the powers of the
loops `x₁`, `x₂`, `y`; it is spanned by the products `x₁ ^ a₁ * x₂ ^ a₂ * y ^ b` with
`a₁ + b ≤ N`, `a₂ + b ≤ N` and `a₁ + a₂` even.  The operators `Φ₀`, `Φ₁`, `Φ₃` are `phiZero`,
`phiOne`, `phiThree`, and `Φ₄` is `phiFour`.  The five conditions are linear in `E`, so that `W`
is a linear subspace.

See more: le-roots-of-unity p.13
See more: le-roots-of-unity p.12
Convention: `ξ` is any nonzero complex number and `N` any natural number, the source having `ξ ^ 4` a root of unity of order exactly `N`; the skein algebra is that of the interior of the disc, whose thickening is its product with the line of heights, as for `generator`, and the source's identification of it with `ℂ[x₁, x₂, y]` enters through `monomialMap` only. -/
def commonEigenspace (ξ : ℂˣ) (N : ℕ) : Submodule ℂ (SkeinAlgebra orientation ℂ ξ) where
  carrier := {E | E ∈ (degreeSubmodule ℂ N).map (monomialMap ℂ ξ) ∧
    rotation ℂ ξ E = E ∧
    phiZero ℂ ξ E = lambda ξ 0 • E ∧
    phiThree ℂ ξ E = lambda ξ 0 • E ∧
    phiOne ℂ ξ E = ((ξ : ℂ) ^ (2 * N) * lambda ξ 0) • E ∧
    phiFour ℂ ξ E = (ξ : ℂ) ^ (2 * N) • (generator ℂ ξ 0 * E)}
  add_mem' := by
    rintro E F ⟨hE, h1, h2, h3, h4, h5⟩ ⟨hF, k1, k2, k3, k4, k5⟩
    refine ⟨Submodule.add_mem _ hE hF, ?_, ?_, ?_, ?_, ?_⟩
    · rw [map_add, h1, k1]
    · rw [map_add, h2, k2, smul_add]
    · rw [map_add, h3, k3, smul_add]
    · rw [map_add, h4, k4, smul_add]
    · rw [map_add, h5, k5, mul_add, smul_add]
  zero_mem' := by
    refine ⟨Submodule.zero_mem _, ?_, ?_, ?_, ?_, ?_⟩
    · rw [map_zero]
    · rw [map_zero, smul_zero]
    · rw [map_zero, smul_zero]
    · rw [map_zero, smul_zero]
    · rw [map_zero, mul_zero, smul_zero]
  smul_mem' := by
    haveI : T2Space (Opens.interior twicePuncturedDisc) := inferInstance
    rintro c E ⟨hE, h1, h2, h3, h4, h5⟩
    refine ⟨Submodule.smul_mem _ c hE, ?_, ?_, ?_, ?_, ?_⟩
    · rw [map_smul, h1]
    · rw [map_smul, h2, smul_comm]
    · rw [map_smul, h3, smul_comm]
    · rw [map_smul, h4, smul_comm]
    · rw [map_smul, h5, mul_smul_comm, smul_comm]

end Skein.TwicePuncturedDisc
