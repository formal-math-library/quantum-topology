import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Canon.RingTheory.ModuleOrder
import Canon.Lemmas.TwistedAlexander.LiftedChains

/-!
# Twisted Alexander polynomials

Let `N` be a topological space with base point `x₀` and fundamental group `π = π₁(N, x₀)`, let
`φ : π → ℤ` be a homomorphism, `R` a commutative ring and `α : π → Aut_R(V)` a representation of
`π` on an `R`-module `V`.  The group `π` acts on `V[t^{±1}] = R[t^{±1}] ⊗_R V`, a module over the
Laurent polynomial ring `R[t^{±1}]`, by `g • (p ⊗ v) = t^{φ(g)} p ⊗ α(g) v`.  The twisted homology
`H_i(N; V[t^{±1}])` is the homology of the complex `C_*(Ñ) ⊗_{ℤ[π]} V[t^{±1}]` of
`R[t^{±1}]`-modules, where `Ñ` is the universal cover of `N`, on which `π` acts by deck
transformations.  It is the `i`-th twisted Alexander module, and its order is the `i`-th twisted
Alexander polynomial of `(N, φ, α)`, a Laurent polynomial defined up to multiplication by a unit.

The chains of the universal cover are the singular ones, in the form of
`AlgebraicTopology.universalCoverChains`: a singular simplex of `Ñ` is a singular simplex `σ` of
`N` together with the point of `Ñ` over the vertex `0` of `σ` at which it starts, and that point
is a homotopy class of paths in `N` from `x₀` to the vertex.  The chain complex
`C_*(Ñ) ⊗_{ℤ[π]} V[t^{±1}]` appears as the complex of the coinvariants of `π` on
`V[t^{±1}] ⊗ R[t^{±1}][simplices of Ñ]`, in which `(g • a) ⊗ (g • s)` and `a ⊗ s` are identified;
this is the tensor product over `ℤ[π]` for the right action `s · g = g⁻¹ • s` on the chains.

## The fundamental group and its action on the universal cover

The group `π` is Mathlib's `FundamentalGroup N x₀`, in which `g * h` is the loop `h` followed by
the loop `g`.  Its element `g` sends a path class `p` from `x₀` to the loop `g⁻¹` followed by `p`;
this is a left action, so it is the action of `π` on `Ñ` by deck transformations.  Both `φ` and `α`
are homomorphisms on this group, and `g` acts on `V[t^{±1}]` by `t^{φ(g)} α(g)`.  As
`σ ⊗ g m = g⁻¹ σ ⊗ m` in the tensor product, for the trivial representation multiplication by `t`
is induced by the deck transformation of `g⁻¹` for an element `g` with `φ(g) = 1`.

The loops with the product in which `γ * δ` is `γ` followed by `δ` form a group isomorphic to `π` by
`g ↦ g⁻¹`.  With both `φ` and `α` carried along this isomorphism, `TwistedAlexander.IsPolynomial`
gives the same polynomials.  The isomorphism changes the signs of the values of `φ` on loops, and
the polynomials of `-φ` are those of `φ` with `t⁻¹` in place of `t`.

The representations used most often are the following.

* A homomorphism `α : π → G` to a group gives the representation
  `(Representation.leftRegular R G).comp α` of `π` on the group ring `R[G]`.
* A subgroup `π̃` of `π` gives the representation `Representation.ofMulAction R π (π ⧸ π̃)` of
  `π` on `R[π/π̃]`, by left multiplication on the cosets.
* The trivial representation `Representation.trivial R π R` gives the Alexander polynomials of
  `(N, φ)`.

The polynomial that is written without a degree is the one of degree `i = 1`.

## Main definitions

* `TwistedAlexanderB.coefficientRep φ α`: the representation `g ↦ t^{φ(g)} α(g)` of a group `π`
  on `V[t^{±1}]`.
* `TwistedAlexanderB.module φ α i`: the `i`-th twisted Alexander module `H_i(N; V[t^{±1}])`,
  the homology of `N` with coefficients in the representation `coefficientRep φ α`.
* `IsTwistedAlexanderPolynomial φ α i Δ`: `Δ` is an order of the `i`-th twisted Alexander
  module `H_i(N; V[t^{±1}])` of `(N, φ, α)`.
-/

open scoped LaurentPolynomial TensorProduct

namespace TwistedAlexanderB

/-- The representation `α ⊗ φ` of the group `π` on `V[t^{±1}] = R[t^{±1}] ⊗_R V`, a module over
the Laurent polynomial ring `R[t^{±1}]`: an element `g` of `π` sends `p ⊗ v` to
`t^{φ(g)} p ⊗ α(g) v`. -/
noncomputable def coefficientRep {π R V : Type} [Group π] [CommRing R] [AddCommGroup V]
    [Module R V] (φ : π →* Multiplicative ℤ) (α : Representation R π V) :
    Representation R[T;T⁻¹] π (R[T;T⁻¹] ⊗[R] V) where
  toFun g := (LaurentPolynomial.T (φ g).toAdd : R[T;T⁻¹]) • (α g).baseChange R[T;T⁻¹]
  map_one' := by
    rw [φ.map_one, α.map_one, toAdd_one, LaurentPolynomial.T_zero, one_smul,
      LinearMap.baseChange_one]
  map_mul' g g' := by
    rw [φ.map_mul, α.map_mul, toAdd_mul, LaurentPolynomial.T_add, LinearMap.baseChange_mul,
      smul_mul_smul_comm]

/-- The `i`-th twisted Alexander module `H_i(N; V[t^{±1}])` of the pointed space `(N, x₀)`: the
`i`-th homology of the complex of the coinvariants of `π₁(N, x₀)` on the tensor products of
`V[t^{±1}]`, with the action `coefficientRep φ α`, and the singular chains of the universal cover
of `N`, on which the element `g` acts by `(σ, c) ↦ (σ, g⁻¹ · c)`.  It is a module over
`R[t^{±1}]`. -/
noncomputable def module {N : Type} [TopologicalSpace N] {x₀ : N} {R V : Type} [CommRing R]
    [AddCommGroup V] [Module R V] (φ : FundamentalGroup N x₀ →* Multiplicative ℤ)
    (α : Representation R (FundamentalGroup N x₀) V) (i : ℕ) : ModuleCat R[T;T⁻¹] :=
  ((AlgebraicTopology.universalCoverChains R[T;T⁻¹] N x₀).coinvariantsTensorObj
    (Rep.of (coefficientRep φ α))).homology i

end TwistedAlexanderB

/-- The Laurent polynomial `Δ` is an *`i`-th twisted Alexander polynomial* of the space `N` with
base point `x₀`, with respect to the homomorphism `φ : π₁(N, x₀) → ℤ`, which is a class in
`H¹(N; ℤ)`, and the representation `α : π₁(N, x₀) → Aut_R(V)` on a module `V` over the commutative
ring `R`: it is an order of the `R[t^{±1}]`-module
`H_i(N; V[t^{±1}]) = H_i(C_*(Ñ) ⊗_{ℤ[π₁(N)]} V[t^{±1}])`, where `Ñ` is the universal cover of `N` and
`V[t^{±1}] = R[t^{±1}] ⊗_R V`.  The fundamental group acts on `Ñ` by deck transformations, and its
element `g` acts on `V[t^{±1}]` by `p ⊗ v ↦ t^{φ(g)} p ⊗ α(g) v`.

In the source `π₁(N)` acts on the left on the universal cover by deck transformations, so the
product of two loops is the first followed by the second.  With this product the loops form a group
`π`, to which Mathlib's is isomorphic by `g ↦ g⁻¹`.  A class `φ` on `π` has the same values on loops
here, and a representation `β : π → Aut_R(V)` is given here as `α(g) = β(g⁻¹)`.  The polynomials for
this `φ` and `α` are the orders of `H_i(C_*(E) ⊗_{ℤ[π]} V[t^{±1}])` for a universal covering `E` of
`N`, where `g` in `π` acts on `V[t^{±1}]` as `t^{φ(g)} ⊗ β(g)`: this is
`TwistedAlexanderB.isTwistedAlexanderPolynomial_iff_isOrderB_universalCovering`.  The isomorphism
`g ↦ g⁻¹` carries this whole action to the one above
(`TwistedAlexanderB.coefficientRep_inv_eq_comp_concatEquiv`).  On the circle, if `φ(g) = 1` and
`β(g) = 2` for the positive loop `g`, so that `α(g) = 1/2`, the polynomial of degree zero is
`2 t - 1` and not `t - 2` (`TwistedAlexanderB.isTwistedAlexanderPolynomial_circle_zero_doubling`).

A homomorphism `α : π₁(N) → G` to a group enters through the regular representation of `G` on
`R[G]` composed with `α`, a subgroup `π̃` through the permutation representation on `R[π₁(N)/π̃]`,
and the trivial representation on `R` gives the untwisted polynomials; the polynomial written
without a degree is the one with `i = 1`.  The complex is defined for every pointed space: a space
without a universal cover has the same lifted simplices.

Convention: Mathlib's π₁ has g*h = h followed by g and is the sources' group by g ↦ g⁻¹; φ and α are both read along this isomorphism, so the sources' class and representation have the values φ(γ⁻¹) and α(γ⁻¹) on a loop γ, and g acts by t^φ(g) α(g). R, V, φ arbitrary; no finite presentation: order 0. An element g of π₁ moves a path class c from the base point to g⁻¹·c, a left action.
See more: friedl-vidussi-twisted-alexander-fibered p.11
See more: friedl-vidussi-twisted-alexander-fibered p.12
See more: friedl-vidussi-twisted-alexander-fibered p.7 -/
def IsTwistedAlexanderPolynomial {N : Type} [TopologicalSpace N] {x₀ : N} {R V : Type}
    [CommRing R] [AddCommGroup V] [Module R V] (φ : FundamentalGroup N x₀ →* Multiplicative ℤ)
    (α : Representation R (FundamentalGroup N x₀) V) (i : ℕ) (Δ : R[T;T⁻¹]) : Prop :=
  Module.IsOrderB R[T;T⁻¹] (TwistedAlexanderB.module φ α i) Δ
