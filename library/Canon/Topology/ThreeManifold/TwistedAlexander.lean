/-
Twisted homology of a pointed space, twisted Alexander modules and twisted Alexander polynomials,
for representations of the fundamental group whose product is concatenation.
-/
import Canon.TwistedAlexander.Basic
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup.Core
import Mathlib.RepresentationTheory.Rep.Res
import Mathlib.Algebra.Group.Equiv.Opposite

/-!
# Twisted homology, twisted Alexander modules, twisted Alexander polynomials

Let `X` be a topological space with base point `x₀`.  In this file its fundamental group is
`FundamentalGroup.Concat X x₀`: the loop classes at `x₀`, the product of two of them being the
class of the first loop followed by the second.  The class of a loop `γ` acts on the universal
cover `X̃` of `X`, whose points are the classes of the paths starting at `x₀`, by the deck
transformation that sends the class of a path `c` to the class of `γ` followed by `c`.  This is a
left action.

* `TwistedAlexander.twistedHomology k X x₀ M i`: the homology `H_i(X; M)` of `X` twisted by a
  representation `M` of the fundamental group over a commutative ring `k`, the `i`-th homology
  of the complex `C_*(X̃) ⊗_{ℤ[π₁(X, x₀)]} M`.
* `TwistedAlexander.module X x₀ α φ i`: the `i`-th twisted Alexander module
  `H_i(X; V[t^{±1}])` of `(X, α, φ)`, for a representation `α` on an `R`-module `V` and a
  homomorphism `φ` to the integers.
* `TwistedAlexander.IsPolynomial X x₀ α φ i Δ`: the Laurent polynomial `Δ` is an `i`-th twisted
  Alexander polynomial of `(X, α, φ)`, an order of the `i`-th twisted Alexander module.

The chain complex of the universal cover is `AlgebraicTopology.universalCoverChains`, which
carries an action of Mathlib's `FundamentalGroup X x₀`.  The product of Mathlib's group is the
concatenation in the opposite order, and its element `g` acts on the universal cover as the
inverse of the loop `g` does above.  So its element `g` is the element `g⁻¹` of the group of
this file (`TwistedAlexander.concatEquiv`), and representations are carried from one group to
the other along this isomorphism.  With `α` carried in this way and `φ` having the same values
on loops, the twisted Alexander polynomials of this file are those of
`IsTwistedAlexanderPolynomial`, which is stated for Mathlib's group.
-/

open scoped LaurentPolynomial TensorProduct

noncomputable section

namespace TwistedAlexander

/-- The isomorphism from Mathlib's fundamental group of `(X, x₀)`, whose product is the
concatenation of loops in the opposite order, to the group `FundamentalGroup.Concat X x₀` with
the same elements, whose product is the concatenation: a loop class goes to its inverse.  The
deck transformation of Mathlib's `g` on the universal cover, `c ↦ g⁻¹ · c`, is that of the image
of `g`: concatenation with the loop `g⁻¹` before the path class `c`. -/
def concatEquiv (X : Type) [TopologicalSpace X] (x₀ : X) :
    FundamentalGroup X x₀ ≃* FundamentalGroup.Concat X x₀ :=
  MulEquiv.inv' (FundamentalGroup X x₀)

/-- The representation `α ⊗ φ` of a group `G` on `V[t^{±1}] = R[t^{±1}] ⊗_R V`, for a
representation `α` of `G` on an `R`-module `V` and a homomorphism `φ` from `G` to the integers:
an element `g` sends `p ⊗ v` to `t^{φ(g)} p ⊗ α(g) v`. -/
def tensorRep {R G V : Type} [CommRing R] [Group G] [AddCommGroup V] [Module R V]
    (α : Representation R G V) (φ : G →* Multiplicative ℤ) :
    Representation R[T;T⁻¹] G (R[T;T⁻¹] ⊗[R] V) :=
  TwistedAlexanderB.coefficientRep φ α

/-- The *twisted homology* `H_i(X; M)` of the pointed space `(X, x₀)` with coefficients in a
representation `M` of its fundamental group on a module over the commutative ring `k`: the
`i`-th homology of the complex of `k`-modules `C_*(X̃) ⊗_{ℤ[π₁(X, x₀)]} M`.  Here `X̃` is the
universal cover of `X`, on which the fundamental group acts on the left by deck
transformations, and its chains are a right module over the group ring by `σ · g = g⁻¹ σ`; so
in the tensor product `g σ ⊗ g m` and `σ ⊗ m` are identified.

The fundamental group is `FundamentalGroup.Concat X x₀`, and the class of a loop `γ` acts on
`X̃` by sending the class of a path `c` from `x₀` to the class of `γ` followed by `c`.  The
chains of `X̃` are the singular chains in the form of
`AlgebraicTopology.universalCoverChains`: the free `k`-module on the pairs `(σ, c)` of a
singular simplex `σ` of `X` and a class `c` of paths from `x₀` to the vertex `0` of `σ`.  The
complex `C_*(X̃) ⊗_{ℤ[π₁(X, x₀)]} M` is the complex of the coinvariants of the fundamental
group on `M ⊗_k k[simplices of X̃]`.

See more: standard textbooks
Convention: the class γ of FundamentalGroup.Concat acts on the universal cover by (σ, c) ↦ (σ, γ·c), a left action; the coinvariants of M ⊗ chains are chains ⊗ M over the group ring for σ·g = g⁻¹σ; singular chains stand for cellular ones; X is any pointed space. -/
def twistedHomology (k : Type) [CommRing k] (X : Type) [TopologicalSpace X] (x₀ : X)
    (M : Rep.{0} k (FundamentalGroup.Concat X x₀)) (i : ℕ) : ModuleCat.{0} k :=
  ((AlgebraicTopology.universalCoverChains k X x₀).coinvariantsTensorObj
    (Rep.res (concatEquiv X x₀).toMonoidHom M)).homology i

/-- The *`i`-th twisted Alexander module* `H_i(X; V[t^{±1}])` of the pointed space `(X, x₀)`,
for a representation `α` of its fundamental group on a module `V` over the commutative ring `R`
and a homomorphism `φ` from the fundamental group to the integers.  It is the twisted homology
`TwistedAlexander.twistedHomology` of `X` in degree `i` with coefficients in the module
`V[t^{±1}] = R[t^{±1}] ⊗_R V` over the ring `R[t^{±1}]` of Laurent polynomials, on which a
loop class `g` acts as `α ⊗ φ`: it sends `p ⊗ v` to `t^{φ(g)} p ⊗ α(g) v`.  It is a module
over `R[t^{±1}]`.

See more: friedl-vidussi-twisted-alexander-fibered p.11
See more: friedl-vidussi-survey-twisted-alexander p.6
Convention: X is any pointed space, R any commutative ring, V any R-module and φ any homomorphism, the trivial one too; in the tensor product of V with the Laurent polynomials the Laurent polynomials are the left factor; the chains of the universal cover are the singular ones. -/
def module {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] (X : Type)
    [TopologicalSpace X] (x₀ : X) (α : Representation R (FundamentalGroup.Concat X x₀) V)
    (φ : FundamentalGroup.Concat X x₀ →* Multiplicative ℤ) (i : ℕ) : ModuleCat.{0} R[T;T⁻¹] :=
  twistedHomology R[T;T⁻¹] X x₀ (Rep.of (tensorRep α φ)) i

/-- The Laurent polynomial `Δ` is an *`i`-th twisted Alexander polynomial* of the pointed space
`(X, x₀)`, for a representation `α` of its fundamental group on a module `V` over the
commutative ring `R` and a homomorphism `φ` from the fundamental group to the integers: `Δ` is
an order of the `i`-th twisted Alexander module `H_i(X; V[t^{±1}])`, the module
`TwistedAlexander.module X x₀ α φ i` over the ring `R[t^{±1}]` of Laurent polynomials.  An order
of a module is a greatest common divisor of the maximal minors of its presentation matrices.

See more: friedl-vidussi-twisted-alexander-fibered p.11
Convention: X is any pointed space, R any commutative ring, V any R-module and φ any homomorphism; over a domain an order is determined up to a unit; for a module without a finite presentation the only order is 0. -/
def IsPolynomial {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] (X : Type)
    [TopologicalSpace X] (x₀ : X) (α : Representation R (FundamentalGroup.Concat X x₀) V)
    (φ : FundamentalGroup.Concat X x₀ →* Multiplicative ℤ) (i : ℕ) (Δ : R[T;T⁻¹]) : Prop :=
  Module.IsOrderB R[T;T⁻¹] (module X x₀ α φ i) Δ

end TwistedAlexander
