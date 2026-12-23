/-
Values of relative cohomology classes on paths, cycles and homology classes.
-/
import Canon.AlgebraicTopology.RelativePath
import Canon.AlgebraicTopology.SingularCohomology.Kronecker

/-!
# Values of relative cohomology classes

A relative cocycle of a pair `(X, S)` is evaluated on singular chains of `X`.  In degree one its
class has a value on every path of `X` between two points of `S`; in every degree the value of the
cocycle on a cycle of `X` depends only on the class of the cocycle and the homology class of the
cycle.

## Main definitions

* `Published2.RelativeCohomology.pathValue R A S hx hy γ`: the value on a path between points of
  `S` of a class of `H^1(X, S; A)`.
* `Published2.RelativeCohomology.cycleValue R X A S n`: the values of relative cocycles on cycles.
* `Published2.RelativeCohomology.homologyValue R X A S n`: the homomorphism
  `H^n(X, S; A) → Hom_R(H_n(X; R), A)`.
-/

universe u v w

open AlgebraicTopology

noncomputable section

namespace Published2.RelativeCohomology

variable (R : Type w) [CommRing R] (X : Type u) [TopologicalSpace X]
  (A : Type v) [AddCommGroup A] [Module R A]

variable {X} in
/-- The **value of a relative class on a path**: a path `γ` of `X` from a point of `S` to a point
of `S` is a cycle relative to `S`, and a class of `H^1(X, S; A)` takes on it the value `φ(γ)` of
any cocycle `φ` of the class.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.27.
See more: bcgp-non-semisimple-tqft p.13 ; Friedl, Algebraic Topology I–VI (lecture notes), Lemma
74.6(1) -/
def pathValue (S : Set X) {x y : X} (hx : x ∈ S) (hy : y ∈ S) (γ : Path x y) :
    relativeCohomology R X A S 1 →ₗ[R] A :=
  relativeCohomology.evalPath R A S hx hy γ

/-- The **Kronecker pairing of cocycles and cycles**: a singular `n`-cocycle `φ` of `X` that
vanishes on the singular simplices of the subset `S` gives the homomorphism `z ↦ φ(z)` from the
singular `n`-cycles of `X` over `R` to the module `A` of coefficients; for `z = ∑ rᵢ σᵢ` the value
is `∑ rᵢ • φ(σᵢ)`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.27.
See more: Friedl, Algebraic topology I-VI, Lemma 74.6(1); Powell, Algebraic Topology IV, Lemma 20.2
Convention: chains are those of Mathlib with coefficients in the ring, lifted to the universe of `X`; the usual pairing takes all cocycles with coefficients in the ring, the case `S = ∅` and `A = R`. -/
def cycleValue (S : Set X) (n : ℕ) :
    relativeCocycles R X A S n →ₗ[R]
      ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).cycles n →ₗ[R] A) :=
  (LinearMap.lcomp R A ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
    (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).iCycles n).hom).comp
      ((singularChainEval R n).comp (relativeCocycles R X A S n).subtype)

/-- The **values of relative classes on homology classes**: the homomorphism
`H^n(X, S; A) → Hom_R(H_n(X; R), A)` that sends the class of a relative cocycle `φ` to the
homomorphism `[z] ↦ φ(z)`.  It is the restriction `H^n(X, S; A) → H^n(X; A)` to absolute classes,
followed by the adjoint of the Kronecker pairing of `X`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.27; Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.30.
See more: Friedl, Algebraic Topology I–VI (lecture notes), Lemma 74.6(1),(3) -/
def homologyValue (S : Set X) (n : ℕ) :
    relativeCohomology R X A S n →ₗ[R]
      ((((singularHomologyFunctor (ModuleCat.{max u w} R) n).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)) →ₗ[R] A) :=
  (singularCohomologyB.kronecker R X A n).comp (relativeCohomology.forget R X A S n)

end Published2.RelativeCohomology
