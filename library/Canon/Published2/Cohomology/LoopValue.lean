/-
Values of first cohomology classes on loops.
-/
import Canon.AlgebraicTopology.RelativePath

/-!
# Values of first cohomology classes on loops

A loop of a space is a singular cycle of dimension one, so a class of the first cohomology has a
value on it, the value of any of its cocycles.

## Main definitions

* `Published2.Cohomology.loopValue R A γ`: the value on the loop `γ` of a class of `H^1(X; A)`.
-/

universe u v w

open AlgebraicTopology

noncomputable section

namespace Published2.Cohomology

/-- The **value of a first cohomology class on a loop** `γ` of `X`: a class of `H^1(X; A)` takes on
it the value `φ(γ)` of any singular cocycle `φ` of the class, its Kronecker pairing with the
homology class of the loop.  For `A = ℤ/2` this is the degree along `γ` modulo two.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.27.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §74.3, Lemma 74.6
Convention: a loop is a path whose ends agree, read as a singular simplex of dimension one. -/
def loopValue (R : Type w) [CommRing R] {X : Type u} [TopologicalSpace X] (A : Type v)
    [AddCommGroup A] [Module R A] {x : X} (γ : Path x x) : singularCohomologyB R X A 1 →ₗ[R] A :=
  singularCohomologyB.evalLoop R A γ

end Published2.Cohomology
