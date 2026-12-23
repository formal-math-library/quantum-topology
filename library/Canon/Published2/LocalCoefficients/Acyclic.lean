import Canon.Published2.LocalCoefficients.Relative

/-!
# Acyclic pairs for local coefficients

A pair `(X, A)` is acyclic for a system `L` of local coefficients on `X` if its relative homology
with coefficients in `L` vanishes in every degree.

## Main definitions

* `Published2.LocalCoefficients.IsAcyclicPair L A`: the relative homology `H_*(X, A; L)` vanishes.
-/

universe u v w

namespace Published2.LocalCoefficients

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X]

/-- The pair `(X, A)` is **acyclic** for the system `L` of local coefficients on the space `X`: the
relative homology `H_n(X, A; L)` is zero in every degree `n`.

See more: fnop-foundations-four-manifolds p.120 -/
def IsAcyclicPair (L : LocalSystem.{u, v, w} R X) (A : Set X) : Prop :=
  ∀ n, CategoryTheory.Limits.IsZero (relativeHomology L A n)

end Published2.LocalCoefficients
