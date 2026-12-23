/-
The subdivision operator between the twisted simplicial chains of two triangulations.
-/
import Canon.Triangulation.Torsion

/-!
# The subdivision operator

A triangulation and a subdivision of it have the same homology.  The isomorphism is induced by the
chain map that takes a simplex to the sum of the simplices of the same dimension inside it, each
with the sign that compares the orientations.  This chain map is known by where it takes simplices
and vertices, also for coefficients twisted by a representation of the fundamental group.

## Main definitions

* `Published2.SubdivisionOperator.IsSubdivisionOperator f`: the chain map `f` is the subdivision
  operator.
-/

namespace Published2.SubdivisionOperator

universe u

variable {X : Type*} [TopologicalSpace X] {x₀ : X} {F : Type u} [Field F] {k : ℕ}
  {T T' : TriangulationB X} {ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F}
  {γ : ∀ x, Path.Homotopic.Quotient x₀ x}

/-- Let the triangulation `T'` of `X` be a subdivision of the triangulation `T`.  The chain map `f`
from the simplicial chains of `T` to those of `T'`, both with coefficients twisted by the
representation `ρ`, is the *subdivision operator* if it takes every simplex to a chain of simplices
inside it, and every vertex to itself.

Original citation: Munkres, Elements of Algebraic Topology.
See more: Friedman, Singular intersection homology (2019 manuscript)
Convention: coefficients are twisted, so that fixing the vertices replaces Munkres' condition on the augmentation, which a twisted complex lacks; that `T'` is a subdivision is not asked for, but all vertices of `T` have to be vertices of `T'`. -/
structure IsSubdivisionOperator (f : T.twistedChainComplex ρ γ ⟶ T'.twistedChainComplex ρ γ) :
    Prop where
  /-- The simplices with a coefficient in the image of `s` lie in `s`. -/
  carried (n : ℕ) (s : T.Simplex n × Fin k) (s' : T'.Simplex n × Fin k) :
    (f.f n (Pi.single s 1) : T'.Simplex n × Fin k → F) s' ≠ 0 →
      T'.simplex s'.1.1 ⊆ T.simplex s.1.1
  /-- Each vertex of `T` is a vertex of `T'`, to which it is taken with the same coefficient. -/
  vertex (v : T.Simplex 0) : ∃ v' : T'.Simplex 0, T'.simplex v'.1 = T.simplex v.1 ∧
    ∀ i : Fin k, f.f 0 (Pi.single (v, i) (1 : F)) = (Pi.single (v', i) 1 : T'.Simplex 0 × Fin k → F)

end Published2.SubdivisionOperator
