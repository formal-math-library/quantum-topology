import Canon.RingTheory.ClusterAlgebra.ExchangePattern
import Canon.RingTheory.ClusterAlgebra.Geometric
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Defs

namespace Matrix

variable {I I' R : Type*} [Ring R] [LinearOrder R] [DecidableEq I] [DecidableEq I']

def mutate (B : Matrix (I ⊕ I') I R) (k : I) : Matrix (I ⊕ I') I R :=
  of fun i j => if i = .inl k ∨ j = k then -B i j else
    B i j + max (B i k) 0 * max (B (.inl k) j) 0 - max (-B i k) 0 * max (-B (.inl k) j) 0

end Matrix

namespace ClusterAlgebra

abbrev ExchangeGraphVertex {S : Type*} (step relabel : S → S → Prop) (s : S) : Type _ :=
  Quot fun p q : {t // Relation.ReflTransGen step s t} => relabel p.1 q.1

def exchangeGraph {S : Type*} (step relabel : S → S → Prop) (s : S) :
    SimpleGraph (ExchangeGraphVertex step relabel s) :=
  SimpleGraph.fromRel fun u v => ∃ p q, Quot.mk _ p = u ∧ Quot.mk _ q = v ∧ step p.1 q.1

end ClusterAlgebra
