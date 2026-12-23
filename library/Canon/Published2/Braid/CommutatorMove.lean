/-
Knot types modulo pure braid commutators.
-/
import Canon.Braid.Closure
import Canon.Braid.Pure
import Canon.Topology.Knot.ConnectedSum
import Mathlib.GroupTheory.Nilpotent

/-!
# Knot types modulo pure braid commutators

If a braid that closes to a knot is multiplied by a pure braid, it closes to a knot again. By a
theorem of Stanford, Vassiliev invariants of order at most `k` take the same value on two knots
exactly when the knots arise in this way from two braids which differ by an element of the term
`k + 1` of the lower central series of the pure braid group.

## Main definitions

* `Published2.Braid.IsCommutatorMove k`: the relation between two such knot types.
* `Published2.Braid.CommutatorClass k`: the knot types modulo this relation.
* `Published2.Braid.CommutatorClass.ofType`: the class of a knot type.
-/

open scoped Manifold

namespace Published2.Braid

open _root_.Braid

/-- Two knot types **differ by a pure braid commutator** of depth `k`: there are braids `β` and `c`
on the same number of strands such that `β` closes to a knot of the first type and `β c` to a knot
of the second type, where `c` lies in the term `k + 1` of the lower central series of the pure braid
group, which begins with the whole group as its first term.

See more: habiro-claspers p.56
Convention: the depth `k` counts the terms from 0, as Mathlib does; so depth 0 allows every pure braid. Knots are taken in `ℝ³`. -/
def IsCommutatorMove (k : ℕ) (K₁ K₂ : KnotType) : Prop :=
  ∃ (n : ℕ) (β c : BraidGroup n)
    (L₁ L₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
    c ∈ (PureBraidGroup n).lowerCentralSeries k ∧ IsClosure β L₁ ∧ IsClosure (β * c) L₂ ∧
      L₁.knotType = K₁ ∧ L₂.knotType = K₂

/-- The **knot types modulo pure braid commutators** of depth `k`: the quotient of the set of knot
types by the equivalence relation that `IsCommutatorMove k` generates.

See more: standard textbooks -/
def CommutatorClass (k : ℕ) : Type :=
  Quot (IsCommutatorMove k)

/-- The **class of a knot type** modulo pure braid commutators of depth `k`.

See more: standard textbooks -/
def CommutatorClass.ofType (k : ℕ) (K : KnotType) : CommutatorClass k :=
  Quot.mk _ K

end Published2.Braid
