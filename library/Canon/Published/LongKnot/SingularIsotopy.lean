/-
Isotopy of singular long knots.
-/
import Canon.GaussDiagram.Formula.LongFiniteType

/-!
# Isotopy of singular long knots

Two singular long knots with the same number of double points are isotopic when a smooth family of
singular long knots with that number of double points joins them.

* `Published.LongKnot.SingularIsotopic`: this relation.
-/

open Knot

open scoped ContDiff

namespace Published.LongKnot

/-- The singular long knots `K` and `K'` with `k` double points are *isotopic*: a family `F u` of
singular long knots with `k` double points, depending smoothly on `u ∈ ℝ` jointly with the parameter
of the line, joins `K = F 0` to `K' = F 1` and is equal to the fixed line outside one compact set of
parameters.

See more: standard textbooks
Convention: isotopy through singular long knots with a fixed number of transversal double points and a common compact support, indexed by `u ∈ ℝ` with the two knots at `0` and `1`; for `k = 0` it is isotopy of long knots. -/
def SingularIsotopic {k : ℕ} (K K' : SingularLongKnot k) : Prop :=
  ∃ F : ℝ → SingularLongKnot k, ContDiff ℝ ∞ (fun p : ℝ × ℝ => (F p.1).toFun p.2) ∧
    (∃ R : ℝ, ∀ u t, R ≤ |t| → (F u).toFun t = LongKnot.line t) ∧ F 0 = K ∧ F 1 = K'

end Published.LongKnot
