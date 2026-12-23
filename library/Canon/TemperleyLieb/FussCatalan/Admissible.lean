/-
The admissible diagrams of the Fuss–Catalan algebras.
-/
import Canon.TemperleyLieb.FussCatalan

/-!
# Admissible diagrams

* `TemperleyLiebB.FussCatalan.AdmissibleDiagram`: the coloured diagrams that index the basis of a
  Fuss–Catalan algebra.
-/

namespace TemperleyLiebB.FussCatalan

variable {k : ℕ} [NeZero k]

variable (k) in
/-- The Fuss–Catalan diagrams on `n` blocks of `k` places: the non-crossing pairings of the
`2 n k` boundary points of the rectangle in which every arc joins two points of one colour.

See more: bisch-subfactors-planar-algebras p.6
Convention: places count from `0`; with two colours an edge reads `0 1 1 0 0 1 1 0 …`; these diagrams index the basis of `FussCatalan`. -/
def AdmissibleDiagram (n : ℕ) : Type :=
  ColouredDiagram (colour k) (n * k) (n * k)

instance (n : ℕ) : Fintype (AdmissibleDiagram k n) := by
  delta AdmissibleDiagram ColouredDiagram; infer_instance

instance (n : ℕ) : DecidableEq (AdmissibleDiagram k n) := by
  delta AdmissibleDiagram ColouredDiagram; infer_instance

end TemperleyLiebB.FussCatalan
