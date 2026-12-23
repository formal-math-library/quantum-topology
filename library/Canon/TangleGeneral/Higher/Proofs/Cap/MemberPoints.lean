import Canon.TangleGeneral.Continuous.Proofs.Simplex
import Canon.TangleGeneral.Generation.Proofs.StepLocal.Member
import Canon.TangleGeneral.Higher.Proofs.Cap.Horizontal
import Canon.TangleGeneral.Higher.Proofs.TuplePoints

/-!
# The horizontal points of a member are the marked points

A family of tangles of dimension `n + 1` gives a family of members in the times alone, all of
whose heights vanish.  Its horizontal points are the points whose vertical space is horizontal
for the last coordinate, so the marked points of labelled tangles, and having one extremum on
every member leaves at most one marked point in each member.

## Main results

* `TangleGeneral.Higher.isHorizontalIn_simplexMembers_iff`: these are the marked points.
* `TangleGeneral.Higher.isPoint_unique_of_hasOneExtremum`: one extremum leaves one marked point.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon.Bordism HigherBord HigherTangle
open TangleGeneral.Continuous (Plane stableTuple mem_union_stableTuple simplexMembers)
open TangleGeneral.Labels (LabelledSimplex Labelled pathStart)
open TangleGeneral.Generation (IsHorizontalIn IsExtremumIn HasOneExtremum)
open scoped Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {J : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {m : SimplexCategoryᵒᵖ}

/-- **The horizontal points of the members of labelled tangles are the marked points.** -/
theorem isHorizontalIn_simplexMembers_iff
    (z : ((Labelled (r := 0) (pathStart π)).obj J).obj m) {s : ExtSimplex m.unop.len}
    {y : Fin (k + (n + 1)) → ℝ} :
    IsHorizontalIn (k := k + n) (simplexMembers (z : LabelledSimplex _ _ _) s).base
        ((0 : ℕ → ℝ), y) ↔ (horizontalMarking (pathStart π)).IsPoint z y s :=
  (isHorizontalIn_stableTuple_iff (k := k + n)
    (z : LabelledSimplex (r := 0) (pathStart π) (fun i ↦ (J.unop i).len)
        m.unop.len).toPBordSimplex s).trans
    (and_iff_right rfl)

/-- **One extremum leaves at most one marked point**, when every marked point is one of the
extrema. -/
theorem isPoint_unique_of_hasOneExtremum {ε : ℝ}
    (z : ((Labelled (r := 0) (pathStart π)).obj J).obj m) {s : ExtSimplex m.unop.len}
    (h : HasOneExtremum (k := k + n) ε (simplexMembers (z : LabelledSimplex _ _ _) s).base)
    (hext : ∀ e, IsHorizontalIn (k := k + n) (simplexMembers (z : LabelledSimplex _ _ _) s).base e →
      IsExtremumIn (k := k + n) ε (simplexMembers (z : LabelledSimplex _ _ _) s).base e)
    {y y' : Fin (k + (n + 1)) → ℝ} (hy : (horizontalMarking (pathStart π)).IsPoint z y s)
    (hy' : (horizontalMarking (pathStart π)).IsPoint z y' s) : y = y' := by
  have hz := (isHorizontalIn_simplexMembers_iff z).2 hy
  have hz' := (isHorizontalIn_simplexMembers_iff z).2 hy'
  exact (congrArg Prod.snd ((h _ (hext _ hz) _ hz'.1).1 hz') :).symm

end TangleGeneral.Higher
