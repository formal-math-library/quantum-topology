/-
The zero section of a sum of tautological lines over the projective line.
-/
import Canon.Lemmas.StatementNotions.GromovWitten.TautologicalSpace

/-!
# The zero section of a sum of tautological lines

## Main definitions

* `StatementNotions.GromovWitten.zeroSection`: the line in the total space of `O(-1)^n`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Limits GromovWitten

namespace StatementNotions.GromovWitten

/-- The **zero section** of the total space of `O(-1)^n` over the projective line: over each
standard chart it is the point of the trivial bundle whose fibre coordinates are all zero.  For two
copies over `ℂ` it is the rigid curve in the resolved conifold.

See more: dsv-large-n-duality p.5 -/
def zeroSection (k : Type) [Field k] (n : Type) :
    (projectiveLine k).left ⟶ (tautologicalSpace k n).left :=
  ((projectiveLine k).left.openCoverOfIsOpenCover (standardChart k)
      (.mk (iSup_standardChart_eq_top k))).glueMorphisms
    (fun i => AffineSpace.homOfVector (𝟙 _) 0 ≫ tautologicalSpace.chart k n i)
    fun _ _ => tautologicalSpace.zeroVector_chart_eq k n _ _ pullback.condition

end StatementNotions.GromovWitten
