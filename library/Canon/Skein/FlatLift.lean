/-
Flat lifts of curves of a surface to its thickening.
-/
import Canon.Skein.Framing

/-!
# Flat lifts

A system of curves on a surface `F` becomes a framed link of `F × ℝ` with the blackboard framing
when it is copied into one level and thickened inside that level.

## Main definition

* `Skein.FramedLink.IsFlatLift L C h`: the framed link `L` is a flat lift of `C` at height `h`.
-/

open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The framed link `L` of the thickened surface `F × ℝ` is a **flat lift** of the system of
curves `C` of `F` at height `h`: its annuli have the curves of `C × {h}` as central curves and
lie inside the level `F × {h}`.  So `L` is `C`, copied to that level, with the blackboard
framing.  It exists for disjoint curves along which the surface keeps its orientation.

See more: przytycki-fundamentals-kbsm p.9
See more: abdiel-frohman-frobenius p.3
Convention: a relation, since the width of the annuli is not fixed; the thickened surface is `F × ℝ` with the height `h` given, in place of a level of `F × I`, `I` the closed unit interval. -/
def FramedLink.IsFlatLift (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (C : Set F) (h : ℝ) : Prop :=
  L.IsFramingOf (C ×ˢ {h}) ∧ (L : Set (F × ℝ)) ⊆ Set.univ ×ˢ {h}

end Skein
