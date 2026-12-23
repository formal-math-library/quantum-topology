/-
Standard Heegaard splittings of three-space.
-/
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Manifold.BicollarSide
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.Orientation.Prod
import Canon.Published2.BoundingDiscs
import Canon.Published2.Heegaard.DualCurves
import Canon.Surface.Basic

/-!
# Standard Heegaard splittings of three-space

A closed surface in `ℝ³` cuts the 3-sphere, which is `ℝ³` with a point at infinity, into two sides.
The splitting is the standard one when the surface carries a system of meridians of either side and
the two systems are dual: meridians with the same number meet once, all others are disjoint.

## Main definition

* `Published2.Heegaard.IsStandardSplitting g o C V α β`: the surface with bicollar `C` that bounds
  `V` gives the standard splitting of genus `g`, with the dual systems of meridians `α` and `β`.
-/

open Set
open scoped Manifold ContDiff

namespace Published2.Heegaard

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold J 1 F]

/-- A **standard Heegaard splitting of three-space of genus `g`, with dual systems of meridians**.

A closed oriented surface `F` of genus `g` lies in `ℝ³` as the level zero of an
orientation-preserving smooth bicollar `C : F × ℝ → ℝ³`, and bounds there the open region `V`, on
the side of the negative levels.  On `F` there are `g` curves `α i` which bound disjoint discs in
`V`, and `g` curves `β i` which bound disjoint discs on the other side of `F`.  The curve `α i`
meets `β i` in one point, transversally, and is disjoint from the other `β j`.

So `(F; α, β)` is the standard Heegaard diagram of genus `g` of the 3-sphere.

See more: standard notion (F. Waldhausen, Heegaard-Zerlegungen der 3-Sphäre, Topology 7 (1968), 195-203)
Convention: the splitting of the 3-sphere is given in `ℝ³`, with the point at infinity on either side; that the two sides are handlebodies follows from the discs by Alexander's theorem and is not asked; `F × ℝ` has the product orientation, so that `F` is oriented as the boundary of `V`. -/
structure IsStandardSplitting (g : ℕ) (o : Manifold.Orientation J F)
    (C : F × ℝ → EuclideanSpace ℝ (Fin 3)) (V : Set (EuclideanSpace ℝ (Fin 3)))
    (α β : Fin g → Circle → F) : Prop where
  /-- `F` is a closed surface of genus `g`. -/
  isOfType : Surface.IsOfType F g 0 0
  /-- `C` is a smooth bicollar of `F` in space, and `V` is the side of the negative levels. -/
  isBicollarBounding : Manifold.IsBicollarBounding J (𝓡 3) C V
  /-- The bicollar preserves orientation. -/
  preserves : (o.prod Manifold.lineOrientation).Preserves (Manifold.Orientation.euclidean 3) C
  /-- The curves `α i` and `β i` meet once, and curves with different numbers are disjoint. -/
  isGeometricallyDual : IsGeometricallyDual J α β
  /-- The curves `α i` bound disjoint discs in `V`. -/
  boundDisjointDiscsIn :
    BoundingDiscs.BoundDisjointDiscsIn V fun i => range fun z => C (α i z, 0)
  /-- The curves `β i` bound disjoint discs on the other side. -/
  boundDisjointDiscsIn_compl :
    BoundingDiscs.BoundDisjointDiscsIn (closure V)ᶜ fun i => range fun z => C (β i z, 0)

end Published2.Heegaard
