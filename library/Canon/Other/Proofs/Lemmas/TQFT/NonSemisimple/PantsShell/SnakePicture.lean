import Canon.Other.Proofs.Lemmas.Manifold.RoundRegion
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.Creation
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.CylinderPlanar

/-!
# The snake in space

The creation of a pair of opposite spheres beside a cylinder, followed by the shell picture on the
first two of the three spheres beside a cylinder, lies planar between two round spheres: the shell
picture in the middle, the turned one above it and straight lanes below and above both.

## Main definitions

* `Canon.PantsShell.snakeRegion`, `Canon.PantsShell.laneHeights`, `Canon.PantsShell.shellNet`;
* `Canon.PantsShell.IsSnakePicture`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.PantsShell

open RoundPants (slot colour label)
open DecoratedSurface (gradingSphere)
open Canon.Manifold

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The height of the bottom of the snake. -/
def snakeLow : ℝ := sphereHeight - 8 * (2 * sphereHeight + 1)

/-- The height of the top of the snake. -/
def snakeHigh : ℝ := sphereHeight + 8 * (2 * sphereHeight + 1)

theorem snakeLow_lt : snakeLow < -sphereHeight - 1 := by
  have := sphereHeight_pos
  rw [snakeLow]
  linarith

theorem lt_snakeHigh : 3 * sphereHeight + 1 < snakeHigh := by
  have := sphereHeight_pos
  rw [snakeHigh]
  linarith

/-- The round region of the snake. -/
def snakeRegion : RoundRegion where
  numHoles := 1
  centre := 0
  radius := Real.exp snakeHigh
  holeCentre _ := 0
  holeRadius _ := Real.exp snakeLow
  radius_pos := Real.exp_pos _
  holeRadius_pos _ := Real.exp_pos _
  inside _ := by
    rw [dist_self, add_zero, Real.exp_lt_exp]
    linarith [snakeLow_lt, lt_snakeHigh, sphereHeight_pos]
  apart i j h := absurd (Subsingleton.elim i j) h

/-- The heights of the straight lanes of the snake. -/
def laneHeights : Set ℝ :=
  Icc snakeLow (-sphereHeight) ∪ Icc (3 * sphereHeight) snakeHigh

/-- What the net of the shell covers in its plane, for the degree `l`. -/
def shellNet (l : ℤ) : Set ℂ :=
  shellSquare '' Icc 0 1 ∪ (⋃ i, shellArc (slot l (-l) i) '' Icc 0 1) ∪ shellCap '' Icc 0 1

variable {r : ℕ} [r.AtLeastTwo] {l : ℤ}

/-- `S` lies planar in the region of the snake by `ι`, its collars those of the lowest and the
highest cylinder of lanes: its graph is straight lanes at the heights of these, the net of the
shell and the net turned over, each strand with its colour and direction. -/
structure IsSnakePicture
    (S : DecoratedCobordism (gradingSphere r l)
      ((DecoratedSurface.empty r).disjointUnion (gradingSphere r l)))
    (ι : S.Carrier → E3) : Prop where
  isPlanarIn : S.IsPlanarIn snakeRegion.closed ι
  hasAdaptedCollar : S.HasAdaptedCollar
  hasAdaptedInCollar : S.HasAdaptedInCollar
  inCollar_eq : ∀ x z, ι (S.bordism.inCollar (x, z)) = cylinderMap snakeLow (-sphereHeight)
    ((gradingSphere r l).identityCylinder.bordism.inCollar (x, z))
  outCollar_eq : ∀ x z, ι (S.bordism.outCollar (Sum.inr x, z)) =
    cylinderMap (3 * sphereHeight) snakeHigh
      ((gradingSphere r l).identityCylinder.bordism.outCollar (x, z))
  image_eq : ι '' S.graph.image =
    (⋃ i, (fun w ↦ leftShell w (Subtype.val ((gradingSphere r l).point i).proj)) '' laneHeights) ∪
      slicePoint '' (shellNet l ∪ turnSlice '' shellNet l)
  coupons_eq : S.graph.couponsAlong ι =
    {(label l (-l) r, fun p ↦ slicePoint (shellSquare p.1)),
      (turnedLabel l r, fun p ↦
        slicePoint (turnSlice (shellSquare (EmbeddedRibbonGraph.turnOver p.1))))}
  lane_mem : ∀ i, ∀ w ∈ laneHeights, laneStrand l i w ∈ S.graph.strandsAlong (𝓡 3) ι univ
  strands : ∀ q ∈ S.graph.strandsAlong (𝓡 3) ι univ,
    (∃ i, ∃ w ∈ laneHeights, q = laneStrand l i w) ∨
    ((∃ i, ∃ t ∈ Icc (0 : ℝ) 1, q.2.1.proj = slicePoint (shellArc (slot l (-l) i) t) ∧
      q.1 = colour l (-l) r (slot l (-l) i) ∧
      slicePoint (deriv (shellArc (slot l (-l) i)) t) ∈ q.2.2) ∨
    ∃ t ∈ Icc (0 : ℝ) 1, q.2.1.proj = slicePoint (shellCap t) ∧
      q.1 = colour l (-l) r 0 ∧ slicePoint (deriv shellCap t) ∈ q.2.2) ∨
    ((∃ i, ∃ t ∈ Icc (0 : ℝ) 1,
      q.2.1.proj = slicePoint (turnSlice (shellArc (slot l (-l) i) t)) ∧
      q.1 = colour l (-l) r (slot l (-l) i) ∧
      -(fderiv ℝ turn (slicePoint (shellArc (slot l (-l) i) t))
        (slicePoint (deriv (shellArc (slot l (-l) i)) t))) ∈ q.2.2) ∨
    ∃ t ∈ Icc (0 : ℝ) 1, q.2.1.proj = slicePoint (turnSlice (shellCap t)) ∧
      q.1 = colour l (-l) r 0 ∧
      -(fderiv ℝ turn (slicePoint (shellCap t)) (slicePoint (deriv shellCap t))) ∈ q.2.2)

end Canon.PantsShell

end
