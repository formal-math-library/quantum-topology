import Canon.Other.Proofs.Lemmas.TQFT.BHMV.TransversalDiagram
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Seams of the complement of a pants decomposition

A seam is an open strip in the complement of a diagram whose axis runs between points of the
curves away from the strands of straight diagrams. At its last end it is the sector of a side of a
band about the angle `1/2`, which no other seam enters.

## Main definitions

* `Canon.Seam`, `Canon.Seam.axis`;
* `Canon.IsSeamFamily`: disjoint seams, each alone at its last end;
* `Canon.seamCrossings`: the points of a shadow on the axes;
* `Canon.IsSeamTransverse`.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff Real

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- A seam of a diagram with bands `b`. -/
structure Seam (P : SimpleDiagram I F) (b : Fin P.numComponents → ℝ × ℝ → F) where
  /-- The strip, with the seam along the first axis. -/
  chart : ℝ × ℝ → F
  /-- The band of the last end. -/
  side : Fin P.numComponents
  /-- The side of the band at the last end. -/
  sign : ℝ
  sign_eq : sign = 1 ∨ sign = -1
  isOpenEmbedding : IsOpenEmbedding chart
  contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ chart
  bijective_mfderiv : ∀ q, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) I chart q)
  disjoint_support : Disjoint (range chart) P.support
  apply_end : ∀ X Y, 0 ≤ X →
    chart (X, Y) = b side (1 / 2 + Real.arctan Y / (2 * π), sign * Real.exp (-X))
  closure_axis : closure (chart '' (univ ×ˢ {0})) ⊆
    chart '' (univ ×ˢ {0}) ∪ ⋃ i, b i '' (Icc (3 / 16 : ℝ) (13 / 16) ×ˢ {0})
  fract_mem : ∀ i t s, |s| ≤ 1 → b i (t, s) ∈ range chart →
    Int.fract t ∈ Ioo (1 / 8 : ℝ) (7 / 8)
  axis_radial : ∀ i t s s', |s| ≤ 2 → |s'| ≤ 2 → 0 < s * s' →
    b i (t, s) ∈ chart '' (univ ×ˢ {0}) → b i (t, s') ∈ chart '' (univ ×ˢ {0})
  axis_end : ∀ t s, s ∈ Ioc (0 : ℝ) 1 → b side (t, sign * s) ∈ chart '' (univ ×ˢ {0}) →
    Int.fract t = 1 / 2

variable {P : SimpleDiagram I F} {b : Fin P.numComponents → ℝ × ℝ → F}

/-- The axis of a seam. -/
def Seam.axis (S : Seam P b) : Set F := S.chart '' (univ ×ˢ {0})

/-- The seams have disjoint strips, and no other one enters the side of the band at the last end
of a seam. -/
structure IsSeamFamily {K : ℕ} (S : Fin K → Seam P b) : Prop where
  disjoint_range : Pairwise fun k l => Disjoint (range (S k).chart) (range (S l).chart)
  alone : ∀ k l, l ≠ k → ∀ t s, s ∈ Ioc (0 : ℝ) 1 →
    b (S k).side (t, (S k).sign * s) ∉ range (S l).chart

variable [IsManifold I ∞ F]

/-- The number of points of the shadow of a link on the axes of the seams. -/
def seamCrossings {K : ℕ} (S : Fin K → Seam P b)
    (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) : ℕ :=
  ∑ k, (L.shadow ∩ (S k).axis).ncard

/-- The shadow of a link crosses the axes of the seams transversally. -/
def IsSeamTransverse {K : ℕ} (S : Fin K → Seam P b)
    (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) : Prop :=
  ∀ k i t X, (L.curve i t).1 = (S k).chart (X, 0) →
    LinearIndependent ℝ ![L.shadowVelocity I Prod.fst i t,
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (S k).chart (X, 0) ((1, 0) : ℝ × ℝ) : E)]

end Canon

end
