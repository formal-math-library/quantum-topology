import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.SplitFamily

/-!
# Flat tangles that narrow at a level

A flat tangle of a row of strands narrows at a level when near this level it consists of straight
strands, fewer than the row has. A loop round a row expands when, up to a multiple of the row, it is
a combination of such tangles.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein.Encircling

open LineKink (Space)

/-- A flat tangle that consists, near the level `level`, of straight strands at the positions
`middle`, two fewer than the row `x` has. -/
structure NarrowTangle {k : ℕ} (x : Fin (k + 2) → ℝ) where
  /-- The level at which the tangle narrows. -/
  level : ℝ
  /-- The half height of the straight part. -/
  width : ℝ
  /-- The positions of the straight strands. -/
  middle : Fin k → ℝ
  /-- The part below the straight strands. -/
  lower : Set (ℝ × ℝ)
  /-- The part above the straight strands. -/
  upper : Set (ℝ × ℝ)
  /-- The matching below. -/
  lowerMatching : PlanarMatching (k + 2) k
  /-- The matching above. -/
  upperMatching : PlanarMatching k (k + 2)
  /-- The number of circles below. -/
  lowerCircles : ℕ
  /-- The number of circles above. -/
  upperCircles : ℕ
  width_pos : 0 < width
  abs_level_lt : |level| + width < 1 / 2
  middle_strictMono : StrictMono middle
  abs_middle_lt : ∀ i, |middle i| < 1 / 16
  isPlanarTangle_lower :
    IsPlanarTangle x middle (-1) (level - width) lower lowerMatching lowerCircles
  isPlanarTangle_upper :
    IsPlanarTangle middle x (level + width) 1 upper upperMatching upperCircles
  abs_fst_le : ∀ p ∈ lower ∪ upper, |p.1| ≤ 5 / 8

namespace NarrowTangle

variable {k : ℕ} {x : Fin (k + 2) → ℝ} (N : NarrowTangle x)

/-- The straight part of a narrowing tangle. -/
def straight : Set (ℝ × ℝ) :=
  {p | |p.2 - N.level| ≤ N.width ∧ ∃ i, p.1 = N.middle i}

/-- The framed points of a narrowing tangle. -/
def framedPoints : Set (Space × Space) := planarLift (N.lower ∪ N.straight ∪ N.upper)

end NarrowTangle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] (o : ManifoldOrientation I M) {R : Type*} [CommRing R]
  (A : Rˣ)

/-- A loop at the middle level round the row is its value times the row plus the combination of
the narrowing tangles, in every box and whatever the rest of the link is. -/
def Expands {k : ℕ} (x : Fin (k + 2) → ℝ) {ι : Type} [Fintype ι] (coef : ι → R)
    (N : ι → NarrowTangle x) : Prop :=
  ∀ (φ : Space → M), IsPositiveEmbedding o φ →
    ∀ (C : Set (TangentBundle I M)) (L L₀ : FramedLink I M),
    HoldsInBox φ C (loopedRow x {0}) L → HoldsInBox φ C (loopedRow x ∅) L₀ →
    ∃ L' : ι → FramedLink I M, (∀ i, HoldsInBox φ C (N i).framedPoints (L' i)) ∧
      SkeinModule.mk o R A L - loopEigen A (k + 2) • SkeinModule.mk o R A L₀ =
        ∑ i, coef i • SkeinModule.mk o R A (L' i)

end Canon.Skein.Encircling

end
