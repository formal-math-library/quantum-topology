import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.BoxMoves
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.PlanarTangle
import Canon.Other.Proofs.Skein.SkeinModule
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Combinations of flat tangles with an empty middle level

A reduction of a polynomial in loops round a row of straight strands is a finite combination of
flat tangles that avoid the middle level of the box, universal for all boxes and all the rest of
the link: whenever links hold the strands with the loops, links hold the tangles and the
combinations agree in the skein module.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein.Encircling

open LineKink (Space)
open PlanarMatching

/-- The flat vertically framed points over a subset of the plane. -/
def planarLift (T : Set (ℝ × ℝ)) : Set (Space × Space) :=
  {q | (q.1 0, q.1 1) ∈ T ∧ q.1 2 = 0 ∧ q.2 = vertical}

/-- The row of straight strands at the positions `x` with loops round it at the levels `τ`. -/
def loopedRow {n : ℕ} (x : Fin n → ℝ) (τ : Finset ℝ) : Set (Space × Space) :=
  lineSet (Finset.univ.image x) ∪ ⋃ t ∈ τ, meridianAt t

/-- A flat tangle below the middle level and one above it, with their matchings of the row and
numbers of circles. -/
structure SplitTangle {n : ℕ} (x : Fin n → ℝ) where
  /-- The part below the middle level. -/
  lower : Set (ℝ × ℝ)
  /-- The part above the middle level. -/
  upper : Set (ℝ × ℝ)
  /-- The matching of the strands below, turned upside down. -/
  lowerMatching : PlanarMatching 0 n
  /-- The matching of the strands above. -/
  upperMatching : PlanarMatching 0 n
  /-- The number of circles below. -/
  lowerCircles : ℕ
  /-- The number of circles above. -/
  upperCircles : ℕ
  isPlanarTangle_lower :
    IsPlanarTangle x Fin.elim0 (-1) 0 lower lowerMatching.reflect lowerCircles
  isPlanarTangle_upper : IsPlanarTangle Fin.elim0 x 0 1 upper upperMatching upperCircles
  abs_fst_le : ∀ p ∈ lower ∪ upper, |p.1| ≤ 5 / 8

namespace SplitTangle

variable {n : ℕ} {x : Fin n → ℝ} (T : SplitTangle x)

/-- The framed points of a split tangle. -/
def framedPoints : Set (Space × Space) := planarLift (T.lower ∪ T.upper)

/-- The number of all circles of a split tangle. -/
def circles : ℕ := T.lowerCircles + T.upperCircles

end SplitTangle

section Roots

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The value of a loop round `k` straight strands on their through part. -/
def loopEigen (k : ℕ) : R := -(A : R) ^ (2 * k + 2) - ((A⁻¹ : Rˣ) : R) ^ (2 * k + 2)

/-- The product of the linear factors at the values for `n, n - 2, …`, down to one or two. -/
def rootPoly : ℕ → Polynomial R
  | 0 => 1
  | 1 => Polynomial.X - Polynomial.C (loopEigen A 1)
  | n + 2 => (Polynomial.X - Polynomial.C (loopEigen A (n + 2))) * rootPoly n

/-- The product over all values up to `N` contains every such product. -/
theorem rootPoly_dvd {n N : ℕ} (h : n ≤ N) :
    rootPoly A n ∣ ∏ k ∈ Finset.Icc 1 N, (Polynomial.X - Polynomial.C (loopEigen A k)) := by
  induction n using Nat.twoStepInduction generalizing N with
  | zero => exact one_dvd _
  | one => exact Finset.dvd_prod_of_mem _ (by simp [h])
  | more n ih _ =>
    rw [rootPoly, ← Finset.mul_prod_erase _ _ (show n + 2 ∈ Finset.Icc 1 N by simp [h])]
    refine mul_dvd_mul_left _ ((ih (le_refl n)).trans (Finset.prod_dvd_prod_of_subset _ _ _ ?_))
    intro k hk
    simp only [Finset.mem_Icc] at hk
    simp only [Finset.mem_erase, Finset.mem_Icc]
    exact ⟨by omega, hk.1, by omega⟩

end Roots

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] (o : ManifoldOrientation I M) {R : Type*} [CommRing R]
  (A : Rˣ)

/-- The polynomial in loops round the row reduces to the combination of split tangles: in every
box, whatever the rest of the link is, whenever links hold the row with each number of loops up
to the degree, links hold the tangles and the two combinations agree in the skein module. -/
def Reduces {n : ℕ} (x : Fin n → ℝ) (q : Polynomial R) {ι : Type} [Fintype ι] (coef : ι → R)
    (T : ι → SplitTangle x) : Prop :=
  ∀ (φ : Space → M), IsPositiveEmbedding o φ →
    ∀ (C : Set (TangentBundle I M)) (L : ℕ → FramedLink I M) (τ : ℕ → Finset ℝ),
    (∀ j ≤ q.natDegree, (τ j).card = j ∧ (∀ t ∈ τ j, |t| < 3 / 4) ∧
      HoldsInBox φ C (loopedRow x (τ j)) (L j)) →
    ∃ L' : ι → FramedLink I M, (∀ i, HoldsInBox φ C (T i).framedPoints (L' i)) ∧
      ∑ j ∈ Finset.range (q.natDegree + 1), q.coeff j • SkeinModule.mk o R A (L j) =
        ∑ i, coef i • SkeinModule.mk o R A (L' i)

end Canon.Skein.Encircling

end
