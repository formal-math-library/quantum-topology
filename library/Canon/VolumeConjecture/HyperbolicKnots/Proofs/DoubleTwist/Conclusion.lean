import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.SaddleHeights
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.SaddleValue
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.SimplexConclusion
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.SimplexGrowth
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.Volume

/-!
# Kashaev's volume conjecture for double twist knots with two long bands

The invariants of a double twist knot grow like the contribution of a saddle above the simplex of
its lattice points, and the value at the saddle is the volume.

The theorem is due to Jun Murakami, *Complexified tetrahedrons, fundamental groups, and volume
conjecture for double twist knots* (arXiv 2501.00225).

## Main results

* `KashaevVolumeConjecture.DoubleTwist.IsCritical.eventually_tendsto`: the growth of the sum.
* `KashaevVolumeConjecture.DoubleTwist.kashaevConjectureFor_of_two_mul`: two long bands, the second
  of them with an even number of half twists.
-/

noncomputable section

open Complex Finset Filter Topology
open VolumeConjecture.Expansion
open scoped Manifold Real

namespace KashaevVolumeConjecture.DoubleTwist

open LatticeSaddle TwistKnots

variable {k l : ℤ} {w₁ w₂ : ℂ} {K : SphereKnot}

/-- The value of the potential at the saddle of two octahedra. -/
def saddleExponent (k l : ℤ) (w₁ w₂ : ℂ) : ℂ :=
  simplexPotential k l (simplexPoint w₁ w₂) -
    2 * π * I * (simplexPoint w₁ w₂ 0 + simplexPoint w₁ w₂ 1)

/-- The colours of the saddle lie below the real axis. -/
theorem IsCritical.im_simplexPoint_neg (hw : IsCritical k l 1 1 w₁ w₂) :
    (simplexPoint w₁ w₂ 0).im < 0 ∧ (simplexPoint w₁ w₂ 1).im < 0 := by
  constructor
  · have := hw.im_add_neg
    simp [simplexPoint] at this ⊢
    linarith
  · have e : simplexPoint w₁ w₂ 1 = ((1 / 2 : ℝ) : ℂ) -
        ((1 / (2 * π) : ℝ) : ℂ) * (I * (innerSlope w₂ - innerSlope w₁)) := by
      simp only [simplexPoint, Matrix.cons_val]
      push_cast
      field_simp
      linear_combination (innerSlope w₂ - innerSlope w₁) * I_mul_I
    rw [e, sub_im, ofReal_im, im_ofReal_mul, I_mul_im, sub_re, zero_sub, neg_neg_iff_pos]
    exact mul_pos (by positivity) (sub_pos.2 hw.re_innerSlope_lt)

/-- **The growth of the sum** over the cells inside the simplex. -/
theorem IsCritical.eventually_tendsto (hw : IsCritical k l 1 1 w₁ w₂)
    (hv : π * (3 / 4) ≤ shapeValue w₁ + shapeValue w₂)
    (hy : ∑ i, (corner (simplexPoint w₁ w₂) i).im ^ 2 ≤ 1 / 50) :
    ∀ᶠ η in 𝓝[>] 0, ∃ C ≠ 0, Tendsto (fun N : ℕ => ((√N ^ 3 : ℝ) : ℂ) *
        (∑ κ ∈ innerCells N η, mixedDeriv (simplexTerm N k l) (complexPoint (cellCenter N κ) 0)) /
        (N ^ 5 * cexp (N * saddleExponent k l w₁ w₂))) atTop (𝓝 C) := by
  obtain ⟨c, hc⟩ := hw.exists_isSaddleAbove hv hy
  have hpt : complexPoint (fun i => (simplexPoint w₁ w₂ i).re)
      (fun i => (simplexPoint w₁ w₂ i).im) = simplexPoint w₁ w₂ := funext fun i => re_add_im _
  obtain ⟨h0, h1⟩ := hw.im_simplexPoint_neg
  filter_upwards [hc, eventually_mem_innerCells, self_mem_nhdsWithin] with η h hS hη
  have ht := tendsto_sum_simplexTerm (S := fun N => innerCells N η) hη h h0 h1 ?_ ?_
  · rwa [hpt] at ht
  · rw [hpt]
    refine pos_of_mul_pos_right (a := π) ?_ Real.pi_pos.le
    rw [hw.re_simplexPotential]
    exact lt_of_lt_of_le (by positivity) hv
  · filter_upwards [hS] with N hN κ
    classical
    exact ⟨fun h => (mem_filter.1 h).2, hN κ⟩

/-- **Two long bands**, the second of them with an even number of half twists. -/
theorem kashaevConjectureFor_of_two_mul {n : ℤ}
    (hkn : |k| = 3 ∧ 6 ≤ |2 * n| ∨ 4 ≤ |k| ∧ 4 ≤ |2 * n|) (h : Knot.IsDoubleTwist k (2 * n) K)
    (hK : K.IsHyperbolic) : ColoredJones.KashaevConjectureFor K := by
  obtain ⟨w₁, w₂, hw, hv⟩ := exists_saddle_of_abs hkn
  have hn : 2 ≤ |n| := by
    rw [abs_mul, abs_two] at hkn
    omega
  have hy := hw.sum_sq_im_corner_le (by
    norm_cast
    omega)
  have hval := hw.re_simplexPotential
  refine kashaevConjectureFor_of_eventually_tendsto (V := saddleExponent k (2 * n) w₁ w₂)
    (abs_pos.1 (by omega)) (abs_pos.1 (by omega)) h ?_ (hw.eventually_tendsto hv hy) ?_
  · rw [div_lt_iff₀' Real.pi_pos, saddleExponent, hval]
    linarith [Hyperbolic.three_mul_lobachevsky_pi_div_three_bounds.2, Real.pi_gt_d2]
  · rw [hw.toReal_volume_eq hv (by omega) hn h hK, ← hval, saddleExponent]
    ring

end KashaevVolumeConjecture.DoubleTwist

end
