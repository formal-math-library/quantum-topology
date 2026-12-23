import Canon.VolumeConjecture.Modularity.Proofs.Effective.LatticeHypotheses
import Canon.VolumeConjecture.Modularity.Proofs.Effective.TwistPrefactor

/-!
# Single summands away from the ends of the range

Where all arguments keep away from `0` and `1` a summand of the sum, or of the twist at the
deformation `ξ + i η`, is the prefactor times the exponential of the exponent at its point.  So
its modulus is the prefactor times `exp (N realValue)` up to the tilt of the phase and the constant
`tiltSlack`, which do not grow with the level, unlike the costs of the general bounds of single
summands.

## Main results

* `VolumeConjecture.ModularityAux.norm_summandAt_root_le_of_argBounds`: the sum.
* `VolumeConjecture.ModularityAux.norm_twistSummand_le_of_argBounds`: the twist.
* `VolumeConjecture.ModularityAux.fract_twist_eq_self`: the point of the twist needs no reduction.
-/

noncomputable section

open Complex Set Canon Canon.QuantumDilog
open VolumeConjecture.Expansion
open scoped Real

namespace VolumeConjecture.ModularityAux

variable {n : ℕ} {D : DilogData n} {N₀ N : ℕ} {Y L : Fin D.numTerms → ℝ}

/-- The real part of the exponent over a real point, displaced by `i δ / N`, is at most `N` times
the real value there plus the tilt and the constant. -/
theorem re_exponent_le_realValue (h32 : 32 ≤ N₀) (hN : N₀ ≤ N) (hL : ∀ j, Real.log 2 ≤ L j)
    {x δ : Fin n → ℝ} (hx : D.HasArgBounds N L x)
    (hδ : ∀ j, |(D.term j).dir fun i => δ i / N| ≤ Y j) :
    (D.exponent N (complexPoint x fun i => δ i / N)).re ≤
      N * D.realValue x + D.tilt x 0 δ + D.tiltSlack N₀ Y L δ := by
  have h := DilogData.re_exponent_le_add_tilt (y := 0) (δ := δ) h32 hN hL hx
    (by simpa using hδ)
  simpa only [Pi.zero_apply, zero_add, D.re_potential_real fun j => (hx.2 j).1] using h

/-- **A summand whose centre has all arguments away from the ends.** -/
theorem norm_summandAt_root_le_of_argBounds (hD : HasRootPhase D) (h32 : 32 ≤ N₀) (hN : N₀ ≤ N)
    (hL : ∀ j, Real.log 2 ≤ L j) {k : Fin n → ℤ} (hk : k ∈ D.indices N)
    (hx : D.HasArgBounds N L (cellCenter N k)) (h0 : ∀ j, 0 ≤ Y j) :
    ‖summandAt D N k (root N)‖ ≤ ‖D.prefactor N‖ *
      Real.exp (N * D.realValue (cellCenter N k) + D.tiltSlack N₀ Y L 0) := by
  have hN0 : N ≠ 0 := by omega
  have h := re_exponent_le_realValue (δ := 0) h32 hN hL hx
    fun j => by simpa [DilogTerm.dir] using h0 j
  simp only [Pi.zero_apply, zero_div, DilogData.tilt, mul_zero, Finset.sum_const_zero,
    add_zero] at h
  rw [summandAt_root D hD hN0, D.summand_eq_of_index hN0 (Finset.mem_filter.1 hk).2, norm_mul,
    Complex.norm_exp]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h) (norm_nonneg _)

/-- **A summand of the twist whose point has all arguments away from the ends.** -/
theorem norm_twistSummand_le_of_argBounds (hD : HasRootPhase D) {c : ℕ} (h32 : 32 ≤ N₀)
    (hc : N₀ ≤ c) (hL : ∀ j, Real.log 2 ≤ L j) {ξ η : Fin n → ℝ}
    (hξ : ∀ j, (D.term j).realArg ξ ∈ Set.Ioo (0 : ℝ) 1) {σ : Fin n → ℤ}
    (hx : D.HasArgBounds c L fun i => ((σ i : ℝ) + 1 / 2 + ξ i) / c)
    (hrange : ∀ j, (D.term j).realArg (fun i => ((σ i : ℝ) + 1 / 2 + ξ i) / c) +
      (D.term j).shift.re / c ∈ Icc (1 / (2 * (c : ℝ))) (1 - 1 / (2 * (c : ℝ))))
    (hη : ∀ j, |(D.term j).dir fun i => η i / c| ≤ Y j) :
    ‖twistSummand D (root c) (fun i => exp (2 * π * I * complexPoint ξ η i / c)) σ‖ ≤
      ‖D.twistPrefactor c (complexPoint ξ η)‖ *
        Real.exp (c * D.realValue (fun i => ((σ i : ℝ) + 1 / 2 + ξ i) / c) +
          (D.tilt (fun i => ((σ i : ℝ) + 1 / 2 + ξ i) / c) 0 η + D.tiltSlack N₀ Y L η)) := by
  have hc0 : 0 < c := by omega
  have hre : ∀ i, (complexPoint ξ η i).re = ξ i := fun i => by simp
  have he : (fun i => complexPoint (cellCenter c σ) 0 i + complexPoint ξ η i / c) =
      complexPoint (fun i => ((σ i : ℝ) + 1 / 2 + ξ i) / c) fun i => η i / c := by
    funext i
    simp only [complexPoint_apply, cellCenter, Pi.zero_apply, ofReal_zero, zero_mul, add_zero]
    push_cast
    field_simp
    ring
  rw [twistSummand_eq hD hc0
    (fun j => by rw [DilogTerm.arg_complexPoint]; simpa using hξ j)
    (fun j => by simp only [hre]; exact hrange j), he, norm_mul, Complex.norm_exp]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  rw [← add_assoc]
  exact re_exponent_le_realValue h32 hc hL hx hη

/-- A point of the twist whose reduced coordinates are at least `1 / c` needs no reduction. -/
theorem fract_twist_eq_self {c : ℕ} (hc : 0 < c) {ξ : Fin n → ℝ} (hξ : ξ ∈ Icc 0 1)
    {σ : Fin n → ℤ} (hσ : σ ∈ Fintype.piFinset fun _ : Fin n => Finset.Ico (0 : ℤ) c)
    (h : ∀ i, 1 / (c : ℝ) ≤ Int.fract (((σ i : ℝ) + 1 / 2 + ξ i) / c)) :
    (fun i => Int.fract (((σ i : ℝ) + 1 / 2 + ξ i) / c)) =
      fun i => ((σ i : ℝ) + 1 / 2 + ξ i) / c := by
  funext i
  have hc' : (0 : ℝ) < c := Nat.cast_pos.2 hc
  obtain ⟨h0, h1⟩ := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hσ i)
  have h0' : (0 : ℝ) ≤ σ i := by exact_mod_cast h0
  have h1' : (σ i : ℝ) + 1 ≤ c := by exact_mod_cast h1
  have hi0 : (0 : ℝ) ≤ ξ i := hξ.1 i
  have hi1 : ξ i ≤ 1 := hξ.2 i
  have hp : ((σ i : ℝ) + 1 / 2 + ξ i) / c < 1 := by
    by_contra hge
    rw [not_lt] at hge
    have hlt : ((σ i : ℝ) + 1 / 2 + ξ i) / c - 1 < 1 / c := by
      rw [div_sub_one hc'.ne']
      exact div_lt_div_of_pos_right (by linarith) hc'
    rcases lt_or_ge (((σ i : ℝ) + 1 / 2 + ξ i) / c - 1) 1 with hsmall | hbig
    · have e : Int.fract (((σ i : ℝ) + 1 / 2 + ξ i) / c) =
          ((σ i : ℝ) + 1 / 2 + ξ i) / c - 1 :=
        Int.fract_eq_iff.2 ⟨sub_nonneg.2 hge, hsmall, 1, by simp⟩
      linarith [h i]
    · have : (1 : ℝ) / c ≤ 1 := (div_le_one hc').2 (by exact_mod_cast hc)
      linarith
  exact Int.fract_eq_self.2 ⟨div_nonneg (by linarith) hc'.le, hp⟩

end VolumeConjecture.ModularityAux

end
