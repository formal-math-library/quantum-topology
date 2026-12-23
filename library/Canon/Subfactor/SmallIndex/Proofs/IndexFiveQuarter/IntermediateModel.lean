import Canon.Lemmas.Subfactor.Intermediate.Tower
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.TensorModel

/-!
# An inclusion with an intermediate factor is not Temperley–Lieb–Jones

Let `N ⊆ P ⊆ M` be factors of type II₁ with both indices finite and above one. The projection onto
`P` lies in the relative commutant of `N` two steps up, absorbs the Jones projection and has trace
`[M : P]⁻¹`, strictly between those of the Jones projection and of the identity, so `N ⊆ M` is not
Temperley–Lieb–Jones.

## Main result

* `FarTopology.Subfactor.not_isTemperleyLiebJones_of_intermediate`
-/

open Subfactor SmallIndexSubfactors
open VonNeumannAlgebra (jonesIndex)

universe u

namespace FarTopology.Subfactor

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N P M : VonNeumannAlgebra H}

/-- **A proper intermediate factor excludes Temperley–Lieb–Jones.** -/
theorem not_isTemperleyLiebJones_of_intermediate (hN : N.IsIIOneFactor) (hP : P.IsIIOneFactor)
    (hM : M.IsIIOneFactor) (hNP : N ≤ P) (hPM : P ≤ M) {r s : ℝ} (hr : 1 < r) (hs : 1 < s)
    (hPN : jonesIndex N P = ENNReal.ofReal r) (hMP : jonesIndex P M = ENNReal.ofReal s) :
    ¬ IsTemperleyLiebJones N M := by
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := by linarith
  rw [← Real.sq_sqrt hr0.le] at hPN
  rw [← Real.sq_sqrt hs0.le] at hMP
  obtain ⟨B, _, _, _, _, T, e, tr, Q, f, hJ, hI⟩ := Intermediate.exists_tower hN hP hM hNP hPM
    (Real.sqrt_pos.2 hs0) (Real.sqrt_pos.2 hr0) hPN hMP
  obtain ⟨ρ, hseq, hρ⟩ := Intermediate.exists_isSequence_of_isIntermediateTower hP
    (Real.sqrt_pos.2 hs0) (Real.sqrt_pos.2 hr0) hPN hMP hJ hI
  obtain ⟨n, a, b, hb, hab⟩ := (hseq.intermediate 0).exists_basis
  have hρ0 : ρ 0 = ((s⁻¹ : ℝ) : ℂ) := by
    rw [hρ 0, if_pos (by decide : Even 0), Real.sq_sqrt hs0.le]
  have htf : tr (f 1) = ((s⁻¹ : ℝ) : ℂ) := by
    have h := (hseq.projection 0).tr_mul hJ.isAlgebraic hb hab (one_mem (T 1))
    rwa [one_mul, hJ.isAlgebraic.tr_one, mul_one, hρ0] at h
  refine not_isTemperleyLiebJones_of_projection hJ
    (Intermediate.e_f_mem_relativeCommutant hJ.isAlgebraic hseq le_rfl).2
    ((hseq.projection 0).isStarProjection hJ.isAlgebraic hb).isIdempotentElem.eq
    ((hseq.projection 0).mul_e hJ.isAlgebraic hb) (fun h => ?_) (fun h => ?_)
  · rw [h, Intermediate.tr_e_one_eq hP hNP hPM hPN hMP hJ, mul_pow, Real.sq_sqrt hr0.le,
      Real.sq_sqrt hs0.le, Complex.ofReal_inj, inv_inj] at htf
    nlinarith
  · rw [h, hJ.isAlgebraic.tr_one, ← Complex.ofReal_one, Complex.ofReal_inj] at htf
    exact (inv_lt_one_of_one_lt₀ hs).ne' htf

end FarTopology.Subfactor
