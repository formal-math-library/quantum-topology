import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CombVectors
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CurveSectors

/-!
# The twists of the petals on the vectors of combs

The twist polynomial of the curve across a hole right of the first multiplies the vector of a comb
well inside by the twist of the colour of that petal.

## Main results

* `Canon.BHMVPlanar.aeval_twistPolynomial_combVector`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

open StandardSurface
open StrandShift (IsInterior CombIndex combVector petalColours)
open Skein.Encircling (loopEigen)
open Skein.Slide (twistValue)

variable {g j r : ℕ} {A : ℂˣ} {δ : ℂ}
  {M : (TL.stableStrands δ).PetalModel j g (bhmvStateSpace ℂ A [g + 1])}

/-- The curve across hole `k + 1` sees the colour of petal `k` in the vector of a comb. -/
theorem apply_arcCurve_combVector (hδ : δ = -qInt (A ^ 2) 2) (hδ0 : δ ≠ 0)
    (hM : M.v = sliceVector A hδ0 j) (hr : 3 ≤ r) (hA : IsPrimitiveRoot A (4 * r)) (hg : 2 ≤ g)
    (hj : Even j) (k : Fin g) {w : ℕ} {σ : CombIndex g → ℤ} (hσ : IsInterior j r w σ)
    (l : Fin (j + 1)) :
    bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar (g + 1))
        (SkeinAlgebra.mk _ ℂ A
          (arcCurve (g + 1) true (show (k : ℕ) + 1 < g + 1 by omega)).flatLift)
        (combVector M A σ l) =
      loopEigen A (petalColours σ k) • combVector M A σ l := by
  rw [combVector, hM, sliceVector_comb_eq_petalPathVector hδ hδ0 hA hg hj hσ,
    apply_arcCurve_petalPathVector hr hA
      (hδ.trans (by simp [qInt, qNat, Finset.sum_range_succ, inv_pow])) hδ0]
  rfl

/-- **The twist of a petal on combs.** At a point well inside, the twist polynomial of the curve
across hole `k + 1` multiplies the vector of a comb by the twist of the colour of petal `k`. -/
theorem aeval_twistPolynomial_combVector (hδ : δ = -qInt (A ^ 2) 2) (hδ0 : δ ≠ 0)
    (hM : M.v = sliceVector A hδ0 j) (hr : 3 ≤ r) (hA : IsPrimitiveRoot A (4 * r)) (hg : 2 ≤ g)
    (hj : Even j) (k : Fin g) {w : ℕ} {σ : CombIndex g → ℤ} (hσ : IsInterior j r w σ)
    (l : Fin (j + 1)) :
    Polynomial.aeval (bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar (g + 1))
        (SkeinAlgebra.mk _ ℂ A
          (arcCurve (g + 1) true (show (k : ℕ) + 1 < g + 1 by omega)).flatLift))
        (Skein.twistPolynomial A r) (combVector M A σ l) =
      ((-1 : ℂ) ^ σ (.inl k) * (A : ℂ) ^ (σ (.inl k) ^ 2 + 2 * σ (.inl k))) •
        combVector M A σ l := by
  obtain ⟨h₁, h₂⟩ := hσ.1 k
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ σ (.inl k) by omega)
  have hv := apply_arcCurve_combVector hδ hδ0 hM hr hA hg hj k hσ l
  rw [show petalColours σ k = a by simp [petalColours, ha]] at hv
  rw [Module.End.aeval_apply_of_mem_apply_eq_smul hv,
    Skein.eval_twistPolynomial hA (show a < r - 1 by omega), ha, twistValue]
  norm_cast

end Canon.BHMVPlanar

end
