import Canon.Other.Proofs.Lemmas.QuantumInvariant.SeifertLatticeSum.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# The Weyl denominator near a stratum

For a labelling `b` of the coordinates let `V` be the points whose coordinates differ by less than
one inside a block and by no integer across blocks. On `V` the inverse of the product of sines is
a smooth function times the inverse of the product of the differences inside the blocks.

## Main definitions

* `Canon.blockDifference`, `Canon.blockNeighbourhood`, `Canon.sineFactor`

## Main results

* `Canon.inv_weylSine_pow`, `Canon.contDiff_mul_sineFactor`
-/

noncomputable section

open scoped ContDiff Topology

namespace Canon

variable {n : ℕ}

theorem analyticAt_sinc (x : ℝ) : AnalyticAt ℝ Real.sinc x := by
  rcases eq_or_ne x 0 with rfl | hx
  · obtain ⟨p, hp⟩ := Real.analyticAt_sin (x := (0 : ℝ))
    rw [Real.sinc_eq_dslope]
    exact ⟨_, hp.has_fpower_series_dslope_fslope⟩
  · refine (Real.analyticAt_sin.div analyticAt_id hx).congr ?_
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    simp [Real.sinc_of_ne_zero hy]

theorem sinc_ne_zero {x : ℝ} (hx : |x| < Real.pi) : Real.sinc x ≠ 0 := by
  rcases eq_or_ne x 0 with rfl | h
  · simp
  rw [Real.sinc_of_ne_zero h]
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hx
  exact div_ne_zero (Real.sin_eq_zero_iff_of_lt_of_lt h₁ h₂ |>.not.2 h) h

/-- The pairs `i < j`. -/
def orderedPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2

/-- The product of `tᵢ - tⱼ` over `i < j` in one block. -/
def blockDifference (b : Fin n → Fin n) (t : Fin n → ℝ) : ℂ :=
  ∏ p ∈ (orderedPairs n).filter (fun p => b p.1 = b p.2), ((t p.1 - t p.2 : ℝ) : ℂ)

/-- The points whose coordinates differ by less than one inside a block and by no integer across
blocks. -/
def blockNeighbourhood (b : Fin n → Fin n) : Set (Fin n → ℝ) :=
  {t | ∀ p ∈ orderedPairs n, (b p.1 = b p.2 → |t p.1 - t p.2| < 1) ∧
    (b p.1 ≠ b p.2 → Real.sin (Real.pi * (t p.1 - t p.2)) ≠ 0)}

/-- The product of the inverses of the factors of the sines that do not vanish near the stratum. -/
def sineFactor (b : Fin n → Fin n) (t : Fin n → ℝ) : ℂ :=
  ∏ p ∈ orderedPairs n, (((if b p.1 = b p.2 then 2 * Real.pi * Real.sinc (Real.pi * (t p.1 - t p.2))
    else 2 * Real.sin (Real.pi * (t p.1 - t p.2)))⁻¹ : ℝ) : ℂ)

theorem isOpen_blockNeighbourhood (b : Fin n → Fin n) : IsOpen (blockNeighbourhood b) := by
  have hd : ∀ p : Fin n × Fin n, Continuous fun t : Fin n → ℝ => t p.1 - t p.2 := fun p =>
    (continuous_apply _).sub (continuous_apply _)
  simp only [blockNeighbourhood, Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun p => isOpen_iInter_of_finite fun _ => ?_
  by_cases h : b p.1 = b p.2
  · simpa [h] using isOpen_lt (hd p).abs continuous_const
  · simpa [h] using isOpen_ne_fun (Real.continuous_sin.comp (continuous_const.mul (hd p)))
      continuous_const

/-- The inverse power of the product of sines, split at the stratum; valid at every point. -/
theorem inv_weylSine_pow (b : Fin n → Fin n) (t : Fin n → ℝ) (m : ℕ) :
    (weylSine t ^ m)⁻¹ = sineFactor b t ^ m * (blockDifference b t ^ m)⁻¹ := by
  have e : weylSine t = blockDifference b t * (sineFactor b t)⁻¹ := by
    rw [blockDifference, Finset.prod_filter, sineFactor, ← Finset.prod_inv_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    split_ifs <;> simp only [one_mul, Complex.ofReal_inv, inv_inv]
    rcases eq_or_ne (t p.1 - t p.2) 0 with h0 | h0
    · simp [h0]
    · rw [← Complex.ofReal_mul, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero h0)]
      congr 1
      field_simp
  rw [e, mul_pow, mul_inv, inv_pow, inv_inv, mul_comm]

/-- A smooth function supported in the neighbourhood times the smooth factor is smooth. -/
theorem contDiff_mul_sineFactor {b : Fin n → Fin n} {f : (Fin n → ℝ) → ℂ} (hf : ContDiff ℝ ∞ f)
    (hsupp : tsupport f ⊆ blockNeighbourhood b) (m : ℕ) :
    ContDiff ℝ ∞ fun t => f t * sineFactor b t ^ m := by
  have hd : ∀ p : Fin n × Fin n, ContDiff ℝ ∞ fun t : Fin n → ℝ => Real.pi * (t p.1 - t p.2) :=
    fun p => contDiff_const.mul ((contDiff_apply ℝ ℝ p.1).sub (contDiff_apply ℝ ℝ p.2))
  have hon : ContDiffOn ℝ ∞ (fun t => f t * sineFactor b t ^ m) (blockNeighbourhood b) := by
    refine hf.contDiffOn.mul (ContDiffOn.pow (contDiffOn_prod fun p hp => ?_) m)
    refine Complex.ofRealCLM.contDiff.comp_contDiffOn ?_
    by_cases h : b p.1 = b p.2
    · simp only [if_pos h]
      refine ((contDiff_const.mul
        ((contDiff_iff_contDiffAt.2 fun x => (analyticAt_sinc x).contDiffAt).comp
          (hd p))).contDiffOn).inv fun t ht => ?_
      refine mul_ne_zero Real.two_pi_pos.ne' (sinc_ne_zero ?_)
      show |Real.pi * (t p.1 - t p.2)| < Real.pi
      rw [abs_mul, abs_of_pos Real.pi_pos]
      exact mul_lt_of_lt_one_right Real.pi_pos ((ht p hp).1 h)
    · simp only [if_neg h]
      exact (contDiff_const.mul (Real.contDiff_sin.comp (hd p))).contDiffOn.inv fun t ht =>
        mul_ne_zero two_ne_zero ((ht p hp).2 h)
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t ∈ tsupport f
  · exact hon.contDiffAt ((isOpen_blockNeighbourhood b).mem_nhds (hsupp ht))
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds ht] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]

end Canon

end
