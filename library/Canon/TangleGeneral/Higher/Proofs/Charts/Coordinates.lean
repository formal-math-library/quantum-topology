import Canon.TangleGeneral.Higher.Proofs.Charts.Data

/-!
# The coordinates along a frame chart

The coordinates of the vectors of a frame chart are smooth at its centre, and their differential
there is the frame.

## Main results

* `TangleGeneral.Higher.contDiffAt_coordVector`: smoothness.
* `TangleGeneral.Higher.hasFDerivAt_coordVector`: the differential.
-/

open Set Filter Canon.Bordism HigherBord HigherTangle CobordismGeneral
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- The first coordinates are the positions. -/
theorem coordVector_castAdd (q : Canon.Bordism.Ambient (n + 1)) (j : Fin k) :
    coordVector (k := k) q (Fin.castAdd (n + 1) j) = q.1 j := by
  obtain ⟨p, rfl⟩ := (prependTimesEquiv k (n + 1)).surjective q
  simp [coordVector, prependTimesEquiv_fst]

/-- The last coordinates are the times. -/
theorem coordVector_natAdd (q : Canon.Bordism.Ambient (n + 1)) (i : Fin (n + 1)) :
    coordVector (k := k) q (Fin.natAdd k i) = q.2 i := by
  obtain ⟨p, rfl⟩ := (prependTimesEquiv k (n + 1)).surjective q
  rw [coordVector, ContinuousLinearEquiv.symm_apply_apply]
  rfl

variable {S : Set (Canon.Bordism.Ambient (n + 1))} {x : Canon.Bordism.Ambient (n + 1)}
  {f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)}
  {c : (Fin (n + 1) → ℝ) → Canon.Bordism.Ambient (n + 1)}

/-- The coordinates of a chart are smooth at its centre. -/
theorem contDiffAt_coordVector (hc : IsFrameChart S x f c) :
    ContDiffAt ℝ ∞ (fun ξ ↦ coordVector (k := k) (c ξ)) 0 := by
  refine contDiffAt_pi.2 fun i ↦ ?_
  induction i using Fin.addCases with
  | left j => simpa [coordVector_castAdd] using hc.contDiffAt_fst j
  | right j => simpa [coordVector_natAdd] using contDiffAt_pi.1 hc.contDiffAt_snd j

/-- Their differential is the frame. -/
theorem hasFDerivAt_coordVector (hc : IsFrameChart S x f c) :
    HasFDerivAt (fun ξ ↦ coordVector (k := k) (c ξ))
      (∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) i).smulRight
        (coordVector (k := k) (f i))) 0 := by
  refine ((contDiffAt_coordVector hc).differentiableAt (by simp)).hasFDerivAt.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun u ↦ funext fun r ↦ ?_
  have hd : ∀ r, DifferentiableAt ℝ (fun ξ ↦ coordVector (k := k) (c ξ) r) 0 :=
    differentiableAt_pi.1 ((contDiffAt_coordVector hc).differentiableAt (by simp))
  rw [fderiv_pi hd, ContinuousLinearMap.pi_apply]
  induction r using Fin.addCases with
  | left j =>
    simp [coordVector_castAdd, hc.fderiv_fst]
  | right j =>
    have hs := congrFun (hc.fderiv_snd u) j
    rw [fderiv_pi (differentiableAt_pi.1 (hc.contDiffAt_snd.differentiableAt (by simp))),
      ContinuousLinearMap.pi_apply] at hs
    simp [coordVector_natAdd, hs, Finset.sum_apply]

end TangleGeneral.Higher
