import Canon.TangleGeneral.Higher.Proofs.Pairs.RegularMembers
import Canon.TangleGeneral.Values.Proofs.ForcedUnits.AlignedMirrored

/-!
# The regular boxes of the mirrored configuration

Read backwards along the axis a face of the mirrored configuration is one of the configuration of
a pair, and the cubic of the second chirality becomes the first.  So over a box whose reflection
is regular the member of a birth has no horizontal point.

## Main results

* `TangleGeneral.Higher.slope_ne_zero_of_mirroredRegularBox`: **over the regular boxes of the
  mirrored configuration there is no horizontal point.**
-/

open CategoryTheory Opposite Set HigherBord HigherTangle
open CobordismGeneral.Generation (cubePairIndex IsRegularBoxFace lastFace)
open CobordismGeneral.Values (revMap)
open TangleGeneral.Generation (faceIntervals mirrorGrid spannedFace axisIndex chirality)

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ} {M : Member k (n + 1) l} {p : Fin (n + 2)}
  {K : Fin (k + n + 2) → SimplexCategory} (hp : M.IsAligned p) (hf : M.IsFlat p)

include hp hf

/-- Over a box whose reflection is regular the mirrored cubic has no critical point. -/
theorem slope_ne_zero_of_mirroredRegularBox
    (hheight : M.height = birthHeight p (pairAxisProfile false fun _ ↦ 0))
    (g : K ⟶ cubePairIndex (k + n))
    (hg : IsRegularBoxFace (Values.reflectFace 0 (lastFace (k + n) (spannedFace g))))
    {τ : Fin (n + 2) → ℝ} {s : ExtSimplex l}
    (hbox : (M.sheet.path (τ, s.1), s) ∈ boxFamily (faceIntervals (mirrorGrid (k + n)) g l)) :
    M.slope (τ, s.1) ≠ 0 := fun hs ↦ by
  obtain ⟨-, hd, hgr⟩ := M.graphInBox_of_slope_eq_zero
    (contDiff_pairAxisProfile false contDiff_const) hp hf hheight hbox hs
  simp only [pairAxisProfile, chirality, Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hd hgr
  refine Generation.deriv_ne_zero_of_regularBox (revMap (axisIndex (k + n)) g) ?_ s
    (Generation.graphInBox_mirrorGrid g s hgr) ?_
  · rw [Values.lastFace_spannedFace_revMap]
    exact hg
  · rwa [deriv_comp_neg (f := CobordismLow.Sites.pairProfile 0), neg_eq_zero] at hd

end TangleGeneral.Higher

end
