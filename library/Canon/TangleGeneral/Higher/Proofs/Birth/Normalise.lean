import Canon.TangleGeneral.Higher.Proofs.Birth.StraightMember
import Canon.TangleGeneral.Higher.Proofs.Birth.ZoomMove

/-!
# The numbers which normalise straight members of births

A straight member whose profile is a cubic with inflection `x₀`, the value `e₀` and the slope
`-(3 / 2) r²` there is normalised by the zoom which shifts the positions to the point of the axis
over the inflection and rescales them by `r`, and the last time by `r³` about `e₀`: the cubic is
then the standard profile.

## Main definitions

* `TangleGeneral.Higher.inflectionRadius c`: the radius of the cubic with the slope `c`.
* `TangleGeneral.Higher.normalShift`, `normalSize`: the numbers of the zoom.

## Main results

* `TangleGeneral.Higher.inflectionCubic_normal`: the standard profile.
* `TangleGeneral.Higher.normal_of_standard`: the standard numbers give the identity.
-/

open Set HigherBord
open CobordismLow.Sites (pairProfile)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

/-- The radius of the cubic with the slope `c` at its inflection. -/
def inflectionRadius (c : ℝ) : ℝ :=
  √(-(2 * c / 3))

/-- With a negative slope it is positive. -/
theorem inflectionRadius_pos {c : ℝ} (hc : c < 0) : 0 < inflectionRadius c :=
  Real.sqrt_pos.2 (by linarith)

/-- The slope of the cubic from its radius. -/
theorem eq_of_inflectionRadius {c : ℝ} (hc : c < 0) :
    c = -(3 / 2) * inflectionRadius c ^ 2 := by
  rw [inflectionRadius, Real.sq_sqrt (by linarith)]
  ring

/-- It depends smoothly on negative slopes. -/
theorem contDiffAt_inflectionRadius {c : ℝ} (hc : c < 0) : ContDiffAt ℝ ∞ inflectionRadius c :=
  ContDiffAt.sqrt (by fun_prop) (by linarith)

/-- **The cubic is the standard profile, moved and rescaled.** -/
theorem inflectionCubic_normal (x₀ e₀ r X : ℝ) :
    inflectionCubic x₀ e₀ (-(3 / 2) * r ^ 2) (x₀ + r * X) = e₀ + r ^ 3 * pairProfile 0 X := by
  simp only [inflectionCubic, pairProfile]
  ring

variable {k n l : ℕ} (c e : (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ)
  (x₀ e₀ r : (Fin (l + 1) → ℝ) → ℝ)

/-- The shifts: to the point of the axis over the inflection and to the value there. -/
def normalShift (w : Fin (l + 1) → ℝ) : Fin (k + (n + 1)) → ℝ :=
  Fin.snoc (c w + x₀ w • e w) (e₀ w)

/-- The sizes: the radius along the positions and its cube along the last time. -/
def normalSize (k n : ℕ) (r : (Fin (l + 1) → ℝ) → ℝ) (w : Fin (l + 1) → ℝ) :
    Fin (k + (n + 1)) → ℝ :=
  Fin.snoc (fun _ : Fin (k + n) ↦ r w) (r w ^ 3)

variable {c e x₀ e₀ r}

/-- The shifts are smooth. -/
theorem contDiff_normalShift (hc : ContDiff ℝ ∞ c) (he : ContDiff ℝ ∞ e)
    (hx : ContDiff ℝ ∞ x₀) (he₀ : ContDiff ℝ ∞ e₀) :
    ContDiff ℝ ∞ (normalShift c e x₀ e₀) := by
  refine contDiff_pi.2 fun i ↦ ?_
  cases i using Fin.lastCases with
  | last => simpa [normalShift] using he₀
  | cast i =>
    simpa [normalShift] using
      (contDiff_pi.1 hc i).add (hx.mul (contDiff_pi.1 he i))

/-- The sizes are smooth. -/
theorem contDiff_normalSize (hr : ContDiff ℝ ∞ r) : ContDiff ℝ ∞ (normalSize k n r) := by
  refine contDiff_pi.2 fun i ↦ ?_
  cases i using Fin.lastCases with
  | last => simpa [normalSize] using hr.pow 3
  | cast i => simpa [normalSize] using hr

/-- They are positive. -/
theorem normalSize_pos (hr : ∀ w, 0 < r w) (w : Fin (l + 1) → ℝ) (i : Fin (k + (n + 1))) :
    0 < normalSize k n r w i := by
  cases i using Fin.lastCases with
  | last => simpa [normalSize] using pow_pos (hr w) 3
  | cast i => simpa [normalSize] using hr w

/-- With the standard numbers nothing is shifted or rescaled. -/
theorem normal_of_standard {w : Fin (l + 1) → ℝ} (hc : c w = 0) (hx : x₀ w = 0) (he₀ : e₀ w = 0)
    (hr : r w = 1) : normalShift c e x₀ e₀ w = 0 ∧ normalSize k n r w = 1 := by
  constructor <;> funext i <;>
    cases i using Fin.lastCases <;> simp [normalShift, normalSize, hc, hx, he₀, hr]

end TangleGeneral.Higher
