import Canon.CobordismGeneral.Generation.Proofs.Legs.ShrinkEnd
import Canon.TangleGeneral.Higher.Proofs.Birth.CrossMargin

/-!
# The steep margins read on the forms across the axis

At scale `0` the rescaled height at a vector across the axis is the form there, and the horizontal
coordinates over the scale are the differential.  So the steep rows and sides and the margins near
the axis bound the vectors at which the form is small: the rows where it is critical after the
axis, and all horizontal coordinates where the rows are small.

## Main results

* `TangleGeneral.Higher.axisZoom_zero_eq_axisForm`: the rescaled height at scale `0`.
* `TangleGeneral.Higher.IsSteepRows.abs_lt_of_axisForm`: rows at critical points of the form.
* `TangleGeneral.Higher.norm_fderiv_lt_of_norm_axisBlow`: the horizontal coordinates.
-/

open Set Filter HigherBord
open Canon.Bordism (IsSmoothAlongFibres fibreDeriv)
open CobordismGeneral (IsAxisFunction)
open CobordismGeneral.Generation (axisBlow blowDom axisBlow_zero axisCross axisCross_eq_self
  axisCross_single axisZoom)
open scoped ContDiff Topology

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {N : ℕ} {p : Fin N} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {F : (Fin N → ℝ) × P → ℝ} (hF : ContDiff ℝ ∞ F) {X : ℝ} {w : P} {v : Fin N → ℝ}

include hF in
/-- **At scale `0` the rescaled height is the form across the axis.** -/
theorem axisZoom_zero_eq_axisForm (hv : v p = 0) :
    axisZoom p F (Pi.single p X + v, w, 0) = axisForm p F (X, w) v v := by
  have e := acrossHeight_zero (p := p) hF (Pi.single p X + v, w)
  rw [acrossHeight, axisQuadratic, add_right_inj] at e
  rw [e]
  simp [axisForm, hv]

include hF in
/-- **Steep rows on forms**: where the form is critical after the axis and at most the width
below the profile, the coordinates before the axis are small. -/
theorem IsSteepRows.abs_lt_of_axisForm {lo hi W δ : P → ℝ} {Λ : ℝ}
    (h : IsSteepRows p F lo hi W δ w Λ) (hA : ∀ s, IsAxisFunction (fun x ↦ F (x, s)) p)
    (hδ : 0 < δ w) (hX : X ∈ uIcc (lo w) (hi w)) (hv : v p = 0)
    (hcrit : ∀ u : Fin N → ℝ, (∀ i, i ≤ p → u i = 0) →
      fderiv ℝ (fderiv ℝ fun y ↦ F (y, w)) (Pi.single p X) v u = 0)
    (hlev : -W w ≤ (1 + Λ) * axisForm p F (X, w) v v) {i : Fin N} (hi : i < p) :
    |v i| < δ w := by
  have hsm : IsSmoothAlongFibres F univ :=
    IsSmoothAlongFibres.of_contDiff_param (g := F) hF continuous_id univ
  have hup : (Pi.single p X + v : Fin N → ℝ) p = X := by simp [hv]
  have e := h.abs_lt hsm hA hδ (u := Pi.single p X + v) (t := 0) (by rwa [hup])
    (left_mem_Icc.2 zero_le_one) (fun u hu ↦ ?_) (by rwa [axisZoom_zero_eq_axisForm hF hv]) hi
  · simpa [hi.ne] using e
  rw [CobordismGeneral.Generation.fibreDeriv_axisZoom_zero p hsm _ w (hu p le_rfl), hup, map_add,
    axisCross_single, zero_add, axisCross_eq_self p hv]
  exact hcrit u hu

variable {k n : ℕ} {q : Fin (n + 1)} {φ : (Fin (n + 1) → ℝ) × P → Fin (k + (n + 1)) → ℝ}
  {eps : ℝ} {u : Fin (n + 1) → ℝ}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- **The horizontal coordinates**: the bound at scale `0` bounds each value of the differential
across the axis. -/
theorem norm_fderiv_lt_of_norm_axisBlow (hu : u q = 0)
    (hd : DifferentiableAt ℝ (fun y ↦ φ (y, w)) (Pi.single q X))
    (h : ‖axisBlow q (fun z ↦ horizontal k n (φ z)) (Pi.single q X + u, w, 0)‖ < eps)
    (r : Fin (k + n)) :
    |fderiv ℝ (fun y ↦ φ (y, w)) (Pi.single q X) u r.castSucc| < eps := by
  rw [axisBlow_zero, fibreDeriv, map_add, axisCross_single, zero_add, axisCross_eq_self q hu,
    show (Pi.single q X + u : Fin (n + 1) → ℝ) q = X by simp [hu],
    show (fun y ↦ horizontal k n (φ (y, w))) = horizontal k n ∘ fun y ↦ φ (y, w) from rfl,
    ((horizontal k n).hasFDerivAt.comp _ hd.hasFDerivAt).fderiv] at h
  exact lt_of_le_of_lt (norm_le_pi_norm
    (((horizontal k n).comp (fderiv ℝ (fun y ↦ φ (y, w)) (Pi.single q X))) u) r) h

end TangleGeneral.Higher
