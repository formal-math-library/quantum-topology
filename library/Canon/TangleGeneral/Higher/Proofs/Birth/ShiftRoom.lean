import Canon.TangleGeneral.Higher.Proofs.Birth.FlattenLast
import Canon.TangleGeneral.Higher.Proofs.Birth.Squeeze
import Canon.TangleGeneral.Higher.Proofs.Birth.TiltStar

/-!
# Room to flatten a star fold onto a shifted profile

Magnifying the last time about the profile less a shift moves the profile by the magnification
times the shift.  There is room for this in the squeezed boxes when the profile less the shift lies
between the outer levels over the squeezed span, and each moved profile avoids the intervals of the
axis in the window, has no critical point at the intervals of the last time, takes every level
inside one once over the span, rising, grows its second derivative no more than the magnification
and keeps a positive third derivative.

## Main definitions

* `TangleGeneral.Higher.FoldStar.shiftedProfile`: the moved profiles.
* `TangleGeneral.Higher.IsShiftRoom C e Λ`: the room.

## Main results

* `TangleGeneral.Higher.IsShiftRoom.mono`: room for smaller magnifications.
* `TangleGeneral.Higher.IsShiftRoom.slope_ne_zero`: the slope of the moved profile at the
  intervals.
-/

open Set HigherBord HigherTangle CobordismLow
open CobordismGeneral.Generation (StarProfile)
open TangleGeneral.Generation.OpenCurve (simplexPoint simplexPoint_val contDiff_simplexPoint_val)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

/-- The profile read at all vectors is smooth. -/
theorem contDiff_profileFunction {l : ℕ} {k : Fin 2 → ℕ} {D : MovingGrid (ExtSimplex l) k}
    (C : StarProfile D) (hC : IsSmoothProfile C.profile) : ContDiff ℝ ∞ (profileFunction C) := by
  obtain ⟨G, hG, hGμ⟩ := hC
  rw [show profileFunction C = fun z ↦ G (z.1, (simplexPoint z.2).1) from
    funext fun z ↦ (hGμ _ _).symm]
  exact hG.comp (contDiff_fst.prodMk (contDiff_simplexPoint_val.comp contDiff_snd))

variable {k n l : ℕ} {K : Fin (k + (n + 1)) → ℕ}
  {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} (C : FoldStar σ)

/-- The profile moved by a multiple of a shift. -/
def FoldStar.shiftedProfile (e : ℝ × (Fin (l + 1) → ℝ) → ℝ) (a : ℝ) (s : ExtSimplex l) (X : ℝ) :
    ℝ :=
  C.toProfile.profile (X, s) + a * e (X, s.1)

/-- The profile less the shift, read at all vectors. -/
def FoldStar.shiftedLevel (e : ℝ × (Fin (l + 1) → ℝ) → ℝ) (z : ℝ × (Fin (l + 1) → ℝ)) : ℝ :=
  profileFunction C.toProfile z - e z

/-- **Room to flatten onto shifted profiles** in the squeezed boxes, up to a magnification. -/
structure IsShiftRoom (e : ℝ × (Fin (l + 1) → ℝ) → ℝ) (Λ : (Fin (l + 1) → ℝ) → ℝ) : Prop where
  /-- The shift is smooth. -/
  smooth : ContDiff ℝ ∞ e
  /-- The profile less the shift is between the outer levels over the squeezed span. -/
  levels : ∀ (s : ExtSimplex l) (X : ℝ),
    X ∈ Ioo ((foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (axisDir k n)).a 0 s)
        ((foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (axisDir k n)).b (Fin.last _) s) →
      C.toProfile.profile (X, s) - e (X, s.1) ∈
        Ioo ((σ.I (Fin.last (k + n))).a 0 s) ((σ.I (Fin.last (k + n))).b (Fin.last _) s)
  /-- The moved profiles in the window avoid the intervals of the axis. -/
  avoid : ∀ (s : ExtSimplex l), ∀ a ∈ Icc (0 : ℝ) (Λ s.1), ∀ X ∈ C.toProfile.foldSet s,
    C.shiftedProfile e a s X ∈
        Ioo ((foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (Fin.last (k + n))).a 0 s)
          ((foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (Fin.last (k + n))).b (Fin.last _) s) →
      ∀ j, X ∉ Icc ((foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (axisDir k n)).a j s)
        ((foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (axisDir k n)).b j s)
  /-- At the intervals of the last time they have no critical point. -/
  rise : ∀ (s : ExtSimplex l), ∀ a ∈ Icc (0 : ℝ) (Λ s.1), ∀ X ∈ C.toProfile.foldSet s, ∀ j,
    C.shiftedProfile e a s X ∈
        Icc ((foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (Fin.last (k + n))).a j s)
          ((foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (Fin.last (k + n))).b j s) →
      deriv (C.shiftedProfile e a s) X ≠ 0
  /-- Over the squeezed span they take every level inside such an interval once, rising. -/
  exists_level : ∀ (s : ExtSimplex l), ∀ a ∈ Icc (0 : ℝ) (Λ s.1), ∀ j,
    ∀ v ∈ Ioo ((foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (Fin.last (k + n))).a j s)
      ((foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (Fin.last (k + n))).b j s),
    ∃ X ∈ Ioo ((foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (axisDir k n)).a 0 s)
        ((foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (axisDir k n)).b (Fin.last _) s),
      C.shiftedProfile e a s X = v ∧ 0 < deriv (C.shiftedProfile e a s) X ∧
        ∀ Y ∈ Ioo ((foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (axisDir k n)).a 0 s)
          ((foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (axisDir k n)).b (Fin.last _) s),
          C.shiftedProfile e a s Y = v → Y = X
  /-- Over the span their second derivatives are between zero and those of the profile magnified. -/
  second : ∀ (s : ExtSimplex l), ∀ a ∈ Icc (0 : ℝ) (Λ s.1),
    ∀ X ∈ Ioo ((foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (axisDir k n)).a 0 s)
        ((foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (axisDir k n)).b (Fin.last _) s),
      deriv (deriv (C.shiftedProfile e a s)) X ∈
        uIcc 0 ((1 + a) * deriv (deriv fun Y ↦ C.toProfile.profile (Y, s)) X)
  /-- Their third derivatives are positive. -/
  third : ∀ (s : ExtSimplex l), ∀ a ∈ Icc (0 : ℝ) (Λ s.1), ∀ X,
    0 < iteratedDeriv 3 (C.shiftedProfile e a s) X

variable {C} {e : ℝ × (Fin (l + 1) → ℝ) → ℝ} {Λ Λ' : (Fin (l + 1) → ℝ) → ℝ}

/-- **There is room for smaller magnifications.** -/
theorem IsShiftRoom.mono (h : IsShiftRoom C e Λ) (hle : ∀ s : ExtSimplex l, Λ' s.1 ≤ Λ s.1) :
    IsShiftRoom C e Λ' where
  smooth := h.smooth
  levels := h.levels
  avoid s a ha := h.avoid s a ⟨ha.1, ha.2.trans (hle s)⟩
  rise s a ha := h.rise s a ⟨ha.1, ha.2.trans (hle s)⟩
  second s a ha := h.second s a ⟨ha.1, ha.2.trans (hle s)⟩
  exists_level s a ha := h.exists_level s a ⟨ha.1, ha.2.trans (hle s)⟩
  third s a ha := h.third s a ⟨ha.1, ha.2.trans (hle s)⟩

variable (h : IsShiftRoom C e Λ)
include h

/-- The profile less the shift is smooth. -/
theorem IsShiftRoom.contDiff_shiftedLevel : ContDiff ℝ ∞ (C.shiftedLevel e) :=
  (contDiff_profileFunction C.toProfile C.isSmooth).sub h.smooth

/-- The moved profiles are smooth. -/
theorem IsShiftRoom.contDiff_shiftedProfile (a : ℝ) (s : ExtSimplex l) :
    ContDiff ℝ ∞ (C.shiftedProfile e a s) := by
  have hP : ContDiff ℝ ∞ fun X ↦ profileFunction C.toProfile (X, s.1) :=
    (contDiff_profileFunction C.toProfile C.isSmooth).comp (contDiff_id.prodMk contDiff_const)
  simp only [profileFunction, simplexPoint_val] at hP
  exact hP.add (contDiff_const.mul (h.smooth.comp (contDiff_id.prodMk contDiff_const)))

/-- **The slope of a moved profile** in terms of those of the profile and the level. -/
theorem IsShiftRoom.slope_eq (a : ℝ) (s : ExtSimplex l) (X : ℝ) :
    (1 + a) * deriv (fun Y ↦ C.toProfile.profile (Y, s)) X -
      a * deriv (fun Y ↦ C.shiftedLevel e (Y, s.1)) X = deriv (C.shiftedProfile e a s) X := by
  have hP : ContDiff ℝ ∞ fun X ↦ profileFunction C.toProfile (X, s.1) :=
    (contDiff_profileFunction C.toProfile C.isSmooth).comp (contDiff_id.prodMk contDiff_const)
  simp only [profileFunction, simplexPoint_val] at hP
  have h₁ := ((hP.differentiable (by simp)) X).hasDerivAt
  have h₂ : HasDerivAt (fun Y ↦ e (Y, s.1)) (deriv (fun Y ↦ e (Y, s.1)) X) X :=
    ((h.smooth.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) X).hasDerivAt
  simp only [FoldStar.shiftedLevel, profileFunction, simplexPoint_val]
  have e₁ : HasDerivAt (fun Y ↦ C.toProfile.profile (Y, s) - e (Y, s.1)) _ X := h₁.sub h₂
  have e₂ : HasDerivAt (C.shiftedProfile e a s) _ X := h₁.add (h₂.const_mul a)
  rw [e₁.deriv, e₂.deriv]
  ring

end TangleGeneral.Higher
