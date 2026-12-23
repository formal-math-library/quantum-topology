/-
Tests for tangles of a surface with the vertical framing.
-/
import Canon.Lemmas.Links2.SurfaceTangle.VerticalFraming
import Canon.Lemmas.Skein.UTurnStates
import Canon.Lemmas.Skein.VerticalBandData
import Canon.Published2.SurfaceTangle.VerticalFraming
import Canon.Skein.VerticalArc

/-!
# Tests for the vertical framing

The edges of the bands are the curves pushed up and down.  A tangle whose curves project to immersed
curves can be framed vertically, the isotopy class of the result does not depend on the width of the
bands, and the closed curves of a vertically framed tangle always project to immersed curves.  The
vertically framed tangles with one closed curve are the library's vertical knots.

The example is the U-turn of the half-plane.  A circle that stands upright over a segment of the
plane has no vertical framing.
-/

namespace Published2.VerticalFramingSanity

open scoped Manifold ContDiff
open Set Skein SurfaceTangle

/-- The middle of the band is the curve. -/
theorem verticalFraming_zero {ι S : Type*} (k : ι → ℝ → S × ℝ) (r : ℝ) (i : ι) (t : ℝ) :
    verticalFraming k r i (t, 0) = k i t :=
  Prod.ext rfl (by simp [verticalFraming])

/-- The edges of the band are the curve pushed upwards and downwards by the half-width. -/
theorem verticalFraming_edge {ι S : Type*} (k : ι → ℝ → S × ℝ) (r : ℝ) (i : ι) (t : ℝ) :
    verticalFraming k r i (t, 1) = ((k i t).1, (k i t).2 + r) ∧
      verticalFraming k r i (t, -1) = ((k i t).1, (k i t).2 - r) :=
  ⟨Prod.ext rfl (by simp [verticalFraming]), Prod.ext rfl (by simp [verticalFraming]; ring)⟩

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {L : Type*} {n m : ℕ}

/-- If the middle curves of the bands of a tangle project to immersed curves of the surface, then
they can be framed vertically. -/
theorem exists_verticalFraming [T2Space S] {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (h : IsPresentation I c a)
    (hc : ∀ i t, mfderiv 𝓘(ℝ, ℝ) I (fun t => (c i (t, 0)).1) t ≠ 0)
    (ha : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      mfderivWithin 𝓘(ℝ, ℝ) I (fun t => (a j (t, 0)).1) (Icc 0 1) t ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ IsPresentation I (verticalFraming (fun i t => c i (t, 0)) r)
      (verticalFraming (fun j t => a j (t, 0)) r) :=
  exists_isPresentation_verticalFraming h hc ha

variable {k : Fin n → ℝ → S × ℝ} {l : Fin m → ℝ → S × ℝ} {r r' : ℝ}

/-- The isotopy class of a vertically framed tangle does not depend on the width of its bands. -/
theorem isIsotopic_ofCurves (hr : 0 < r) (hr' : 0 < r')
    (h : IsPresentation I (verticalFraming k r) (verticalFraming l r))
    (h' : IsPresentation I (verticalFraming k r') (verticalFraming l r')) (σ : Fin m → Bool → L) :
    IsIsotopic (ofCurves h σ) (ofCurves h' σ) := by
  rcases le_total r' r with hle | hle
  · exact .rel _ _ (isotopyStep_ofCurves h h' hr' hle σ)
  · exact .symm _ _ (.rel _ _ (isotopyStep_ofCurves h' h hr hle σ))

/-- The closed curves of a vertically framed tangle project to immersed curves of the surface. -/
theorem mfderiv_fst_ne_zero (h : IsPresentation I (verticalFraming k r) (verticalFraming l r))
    (i : Fin n) (t : ℝ) : mfderiv 𝓘(ℝ, ℝ) I (fun t => (k i t).1) t ≠ 0 :=
  (IsBandFamily.of_verticalBand (γ := fun i t => (k i t).1) (h := fun i t => (k i t).2)
    (r := fun _ => r) h.1.1).2.2.2.2.2.1 i t

/-- The vertical knots over the closed curve `γ` are the tangles formed by one closed curve with
vertical framing that lies over `γ`. -/
theorem isVerticalKnot_iff {T : SurfaceTangle I S ℤˣ} {γ : ℝ → S} :
    StatedSurfaceTangle.IsVerticalKnot T γ ↔ ∃ (η : ℝ → ℝ) (r : ℝ)
      (h : IsPresentation I (verticalFraming (fun (_ : Fin 1) t => (γ t, η t)) r)
        (verticalFraming (fun j : Fin 0 => j.elim0) r)), T = ofCurves h fun j => j.elim0 := by
  constructor
  · rintro ⟨η, r, h, hB, he⟩
    refine ⟨η, r, ?_, Subtype.ext (Prod.ext ?_ (funext fun l => ?_))⟩
    · rwa [Subsingleton.elim (verticalFraming _ r : Fin 0 → _) fun j => j.elim0]
    · exact hB.trans (bandSystemSet_fin_zero_right _ _).symm
    · exact (he l).trans (bandEnds_fin_zero _ _ l).symm
  · rintro ⟨η, r, h, rfl⟩
    refine ⟨η, r, ?_, bandSystemSet_fin_zero_right _ _, fun l => bandEnds_fin_zero _ _ l⟩
    rwa [Subsingleton.elim (fun j : Fin 0 => j.elim0) (verticalFraming (fun j => j.elim0) r)]

end General

/-- The U-turn of the half-plane, with heights from `2` to `0`, can be framed vertically. -/
theorem isPresentation_uTurn :
    IsPresentation (𝓡∂ 2) (verticalFraming (fun i : Fin 0 => i.elim0) (1 / 2))
      (verticalFraming (fun (_ : Fin 1) t => (arch id t, 2 + (0 - 2) * t)) (1 / 2)) := by
  rw [Subsingleton.elim (verticalFraming _ (1 / 2) : Fin 0 → _) fun i => i.elim0]
  exact isTangleParam_uTurn (by norm_num)

/-- The vertically framed U-turn is the U-turn of the library, with the same labels. -/
theorem ofCurves_uTurn {L : Type*} (σ : Fin 1 → Bool → L)
    (h : IsPresentation (𝓡∂ 2) (verticalFraming (fun i : Fin 0 => i.elim0) (1 / 2))
      (verticalFraming (fun (_ : Fin 1) t => (arch id t, 2 + (0 - 2) * t)) (1 / 2))) :
    ofCurves h σ = uTurnTangle 2 0 (by norm_num) (σ 0 false) (σ 0 true) := by
  have hσ : σ = fun _ b => bif b then σ 0 true else σ 0 false :=
    funext fun j => funext fun b => by rw [Subsingleton.elim j 0]; cases b <;> rfl
  refine Subtype.ext (Prod.ext ?_ ?_)
  · exact congrArg (bandSystemSet · _) (Subsingleton.elim _ _)
  · exact (congrArg (bandEnds (verticalFraming _ (1 / 2))) hσ).trans rfl

/-- The circle `t ↦ (cos 2πt, sin 2πt)`, which stands upright over a segment of the plane, has no
vertical framing. -/
theorem not_isPresentation_uprightCircle (r : ℝ) :
    ¬ IsPresentation 𝓘(ℝ, ℂ) (verticalFraming
        (fun (_ : Fin 1) t => ((Real.cos (2 * Real.pi * t) : ℂ), Real.sin (2 * Real.pi * t))) r)
      (verticalFraming (fun j : Fin 0 => j.elim0) r) := by
  intro h
  refine mfderiv_fst_ne_zero h 0 0 ?_
  have h1 : HasDerivAt (fun t : ℝ => (Real.cos (2 * Real.pi * t) : ℂ)) 0 0 := by
    have h2 : HasDerivAt (fun t : ℝ => Real.cos (2 * Real.pi * t)) 0 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi)).cos
    simpa using h2.ofReal_comp
  rw [mfderiv_eq_fderiv]
  exact h1.hasFDerivAt.fderiv.trans (by ext; simp; rfl)

end Published2.VerticalFramingSanity
