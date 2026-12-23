/-
An S-move of the standard marking of a one-holed torus.
-/
import Canon.Surface.LegoGraph
import Canon.Lemmas.BordismPresentation.GenusZero.Equivariance
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Twists

/-!
# An S-move on a one-holed torus

The one-holed torus is the part `13 Re u + 38 Re w ≤ 39` of the torus, marked by the curve
`u = -1`, whose seam between the two sides closes up to the circle `w = i`.  Left-handed twists
about the two circles give an S-move, the inverse of whose map carries the class `(1, 0)` of the
seam to minus the class `(0, 1)` of the curve and the latter to `(1, 0)`.
-/

noncomputable section

namespace Surface.SMoveWitness

open BordismPresentation BordismPresentation.OneHoledTorus Set

/-- An S-move of the standard marking, with the classes of the images of the two circles. -/
theorem exists_isSMove :
    ∃ (M' : Marking eSurface) (h : homeoGroup eSurface.orientation (∅ : Set Body)),
      marking.IsSMove M' ∧ Marking.IsImage (h : Body ≃ₜ Body) marking M' ∧
        torusClass (((h : Body ≃ₜ Body) : C(Body, Body)).comp
          ⟨seamLoop, isEmbedding_seamLoop.continuous⟩) = ![0, -1] ∧
        torusClass (((h : Body ≃ₜ Body) : C(Body, Body)).comp
          ⟨curveLoop, isEmbedding_curveLoop.continuous⟩) = ![1, 0] := by
  obtain ⟨tc, tb, htc, htb, hh⟩ := exists_leftTwists
  set g : homeoGroup eSurface.orientation (∅ : Set Body) := (tc * tb * tc)⁻¹ with hg
  have hi := isImage_imageMarking (X := eSurface) g marking
  have act : ∀ γ : C(Circle, Body), torusClass (((g : Body ≃ₜ Body) : C(Body, Body)).comp γ) =
      ![torusClass γ 1, -torusClass γ 0] := by
    intro γ
    have e := hh (((g : Body ≃ₜ Body) : C(Body, Body)).comp γ)
    have e' : (((tc * tb * tc : homeoGroup orientation (∅ : Set Body)) : Body ≃ₜ Body) :
        C(Body, Body)).comp (((g : Body ≃ₜ Body) : C(Body, Body)).comp γ) = γ :=
      ContinuousMap.ext fun z => Homeomorph.apply_symm_apply _ _
    rw [e'] at e
    rw [e]
    ext i
    fin_cases i <;> simp
  refine ⟨imageMarking (X := eSurface) g marking, g,
    ⟨curve, rfl, chart, isStandardChart_chart, fun a ha => ?_, tc, tb, tc * tb * tc, htc, ?_, rfl,
      (inv_inv ((tc * tb * tc : homeoGroup eSurface.orientation (∅ : Set Body)) : Body ≃ₜ Body)) ▸
        hi.symm⟩, hi, ?_, ?_⟩
  · simp only [Planar.pantsHoles, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · simpa [Planar.holeCircle] using (chart_hole (s := -1) (Or.inr rfl)).2
    · simpa [Planar.holeCircle] using (chart_hole (s := 1) (Or.inl rfl)).2
  · rw [show chart '' Planar.longitude = seam from image_chart_seam]
    exact htb
  · rw [act, torusClass_seamLoop]
    simp
  · rw [act, torusClass_curveLoop]
    simp

/-- The standard marking of the one-holed torus is standard and has one curve. -/
theorem isStandard_oneHoledTorus : marking.IsStandard ∧ marking.curves = {curve} :=
  ⟨isStandard_marking, rfl⟩

end Surface.SMoveWitness
