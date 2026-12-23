import Canon.Other.Proofs.Knot.Tangle.DiagramRibbon
import Canon.Other.Proofs.Lemmas.Skein.PlaneGraphs.Rotation
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.MovedLines
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Rotation
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.PictureIsotopy

/-!
# The class of turned lines

The vertical lines over a row, turned once with the plane along any monotone path, have as levels
the turned row. So the drawings of diagrams with this picture have the word of a full turn of the
row's ends, the positive one for a counterclockwise turn, and the counterclockwise class is the
twist.

## Main statements

* `Canon.Skein.RibbonLevel.wordIsotopic_fullTurnWord_of_turned`
* `Canon.Skein.RibbonLevel.eq_twistHom_of_isClassOf_turned`
-/

noncomputable section

open CategoryTheory Set Real
open scoped Manifold

namespace Canon.Skein.RibbonLevel

open SlicedTangle RibbonGraphCategory PlaneGraphs

universe u v

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X : SkeinObject V (𝓡 2) Plane}

/-- A drawing of a diagram isotopic to the lines over a row turned once along a monotone path has
the word of a full turn, positive for a counterclockwise turn. -/
theorem wordIsotopic_fullTurnWord_of_turned (o : Bool) (hX : RibbonGraphCategory.IsRow X)
    (hnear : ∀ {S : Shape V (CouponColour V)} (L : Layout S) (η : ℝ), 0 < η →
      (∀ L', L.IsNear L' η → L'.IsAdmissible ∧ L'.IsFine) →
      ∀ L₁ L₂, L.IsNear L₁ η → L.IsNear L₂ η → L₁.IsRegular → L₂.IsRegular → SameWord L₁ L₂)
    {τ : ℝ → ℝ} (hτ : IsHeightPath τ 0 1) (hmonoτ : Monotone τ) {T : SkeinDiagram X X}
    (hT : T.picture = (X.column (CouponColour V) (Icc 0 1)).map fun z =>
      (rotatePlane ((bif o then 2 * π else -(2 * π)) * τ z.2) z.1, z.2))
    {U : SkeinDiagram X X} (hU : T.IsIsotopic U)
    {d : SlicedTangle V (CouponColour V) (rowEnds X) (rowEnds X)}
    (hd : IsDrawing (U.picture.map cubePoint) d) :
    WordIsotopic (rowEnds X) (rowEnds X) d.slices (fullTurnWord o (rowEnds X)) := by
  set b := objectLevel X with hb
  set e := objectEnd X with he
  set φ : ℝ → ℝ := fun y => τ ((y + 1) / 2)
  set γ : ℝ → Level (Fin X.size) := fun u =>
    turned (bif o then 2 * π * u else -(2 * π * u)) (0, 0) b
  have hax : ∀ j, (b j).1.2 = 0 ∧ (b j).2 = drawnFrame (e j) := fun j => by
    refine ⟨by simp [b, objectLevel, (hX.2 j).2.1], ?_⟩
    have := (hX.2 j).2.2
    simp only [b, objectLevel, framingVector, this, drawnFrame, e, objectEnd]
    cases X.upward j <;> simp
  have hmono : StrictMono fun j => (b j).1.1 := hX.1
  have hγc : Continuous γ := continuous_pi fun j => by
    cases o <;> simp only [γ, cond_true, cond_false, turned, RibbonLevel.rotate] <;> fun_prop
  have hγl : ∀ u, IsLevel (γ u) := fun u => isLevel_turned e hax hmono _ _
  have hφc : Continuous φ := hτ.smooth.continuous.comp (by fun_prop)
  set q : ℝ := bif o then 2 * π else -(2 * π)
  set a : ℝ → ℝ := fun h => q * τ h with hadef
  have ha : IsHeightPath a 0 q := by
    obtain ⟨η, hη, h₀, h₁⟩ := hτ.ends
    exact ⟨contDiff_const.mul hτ.smooth, η, hη, fun h hh => by simp [a, h₀ h hh],
      fun h hh => by simp [a, h₁ h hh]⟩
  have h0 : SkeinObject.IsMovedTo (rotatePlane 0) X X := by
    rw [rotatePlane_zero]
    exact X.isMovedTo_id
  have h2π : SkeinObject.IsMovedTo (rotatePlane q) X X := by
    cases o <;> simp only [q, cond_true, cond_false, rotatePlane_two_pi,
      rotatePlane_neg_two_pi] <;> exact X.isMovedTo_id
  set L := (SkeinDiagram.lines X).moved isImmersionFamily_rotatePlane ha h0 h2π
  have hL : T.IsIsotopic L := by
    refine SkeinDiagram.isIsotopic_of_picture_eq (hT.trans ?_)
    rw [SkeinDiagram.picture_moved,
      show (SkeinDiagram.lines X).picture = _ from SkeinDiagram.isVerticalLines_lines X]
    rfl
  have hmonoD : IsMonotoneDiagram L e fun y => γ (φ y) := by
    refine isMonotoneDiagram_moved_lines _ _ _ _ (fun i h _ => ?_) (hγc.comp hφc).continuousOn
      fun y _ => hγl _
    have hφa : (bif o then 2 * π * φ (2 * h - 1) else -(2 * π * φ (2 * h - 1))) = a h := by
      cases o <;> simp only [φ, a, q, cond_true, cond_false] <;> ring_nf
    have hd : ∀ θ (p v : Plane),
        (fderiv ℝ (rotatePlane θ) p v : Plane) = rotatePlane θ v := fun θ p v => by
      rw [(hasFDerivAt_rotatePlane θ p).fderiv]
      rfl
    simp only [γ, hφa, turned]
    simp [b, objectLevel, framingVector, RibbonLevel.rotate, rotatePlane, (hX.2 i).2.1]
    constructor <;> constructor <;> (try erw [hd]) <;> (try simp [rotatePlane]) <;> ring
  obtain ⟨e₀, e₁, w⟩ := hmonoD.wordIsotopic_slices hX hX hnear
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hU) hL) hd
  obtain ⟨η, hη, hlo, hhi⟩ := hτ.ends
  have h₀ : φ (-1) = 0 := hlo _ (by simp [hη.le])
  have h₁ : φ 1 = 1 := hhi _ (by norm_num; linarith)
  have comp := wordIsotopic_levelWord_comp (Coupon := CouponColour V) (e := e) (φ := φ) (γ := γ)
    (show (-1 : ℝ) ≤ 1 by norm_num) hφc.continuousOn
    (fun y _ y' _ hy => hmonoτ (by linarith)) hγc.continuousOn fun u _ => hγl u
  rw [h₀, h₁] at comp
  simp only [h₀, h₁] at e₀ e₁
  have hends : (List.finRange X.size).map e = rowEnds X := by
    rw [rowEnds, List.ofFn_eq_map]
    rfl
  have turn := wordIsotopic_levelWord_turned (Coupon := CouponColour V) e o hax hmono (0, 0)
    (isLevelWord_levelWord zero_le_one hγc.continuousOn fun u _ => hγl u)
  rw [hends] at turn
  exact w.trans ((comp.cast e₀ e₁).trans turn)

/-- A diagram showing the lines over a row turned once has as class the twist of its ends. -/
theorem eq_twistHom_of_isClassOf_turned (hX : RibbonGraphCategory.IsRow X)
    (hnear : ∀ {S : Shape V (CouponColour V)} (L : Layout S) (η : ℝ), 0 < η →
      (∀ L', L.IsNear L' η → L'.IsAdmissible ∧ L'.IsFine) →
      ∀ L₁ L₂, L.IsNear L₁ η → L.IsNear L₂ η → L₁.IsRegular → L₂.IsRegular → SameWord L₁ L₂)
    {T : SkeinDiagram X X}
    (hT : T.picture = (X.column (CouponColour V) (Icc 0 1)).map fun z =>
      (rotatePlane (2 * π * smoothTransition (3 * z.2 - 1)) z.1, z.2))
    {c : (⟨rowEnds X⟩ : DiagramCategory V (CouponColour V)) ⟶ ⟨rowEnds X⟩}
    (h : IsClassOf c T) :
    c = DiagramCategory.twistHom (⟨rowEnds X⟩ : DiagramCategory V (CouponColour V)) := by
  obtain ⟨U, d, hU, hd, rfl⟩ := h
  have hτ : IsHeightPath (fun h => smoothTransition (3 * h - 1)) 0 1 :=
    ⟨smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const),
      1 / 3, by norm_num, fun h hh => smoothTransition.zero_of_nonpos (by linarith),
      fun h hh => smoothTransition.one_of_one_le (by linarith)⟩
  exact DiagramCategory.homMk_eq_of_wordIsotopic
    ((wordIsotopic_fullTurnWord_of_turned true hX hnear hτ
      (fun y y' hy => smoothTransition.monotone (by linarith)) hT hU hd).trans
      (wordIsotopic_fullTurnWord_true _))

end Canon.Skein.RibbonLevel

end
