import Canon.TangleGeneral.Higher.Proofs.Meets.EndStart
import Canon.TangleGeneral.Higher.Proofs.Meets.MovingCells
import Canon.TangleGeneral.Higher.Proofs.Meets.TopFraming

/-!
# The ends which are starts of long boxes with moving marks

Over parameters mapped to those of a meet, births moved by the chosen map of the meet start as
those of the meet do, and their moving marks are carried to squeezed marks.  So the tangles which
are these starts are those with the graphs over the planes of the meet and the squeezed marks.
With parameters with a sign these are the ends at the top axis, where
the height on these planes is the model of the framing of either sign.

## Main results

* `TangleGeneral.Higher.movedMarks_meetValue_apply`: the marks are the squeezed marks.
* `TangleGeneral.Higher.eq_boxStart_movedBend_app`: **the tangles which are these starts.**
* `TangleGeneral.Higher.flatHeight_inverse_squeezeLinear_top`: the height at the top axis.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Set Matrix
open HigherBord HigherTangle
open CobordismGeneral
open CobordismGeneral.Generation (cubeIndex)
open HigherCat (extSimplexTop)
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Continuous
open scoped ContDiff unitInterval

noncomputable section

namespace TangleGeneral.Higher

/-- Moving marks with the weights of the squeezed factors are squeezed marks. -/
theorem movedMarks_apply_of_weights {k n : ℕ} {p : Fin (n + 2)} {S : SSet.{0}}
    (A : ∀ {L : SimplexCategoryᵒᵖ}, S.obj L → (Fin (L.unop.len + 1) → ℝ) →
      (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
    (hA : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L), ContDiff ℝ ∞ (A z))
    (hpos : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L) y, ∃ δ, IsRowPositive p (A z y) δ)
    (hAmap : ∀ {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L') (z : S.obj L)
      (s : ExtSimplex L'.unop.len),
      A (S.map φ z) s.1 = A z (ExtSimplex.map φ.unop.toOrderHom s).1)
    (μ : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Mark k (n + 1)))
    (η : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Fin (k + (n + 2)) → ℝ))
    {L : SimplexCategoryᵒᵖ} (z : S.obj L) (s : ExtSimplex L.unop.len)
    (he : (show C(ExtSimplex L.unop.len, Fin (k + (n + 2)) → ℝ) from η.app L z) s =
      squeezeWeights p (A z s.1)) :
    (show C(ExtSimplex L.unop.len, Mark k (n + 1)) from
      (movedMarks A hA hpos hAmap μ η).app L z) s =
      squeezeMark p (A z s.1)
        ((show C(ExtSimplex L.unop.len, Mark k (n + 1)) from μ.app L z) s) := by
  let B := (markTwistAction k (n + 1)).act
    (timesEuclid (horizontalLift (squeezePath p (A z s.1) 1)))
    (shearRowMark p (A z s.1) ((show C(ExtSimplex L.unop.len, Mark k (n + 1)) from μ.app L z) s))
  show ((B.1, B.2.1, B.2.2 + (1 : ℝ) •
    (show C(ExtSimplex L.unop.len, Fin (k + (n + 2)) → ℝ) from η.app L z) s) : Mark k (n + 1)) = _
  rw [he, one_smul]
  show ((B.1, B.2.1, B.2.2 + squeezeWeights p (A z s.1)) : Mark k (n + 1)) = _
  simp only [B, squeezePath_one]
  rfl

/-- **At the top axis the flat height before the squeezed map is the model of the end of either
sign**, on the planes of the starts. -/
theorem flatHeight_inverse_squeezeLinear_top {k n : ℕ} (b : Bool)
    {D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    {L : (Fin (rowCount (Fin.last (n + 1))) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)} {δ : ℝ}
    (hD : Function.Injective D)
    (h1 : ∀ z, z ≠ 0 → 0 < meetPairing (k := k) (Fin.last (n + 1)) 1 D L z) (hδ : 0 < δ) {l : ℕ}
    (μ : ℝ × (Fin (l + 1) → ℝ) → ℝ) {x : Fin (k + (n + 1)) → ℝ}
    (hx : (fun r ↦ x r / squeezeScale (Fin.last (n + 1)) (meetLinear (Fin.last (n + 1)) D L δ) r) ∈
      LinearMap.range D.toLinearMap) (u : Fin (l + 1) → ℝ) :
    let x' : Fin (k + (n + 1)) → ℝ :=
      fun r ↦ x r / squeezeScale (Fin.last (n + 1)) (meetLinear (Fin.last (n + 1)) D L δ) r
    let P := topEndFraming b D L δ
    let B := dualRows (topEndRead b D) P
    let w := x' - (P * B) *ᵥ x'
    flatHeight (Fin.last (n + 1)) μ
        (Ring.inverse (squeezeLinear (Fin.last (n + 1)) (meetLinear (Fin.last (n + 1)) D L δ)) x,
          u) =
      μ (x (Fin.last (k + n)), u) + 6 * ((n : ℝ) + 2) / 2 *
        (w ⬝ᵥ meetEndProduct D L δ *ᵥ w - (3 * ((n : ℝ) + 2))⁻¹ *
          (B *ᵥ x' ⬝ᵥ B *ᵥ x' -
            (B *ᵥ x') (Fin.last (n + 1)) * (B *ᵥ x') (Fin.last (n + 1)))) := by
  intro x' P B w
  set A := meetLinear (Fin.last (n + 1)) D L δ
  have hA : IsRowPositive (Fin.last (n + 1)) A _ := isRowPositive_meetLinear h1 hδ
  have hS : IsUnit (squeezeLinear (Fin.last (n + 1)) A) := by
    rw [← squeezePath_one]
    exact isUnit_squeezePath hA 1
  set y := Ring.inverse (squeezeLinear (Fin.last (n + 1)) A) x
  have hy : squeezeLinear (Fin.last (n + 1)) A y = x :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ hS) x
  have hy' : shearedMap D L δ y = x' := funext fun r ↦ by
    have e := squeezeLinear_apply (p := Fin.last (n + 1)) (A := A) y r
    rw [hy] at e
    show A (axisShift A y) r = x r / _
    rw [e, mul_div_cancel_left₀ _ (hA.squeezeScale_pos r).ne']
  have hlast : y (Fin.last (k + n)) = x (Fin.last (k + n)) := by
    rw [← hy, squeezeLinear_last hA]
  have key := topEndForm_eq_flatHeight b hD h1 hδ μ (y := y) (hy'.symm ▸ hx) u
  simp only [hy'] at key
  rw [← hlast]
  exact key

variable {k m : ℕ} {p : Fin (m + 2)} {ι : Type*} [Finite ι]
  {g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ}
  (hone : ∃ a, g a = 1) {T : SSet.{0}} (π : T ⟶ (meetFrameSet p g : SSet.{0}))
  (μ : T ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Mark k (m + 1)))

/-- The chosen map over mapped parameters is natural. -/
theorem meetValue_comp_map {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L') (z : T.obj L)
    (s : ExtSimplex L'.unop.len) :
    meetValue hone (π.app L' (T.map φ z)) s.1 =
      meetValue hone (π.app L z) (ExtSimplex.map φ.unop.toOrderHom s).1 := by
  rw [show π.app L' (T.map φ z) = (meetFrameSet p g : SSet.{0}).map φ (π.app L z) from
    congrArg (fun f ↦ f z) (π.naturality φ)]
  exact meetValue_map hone (π.app L z) φ s

/-- **The moving marks with the weights of the meet are squeezed.** -/
theorem movedMarks_meetValue_apply {L : SimplexCategoryᵒᵖ} (z : T.obj L)
    (s : ExtSimplex L.unop.len) :
    (show C(ExtSimplex L.unop.len, Mark k (m + 1)) from
      (movedMarks (fun z ↦ meetValue hone (π.app _ z))
        (fun z ↦ contDiff_meetValue hone (π.app _ z))
        (fun z ↦ exists_isRowPositive_meetValue hone (π.app _ z))
        (fun φ z ↦ meetValue_comp_map hone π φ z) μ (π ≫ meetWeights hone)).app L z) s =
      squeezeMark p (meetMap p hone (startDir (smoothPoint (π.app L z) s).1))
        ((show C(ExtSimplex L.unop.len, Mark k (m + 1)) from μ.app L z) s) := by
  rw [← meetValue_eq hone (π.app L z) s]
  exact movedMarks_apply_of_weights _ _ _ _ μ _ z s
    (congrArg (squeezeWeights p) (meetValue_eq hone (π.app L z) s).symm)

variable {K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- **The tangles which are starts of the long boxes with moving marks**: those with the intervals
of the start, the points of the graph of the height of the meet over its planes, the squeezed
marks and the sheared planes of the turns of the meet. -/
theorem eq_boxStart_movedBend_app
    (z : ((HigherCat.representable.{0} (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) ⋙
      tensorRight T).obj K).obj L)
    (τ : ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj K).obj L)
    (hI : τ.I = startIntervals z.1.down)
    (hM : ∀ x : Total 0 (k + (m + 2)) L.unop.len, x ∈ τ.M ↔ x.2 ∈ boxFamily τ.I ∧
      (fun r ↦ horizontal k (m + 1) x.2.1 r /
          squeezeScale p (meetMap p hone (startDir (smoothPoint (π.app L z.2) x.2.2).1)) r) ∈
        LinearMap.range (startDir (smoothPoint (π.app L z.2) x.2.2).1).toLinearMap ∧
      x.2.1 (Fin.last (k + (m + 1))) =
        meetStartHeight hone (π.app L z.2) (horizontal k (m + 1) x.2.1, x.2.2.1))
    (hmark : ∀ q, (τ.label q).1.1.2 =
      squeezeMark p (meetMap p hone (startDir (smoothPoint (π.app L z.2) q.1.2).1))
        ((show C(ExtSimplex L.unop.len, Mark k (m + 1)) from μ.app L z.2) q.1.2))
    (hturn : ∀ q (t : I),
      let y : Fin (k + (m + 1)) → ℝ := horizontal k (m + 1) fun i ↦ q.1.1 (Sum.inr i)
      ((τ.label q).1.2 t).toSubmodule = (LinearMap.range ((euclidVectorL (k + (m + 2))).comp
        ((lineShear (fderiv ℝ (fun y ↦ meetStartHeight hone (π.app L z.2) (y, q.1.2.1)) y)
          (meetStartProjection p hone (startDir (smoothPoint (π.app L z.2) q.1.2).1)) t).comp
            (meetStartTurn hone (smoothPoint (π.app L z.2) q.1.2) t))).toLinearMap)ᗮ) :
    τ = ((boxStart (movedBend (fun z ↦ meetValue hone (π.app _ z))
      (fun z ↦ contDiff_meetValue hone (π.app _ z))
      (fun z ↦ exists_isRowPositive_meetValue hone (π.app _ z))
      (fun φ z ↦ meetValue_comp_map hone π φ z) (π ≫ meetInclusion p g) μ
      (π ≫ meetWeights hone))).app K).app L z := by
  rw [movedBend]
  exact eq_boxStart_movingMark_app hone π
    (E := movedMovingFamily (fun z ↦ meetValue hone (π.app _ z))
      (fun z ↦ contDiff_meetValue hone (π.app _ z))
      (fun z ↦ exists_isRowPositive_meetValue hone (π.app _ z))
      (fun φ z ↦ meetValue_comp_map hone π φ z) (π ≫ meetInclusion p g))
    (isPlacedOver_movedMovingFamily _ _ _ _ (π ≫ meetInclusion p g)) (fun _ ↦ rfl)
    (fst _ _ ≫ movedMarks (fun z ↦ meetValue hone (π.app _ z))
      (fun z ↦ contDiff_meetValue hone (π.app _ z))
      (fun z ↦ exists_isRowPositive_meetValue hone (π.app _ z))
      (fun φ z ↦ meetValue_comp_map hone π φ z) μ (π ≫ meetWeights hone)) z τ hI hM
    (fun q ↦ (hmark q).trans (movedMarks_meetValue_apply hone π μ z.2 q.1.2).symm) hturn

end TangleGeneral.Higher

end
