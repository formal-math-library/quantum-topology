import Canon.TangleGeneral.Higher.Proofs.Birth.EndFactorMove
import Canon.TangleGeneral.Higher.Proofs.Birth.ReleaseStage
import Canon.TangleGeneral.Higher.Proofs.Meets.EndCorners
import Canon.TangleGeneral.Higher.Proofs.Meets.SymmetrisedEnd

/-!
# Moves to the chosen maps end before the starts

The rest of a vector off the framing of a chosen map has no coordinate along the axis, so products
which agree with the product of the map on such vectors give one model, and this is the height of
the start at the coordinates times the factors of the squeeze.  So moves of framings to the models
of the chosen maps, with the factor brought to that of the flat weights over the intervals of the
starts, with released values and with symmetric planes end before the starts.

## Main results

* `TangleGeneral.Higher.meetStartHeight_mul_eq_model`: **the height of the start is the model.**
* `TangleGeneral.Higher.DualChoice.isStartEnd_symmetrised`: **the moves end before the starts.**
-/

open CategoryTheory Simplicial Opposite Matrix HigherBord HigherTangle
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Continuous

noncomputable section

-- The paths with starts in a meet are subtypes nested deeper than the default.
set_option maxRecDepth 1000
-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k m : ℕ} {p : Fin (m + 2)}

section Model

variable {ι : Type*} [Finite ι] {g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ}
  (hp : (p : ℕ) ≤ m) (hone : ∃ a, g a = 1)

include hp in
/-- **The height of the start at the coordinates times the factors is the model** of the chosen map
for products which agree with its product away from the axis. -/
theorem meetStartHeight_mul_eq_model {L : SimplexCategoryᵒᵖ}
    (z : (meetFrameSet p g : SSet.{0}).obj L) (s : ExtSimplex L.unop.len)
    {P : Matrix (Fin (k + (m + 1))) (Fin ((p : ℕ) + 1)) ℝ}
    {G : Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {μ : ℝ → ℝ}
    (hP : P = meetEndFraming (startDir (smoothPoint z s).1)
      (meetFraming (p := p) hone (startDir (smoothPoint z s).1)))
    (hG : ∀ r, r (Fin.last (k + m)) = 0 → r ⬝ᵥ G *ᵥ r = r ⬝ᵥ
      meetEndProduct (startDir (smoothPoint z s).1)
        (meetFraming (p := p) hone (startDir (smoothPoint z s).1))
        (meetMapFactor p hone (startDir (smoothPoint z s).1)) *ᵥ r)
    (hμ : ∀ X, μ X = pairAxisProfile true (fun _ ↦ 0)
      (X / axisEntry (meetMap p hone (startDir (smoothPoint z s).1)), s.1))
    (y : Fin (k + (m + 1)) → ℝ) :
    let B := dualRows (slopeMatrix p 1) P
    let r := y - (P * B) *ᵥ y
    meetStartHeight hone z
        ((fun i ↦ squeezeScale p (meetMap p hone (startDir (smoothPoint z s).1)) i * y i), s.1) =
      μ (y (Fin.last (k + m))) + 6 * ((m : ℝ) + 2) / 2 * (r ⬝ᵥ G *ᵥ r -
        (3 * ((m : ℝ) + 2))⁻¹ * (B *ᵥ y ⬝ᵥ B *ᵥ y -
          (B *ᵥ y) (Fin.last (p : ℕ)) * (B *ᵥ y) (Fin.last (p : ℕ)))) := by
  intro B r
  subst hP
  obtain ⟨a, ha⟩ := id hone
  obtain ⟨hdual, -, -⟩ := meetMap_spec hone (smoothPoint z s).2
  set P₀ := meetEndFraming (startDir (smoothPoint z s).1)
    (meetFraming (p := p) hone (startDir (smoothPoint z s).1)) with hP₀
  have hu : IsUnit (slopeMatrix p 1 * P₀).det := isUnit_det_mul_framing
    (pairing_meetEndFraming _ _ hp (ha ▸ hdual a))
  have hr : slopeMatrix p 1 *ᵥ r = 0 := by
    simp only [r, B, dualRows, mulVec_sub, mulVec_mulVec]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.one_mul, sub_self]
  have hlast : (slopeRow p (rowAt p (Fin.last (p : ℕ))) : Fin (k + (m + 1))) =
      Fin.last (k + m) :=
    Fin.ext (by simp [slopeRow, rowAt, rowCount_of_le hp]; omega)
  have hr₀ : r (Fin.last (k + m)) = 0 := by
    have e := congrFun hr (Fin.last (p : ℕ))
    rw [slopeMatrix_mulVec, one_mulVec] at e
    exact hlast ▸ e
  have hS : ∀ A : (Fin (k + (m + 1)) → ℝ) →L[ℝ] (Fin (k + (m + 1)) → ℝ),
      squeezeScale p A (Fin.last (k + m)) * y (Fin.last (k + m)) =
        y (Fin.last (k + m)) / axisEntry A := fun A ↦ by
    rw [squeezeScale, if_pos (isRow_last p), if_pos rfl, ← div_eq_inv_mul]
  refine (meetStartHeight_mul hp hone z s y).trans ?_
  simp only [r, B] at hr₀ ⊢
  simp only [hS, hG _ hr₀, hμ]

end Model

variable {g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {s : Finset ℕ}
  (hone : ∃ i : s, g i = 1) (v : Mark k (m + 1))
  {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
  {Z : ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj d).Subcomplex}
  {S : SimplexData (Z : SSet.{0})}
  {κ : Type} [Fintype κ] {R₀ : κ → Matrix (Fin ((p : ℕ) + 1)) (Fin (k + (m + 1))) ℝ} {a₀ : κ}

namespace DualChoice

variable (C : DualChoice S (Fin.last (k + m)) R₀ a₀)
  (u : ∀ {L}, S.Data L → (meetFrameSet p (fun i : s ↦ g i) : SSet.{0}).obj L)
  (slot : ∀ {L}, S.Data L → (d.unop ⟶ HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))))
  (congr₁ : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' →
    meetEndIntervals hone (u D) (slot D) = meetEndIntervals hone (u D') (slot D'))
  (natural₁ : ∀ {L L'} (φ : L ⟶ L') (D : S.Data L),
    meetEndIntervals hone (u (S.comap φ D)) (slot (S.comap φ D)) =
      fun a ↦ (meetEndIntervals hone (u D) (slot D) a).spatial φ.unop.toOrderHom)
  (hplaced : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
    let E := (C.ends D).withEndFactor
      ((C.ends D).movedFactor (fun _ ↦ 6 * ((m : ℝ) + 2)) w)
    IsPlanePlaced (E.timedFrame R₀ a₀ fun _ ↦ 1).centre (E.timedFrame R₀ a₀ fun _ ↦ 1).plane
      ((E.timedFrame R₀ a₀ fun _ ↦ 1).timedHeight (Fin.last (k + m)) fun _ ↦ 0)
      (meetEndIntervals hone (u D) (slot D)))
  (hlowered : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
    dualGraph ((C.isDualEnds D).withMovedFactor (f := fun _ ↦ 6 * ((m : ℝ) + 2)) contDiff_const
      (fun _ ↦ by positivity) w) C.action (hplaced w D)
      (C.source (fun _ ↦ 1) D) (C.point D) (C.point_mem _ D) (C.isSource _ D) ∈
      Z.obj L)

/-- The moves with the factor of the flat weights over the intervals of the starts. -/
abbrev loweredEnd : GraphChoice S (Fin.last (k + m)) :=
  C.factorMove (fun D ↦ meetEndIntervals hone (u D) (slot D))
    (fun _ _ ↦ 6 * ((m : ℝ) + 2)) (fun _ ↦ contDiff_const) (fun _ _ ↦ by positivity)
    (fun h ↦ ⟨congr₁ h, fun _ ↦ rfl⟩) (fun φ D ↦ ⟨natural₁ φ D, fun _ ↦ rfl⟩) hplaced hlowered

variable (hrel : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
  let Φ := C.loweredEnd hone u slot congr₁ natural₁ hplaced hlowered
  planeGraphLabelled (Φ.isPlaneField _ D) (Φ.contDiff_centre _ D) (Φ.contDiff_height _ D)
    (Φ.placed _ D) Φ.action (Φ.releasedShare w D) (Φ.source (fun _ ↦ 1) D)
    (sectionPoints _ (Φ.point D) (Φ.point_mem (fun _ ↦ 1) D))
    (fun q ↦ Φ.isSource (fun _ ↦ 1) D q.1.2) ∈ Z.obj L)

/-- They are then released. -/
abbrev releasedEnd : GraphChoice S (Fin.last (k + m)) :=
  (C.loweredEnd hone u slot congr₁ natural₁ hplaced hlowered).releaseChoice hrel

variable (hmeet : C.toGraphChoice.EndsInMeet p fun i : s ↦ g i)

include hmeet in
/-- Their planes stay in the meet. -/
theorem endsInMeet_releasedEnd :
    (C.releasedEnd hone u slot congr₁ natural₁ hplaced hlowered hrel).EndsInMeet p
      fun i : s ↦ g i :=
  fun {_} D x ↦ hmeet D x

/-- Their parameters stay those at the end of the moves. -/
theorem tailFrames_releasedEnd {L : SimplexCategoryᵒᵖ} (D : S.Data L) :
    (C.releasedEnd hone u slot congr₁ natural₁ hplaced hlowered hrel).tailFrames
        (C.endsInMeet_releasedEnd hone u slot congr₁ natural₁ hplaced hlowered hrel hmeet) D =
      C.toGraphChoice.tailFrames hmeet D :=
  congrArg (fun φ ↦ φ.app L (S.toSimplex D))
    (GraphChoice.endFrames_congr (C := C.releasedEnd hone u slot congr₁ natural₁ hplaced hlowered
      hrel) _ C.toGraphChoice hmeet fun _ _ ↦
      GraphChoice.sourceTurn_congr rfl rfl)

/-- **The moves end before the starts**, when they end at the models of the chosen maps, their
parameters at the end of the moves are those of these maps and their values at the end are the
carried marks. -/
theorem isStartEnd_symmetrised (hp : (p : ℕ) ≤ m) (hR : R₀ a₀ = slopeMatrix p 1)
    {L : SimplexCategoryᵒᵖ} (D : S.Data L)
    (hframes : C.toGraphChoice.tailFrames hmeet D = u D)
    (he : ∀ x, IsMeetEndAt hone (C.ends D) (u D) x)
    (hvalue : ∀ x : ExtSimplex L.unop.len,
      (sourceLabel (C.source (fun _ ↦ 1) D) (C.point D) (C.point_mem (fun _ ↦ 1) D) x).1.1.2 =
        (markTwistAction k (m + 1)).act (timesEuclid (horizontalLift
          ((meetValue hone (u D) x.1).comp (axisShift (meetValue hone (u D) x.1)))))
          (shearRowMark p (meetValue hone (u D) x.1) v)) :
    ((C.releasedEnd hone u slot congr₁ natural₁ hplaced hlowered hrel).symmetrised hone
        (C.endsInMeet_releasedEnd hone u slot congr₁ natural₁ hplaced hlowered hrel hmeet)
        fun _ _ _ ↦ rfl).IsStartEnd hone v
      ((C.releasedEnd hone u slot congr₁ natural₁ hplaced hlowered hrel).endsInMeet_symmetrised hone
        (C.endsInMeet_releasedEnd hone u slot congr₁ natural₁ hplaced hlowered hrel hmeet)
        fun _ _ _ ↦ rfl) D (slot D) := by
  set Φ := C.releasedEnd hone u slot congr₁ natural₁ hplaced hlowered hrel
  have hΦ : Φ.EndsInMeet p fun i : s ↦ g i :=
    C.endsInMeet_releasedEnd hone u slot congr₁ natural₁ hplaced hlowered hrel hmeet
  have e := ((Φ.tailFrames_symmetrised hone hΦ (fun _ _ _ ↦ rfl) D).trans
    (C.tailFrames_releasedEnd hone u slot congr₁ natural₁ hplaced hlowered hrel hmeet D)).trans
      hframes
  refine ⟨fun x ↦ (he x).centre, fun x y y' ↦ ?_, ?_, fun x y ↦ ?_, fun x ↦ ?_⟩
  · dsimp only
    rw [e]
    simp only [GraphChoice.symmetrised, GraphChoice.replacePlane, GraphChoice.symmPlanes]
    rw [C.tailFrames_releasedEnd hone u slot congr₁ natural₁ hplaced hlowered hrel hmeet D, hframes]
    exact meetEndPlane_symm hone _ x y y'
  · rw [e]
    simp only [GraphChoice.symmetrised, GraphChoice.replacePlane, releasedEnd, loweredEnd,
      GraphChoice.releaseChoice, DualChoice.factorMove]
  · rw [e]
    refine ((C.height_factorMove_one _ _ (fun _ ↦ contDiff_const) (fun _ _ ↦ by positivity)
      (fun h ↦ ⟨congr₁ h, fun _ ↦ rfl⟩) (fun φ D ↦ ⟨natural₁ φ D, fun _ ↦ rfl⟩) hplaced
      hlowered D x y :).trans ?_)
    rw [(he x).centre, (he x).scale, hR, sub_zero]
    exact (meetStartHeight_mul_eq_model hp hone (u D) x (he x).framing
      (he x).product (he x).profile y).symm
  · rw [e]
    exact hvalue x

end DualChoice

end TangleGeneral.Higher

end
