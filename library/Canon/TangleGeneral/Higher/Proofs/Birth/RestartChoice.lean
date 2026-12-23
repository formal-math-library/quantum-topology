import Canon.TangleGeneral.Higher.Proofs.Birth.DualStart

/-!
# The straight move before a move of framings

The starts of moves of dual framings chosen for the data of a part give frames restarted at them
from models with factors on the rows, for slopes restricted by projections orthogonal for the
products at the start.  These frames, over the intervals and the sources at the time zero of the
moves, are a choice of frames, whose straight stage ends where the stage of the moves starts.  As
it reads the starts alone, it is natural as soon as the scales and factors are.

## Main definitions

* `TangleGeneral.Higher.DualChoice.restartFrameAt`: the frames.
* `TangleGeneral.Higher.DualChoice.restartChoice`: **the choice of frames.**

## Main results

* `TangleGeneral.Higher.DualEnds.fieldsAt_zero_eq`: the fields at the time zero.
* `TangleGeneral.Higher.IsDualEnds.isStraightFrame_restart`: the hypotheses of straight moves.
* `TangleGeneral.Higher.DualChoice.graph_restartChoice_one`: **the join.**
* `TangleGeneral.Higher.SimplexData.Stage.IsReached.restartDual`: **so the move is reached.**
-/

open CategoryTheory Opposite Matrix Set HigherBord HigherTangle
open TangleGeneral.Continuous (Plane markProj)
open TangleGeneral.Labels (pathStart Labelled)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i l : ℕ} {ι : Type} [Fintype ι]
  {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} {a₀ : ι} {E : DualEnds k n i l}

/-- **The fields at the time zero have the rows and the product of the start.** -/
theorem DualEnds.fieldsAt_zero_eq (h : IsDualEnds R₀ a₀ E) (u : Fin (l + 1) → ℝ) :
    (E.fieldsAt (fun _ ↦ 0) R₀ a₀).rows u = E.startRows u ∧
      (E.fieldsAt (fun _ ↦ 0) R₀ a₀).splitForm u = E.startProduct u := by
  have hB := rowsPath_zero (E := R₀ a₀) (L₁ := E.endFraming u) (h.rows_framing u)
  have hsplit := splitProduct_eq_self (q := E.startProduct u) (h.rows_framing u)
    (by simpa [conjTranspose_eq_transpose_of_trivial] using (h.posDef_start u).1.eq)
    (h.start_orth u)
  simp only [DualEnds.fieldsAt, DualEnds.baseFields, DualEnds.rowClock, DualFields.splitForm,
    pieceClock_zero, dualFramingPath_zero, hB, sub_zero, one_smul, zero_smul, add_zero]
  exact ⟨trivial, hsplit⟩

/-- **The frame restarted at a start is one of straight moves**, for a projection orthogonal for
its product which keeps its rows and a scale allowed by the restricted slopes over the factors. -/
theorem IsDualEnds.isStraightFrame_restart (h : IsDualEnds R₀ a₀ E)
    {σ : (Fin (l + 1) → ℝ) → ℝ} {e : (Fin (l + 1) → ℝ) → Fin (i + 1) → ℝ}
    {P : (Fin (l + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
    (hσ : ContDiff ℝ ∞ σ) (hσ₀ : ∀ u, 0 < σ u) (he : ContDiff ℝ ∞ e) (he₀ : ∀ u b, 0 < e u b)
    (hP : ∀ u, P u * P u = P u ∧ (P u)ᵀ * E.startProduct u = E.startProduct u * P u ∧
      E.startRows u * P u = E.startRows u)
    (hsmall : ∀ u, σ u ≤ slopeScale
      (fun a ↦ diagonal (e u)⁻¹ * (R₀ a * P u * orthoBasis (E.startProduct u)))
      (diagonal (e u) * (E.startRows u * orthoBasis (E.startProduct u)))) :
    IsStraightFrame ((E.fieldsAt (fun _ ↦ 0) R₀ a₀).restrictedSlopes R₀ P)
      ((E.fieldsAt (fun _ ↦ 0) R₀ a₀).restartFrame σ e) :=
  (h.isDualFields_fieldsAt _ contDiff_const).isStraightFrame_restartFrame (fun u ↦ (hP u).1)
    (fun u ↦ by rw [(DualEnds.fieldsAt_zero_eq h u).2]; exact (hP u).2.1)
    (fun u ↦ by rw [(DualEnds.fieldsAt_zero_eq h u).1]; exact (hP u).2.2)
    hσ hσ₀ (contDiff_pi.1 he) he₀ fun u ↦ by
      simpa only [DualFields.restrictedSlopes, DualFields.readRows,
        (DualEnds.fieldsAt_zero_eq h u).1, (DualEnds.fieldsAt_zero_eq h u).2] using hsmall u

variable {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d).Subcomplex}
  {S : SimplexData (Z : SSet)} {ax : Fin (k + n)}

namespace DualChoice

variable (C : DualChoice S ax R₀ a₀)
  (σ : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ℝ)
  (e : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → Fin (i + 1) → ℝ)
  (P : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (k + n)) ℝ)

/-- **The frames restarted at the starts of the moves.** -/
def restartFrameAt {L : SimplexCategoryᵒᵖ} (D : S.Data L) : StraightFrame k n i L.unop.len :=
  ((C.ends D).fieldsAt (fun _ ↦ 0) R₀ a₀).restartFrame (σ D) (e D)

variable
  (hσ : ∀ {L} (D : S.Data L), ContDiff ℝ ∞ (σ D) ∧ ∀ u, 0 < σ D u)
  (he : ∀ {L} (D : S.Data L), ContDiff ℝ ∞ (e D) ∧ ∀ u b, 0 < e D u b)
  (hP : ∀ {L} (D : S.Data L) u, P D u * P D u = P D u ∧
    (P D u)ᵀ * (C.ends D).startProduct u = (C.ends D).startProduct u * P D u ∧
    (C.ends D).startRows u * P D u = (C.ends D).startRows u)
  (hsmall : ∀ {L} (D : S.Data L) u, σ D u ≤ slopeScale
    (fun a ↦ diagonal (e D u)⁻¹ * (R₀ a * P D u * orthoBasis ((C.ends D).startProduct u)))
    (diagonal (e D u) * ((C.ends D).startRows u * orthoBasis ((C.ends D).startProduct u))))
  (hcongr : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' →
    ∀ s : ExtSimplex L.unop.len, σ D s.1 = σ D' s.1 ∧ e D s.1 = e D' s.1)
  (hnat : ∀ {L L'} (f : L ⟶ L') (D : S.Data L) (s : ExtSimplex L'.unop.len),
    σ (S.comap f D) s.1 = σ D (ExtSimplex.map f.unop.toOrderHom s).1 ∧
      e (S.comap f D) s.1 = e D (ExtSimplex.map f.unop.toOrderHom s).1)
  (hplaced : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
    IsPlanePlaced (C.restartFrameAt σ e D).centre (C.restartFrameAt σ e D).plane
      ((C.restartFrameAt σ e D).timedHeight ax w) (C.intervals D))
  (hmem : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
    frameGraph ((C.isDualEnds D).isStraightFrame_restart (hσ D).1 (hσ D).2 (he D).1 (he D).2
      (hP D) (hsmall D)) (hplaced w D) C.action (C.source (fun _ ↦ 0) D) (C.point D)
      (C.point_mem (fun _ ↦ 0) D) (C.isSource (fun _ ↦ 0) D) ∈ Z.obj L)

omit hσ he hP hsmall hcongr hnat hplaced hmem in
/-- Starts, scales and factors equal at two parameters give one frame there. -/
theorem restartFrameAt_fixed {L L' : SimplexCategoryᵒᵖ} {D : S.Data L} {D' : S.Data L'}
    {u : Fin (L.unop.len + 1) → ℝ} {u' : Fin (L'.unop.len + 1) → ℝ}
    (h : (C.ends D).fixed u = (C.ends D').fixed u') (hσe : σ D u = σ D' u' ∧ e D u = e D' u') :
    (C.restartFrameAt σ e D).fixed u = (C.restartFrameAt σ e D').fixed u' := by
  have he' : ∀ {o : ℕ} (E : DualEnds k n i o) ρ t v, ((E.fieldsAt (fun _ ↦ 0) R₀ a₀).restartFrame
      ρ t).fixed v = (((E.fixed v).fieldsAt (fun _ ↦ 0) R₀ a₀).restartFrame (fun _ ↦ ρ v)
        fun _ ↦ t v).fixed 0 := fun _ _ _ _ ↦ rfl
  rw [restartFrameAt, restartFrameAt, he', he', h, hσe.1, hσe.2]
  rfl

/-- **The choice of frames before the moves.** -/
def restartChoice : FrameChoice S ax fun D ↦
    ((C.ends D).fieldsAt (fun _ ↦ 0) R₀ a₀).restrictedSlopes R₀ (P D) where
  frame := C.restartFrameAt σ e
  intervals := C.intervals
  source := C.source (fun _ ↦ 0)
  point := C.point
  point_mem := C.point_mem (fun _ ↦ 0)
  isStraightFrame D := (C.isDualEnds D).isStraightFrame_restart (hσ D).1 (hσ D).2 (he D).1
    (he D).2 (hP D) (hsmall D)
  action := C.action
  isSource := C.isSource (fun _ ↦ 0)
  placed := hplaced
  mem := hmem
  congr h := by
    obtain ⟨hI, hs, hp⟩ := C.congr h
    exact ⟨hI, hs _, fun s ↦ ⟨(hp s).1, C.restartFrameAt_fixed σ e (hp s).2 (hcongr h s)⟩⟩
  natural f D := by
    obtain ⟨hI, hs, hp⟩ := C.natural f D
    exact ⟨hI, hs (fun _ ↦ 0), fun s ↦
      ⟨(hp s).1, C.restartFrameAt_fixed σ e (hp s).2 (hnat f D s)⟩⟩

/-- **The straight move ends where the move of framings starts.** -/
theorem graph_restartChoice_one {L : SimplexCategoryᵒᵖ} (D : S.Data L) :
    (C.restartChoice σ e P hσ he hP hsmall hcongr hnat hplaced hmem).toGraphChoice.graph
        (fun _ ↦ 1) D =
      C.toGraphChoice.graph (fun _ ↦ 0) D :=
  FrameChoice.graph_one_eq_dual_zero _ C D rfl rfl rfl (fun _ ↦ rfl) fun _ ↦ rfl

end DualChoice

/-- **So through it the move of framings is reached.** -/
theorem SimplexData.Stage.IsReached.restartDual {f₀ last : S.Stage}
    (hreach : SimplexData.Stage.IsReached f₀ last) (C : DualChoice S ax R₀ a₀)
    (σ e P hσ he hP hsmall hcongr hnat hplaced hmem)
    (hlast : ∀ (L : SimplexCategoryᵒᵖ) (D : S.Data L),
      S.toSimplex (last.deform (fun _ ↦ 1) D) = (C.restartChoice σ e P hσ he hP hsmall hcongr hnat
        hplaced hmem).toGraphChoice.graph (fun _ ↦ 0) D) :
    SimplexData.Stage.IsReached f₀ C.dualStage :=
  let F := C.restartChoice σ e P hσ he hP hsmall hcongr hnat hplaced hmem
  (hreach.step (g := F.straightStage) fun L D ↦
    (hlast L D).trans (F.toGraphChoice.toSimplex_stage _ D).symm).step fun _ D ↦
      ((F.toGraphChoice.toSimplex_stage _ D).trans
        (C.graph_restartChoice_one σ e P hσ he hP hsmall hcongr hnat hplaced hmem D)).trans
          (C.toSimplex_dualStage _ D).symm

end TangleGeneral.Higher

end
