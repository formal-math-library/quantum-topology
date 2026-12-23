import Canon.TangleGeneral.Higher.Proofs.Birth.DualStage
import Canon.TangleGeneral.Higher.Proofs.Birth.NewReach
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.DualWalls
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.InStage
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.OutStage

/-!
# Walls in after a move of framings

At the time one the graphs of a move of framings are those of one frame, whose profile is that of
the end.  So their intervals move in to given ones, when at each parameter the member of the move
at the time one is between walls at the three corners of the move, and this deformation starts
where that of the move ends.

## Main definitions

* `TangleGeneral.Higher.GraphChoice.heldEnd`: graphs held at the time one.
* `TangleGeneral.Higher.DualChoice.inMove`: **walls in after the move.**

## Main results

* `TangleGeneral.Higher.IsDualEnds.isPlanePlaced_wallsIn`: the graphs are placed on the way in.
* `TangleGeneral.Higher.SimplexData.Stage.IsReached.wallsIn`: **one more deformation.**
-/

open CategoryTheory Simplicial Opposite Matrix Set HigherBord HigherTangle
open TangleGeneral.Continuous (Plane markProj)
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open scoped ContDiff unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i : ℕ} {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d).Subcomplex}
  {S : SimplexData (Z : SSet)} {ax : Fin (k + n)}

/-- **Chosen graphs held at the time one.** -/
def GraphChoice.heldEnd (C : GraphChoice S ax) : GraphChoice S ax where
  intervals _ D := C.intervals (fun _ ↦ 1) D
  centre _ D := C.centre (fun _ ↦ 1) D
  plane _ D := C.plane (fun _ ↦ 1) D
  height _ D := C.height (fun _ ↦ 1) D
  source _ D := C.source (fun _ ↦ 1) D
  point := C.point
  point_mem _ D := C.point_mem (fun _ ↦ 1) D
  isPlaneField _ D := C.isPlaneField _ D
  contDiff_centre _ D := C.contDiff_centre _ D
  contDiff_height _ D := C.contDiff_height _ D
  placed _ D := C.placed _ D
  action := C.action
  share _ D := C.share (fun _ ↦ 1) D
  isSource _ D := C.isSource _ D
  mem _ D := C.mem _ D
  congr _ _ _ h := C.congr (fun _ ↦ 1) h
  natural f _ D := C.natural f (fun _ ↦ 1) D
  share_congr _ _ _ h := C.share_congr (fun _ ↦ 1) h
  share_natural f _ D := C.share_natural f (fun _ ↦ 1) D

/-- **A move of the intervals of held graphs starts at their end**, when it starts at their
intervals. -/
theorem IntervalMove.toSimplex_heldEnd_zero {C : GraphChoice S ax} (M : IntervalMove C.heldEnd)
    {L : SimplexCategoryᵒᵖ} (D : S.Data L)
    (h : M.intervals (fun _ ↦ 0) D = C.intervals (fun _ ↦ 1) D) :
    S.toSimplex (C.stage.deform (fun _ ↦ 1) D) =
      S.toSimplex (M.toGraphChoice.stage.deform (fun _ ↦ 0) D) := by
  rw [GraphChoice.toSimplex_stage, GraphChoice.toSimplex_stage]
  exact Subtype.ext <| planeGraphLabelled_congr
    (hU := fun q ↦ C.isSource (fun _ ↦ 1) D q.1.2) (hU' := fun q ↦ C.isSource (fun _ ↦ 1) D q.1.2)
    (planeGraphBordism_congr _ _ _ _ _ _ _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) h.symm)
    rfl rfl rfl

namespace IsDualEnds

variable {l : ℕ} {ι : Type*} [Fintype ι] {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} {a₀ : ι}
  {D : DualEnds k n i l}

/-- At the time one the profile is that of the end. -/
theorem profile_timedFrame_one (D : DualEnds k n i l) (s : ExtSimplex l) (Y : ℝ) :
    (D.timedFrame R₀ a₀ fun _ ↦ 1).profile (Y, s.1) = D.endProfile (Y, s.1) := by
  simp [DualEnds.timedFrame, DualFields.frame, DualEnds.fieldsAt, DualEnds.baseFields,
    DualEnds.formClock, StraightFrame.moveTime, acrossScale_one,
    pieceClock_one (show 1 ≤ 2 by norm_num)]

variable (h : IsDualEnds R₀ a₀ D) (hax : (ax : ℕ) + 1 = k + n) (hn : 0 < n)
  (hR₀ : ∀ (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
    (r : ℕ) = k + n + a - (i + 1) → ∀ y, (R₀ a₀ *ᵥ y) a = y r)

/-- **The graphs are placed on the way in**, when at each parameter the member at the time one is
between walls over the far intervals with either last times and over the given ones, these being
inwards. -/
theorem isPlanePlaced_wallsIn {p : Fin (n + 1)} {K : Fin (k + (n + 1)) → SimplexCategory}
    (w : Fin (l + 1) → ℝ) {J₀ J₁ : ∀ a, IntSimplex (K a).len l}
    (hwalls : ∀ t, ∃ (side : ∀ a, Fin ((K a).len + 1) → Bool) (B₀ B : WallBudget),
      let M := (h.saddlePath hax hn hR₀).member (t, 1) (fun a b ↦ (J₁ a).a b t)
        fun a b ↦ (J₁ a).b b t
      let lo := Function.update (fun a b ↦ (J₀ a).a b t) (Fin.last (k + n))
        fun b ↦ (J₁ (Fin.last (k + n))).a b t
      let hi := Function.update (fun a b ↦ (J₀ a).b b t) (Fin.last (k + n))
        fun b ↦ (J₁ (Fin.last (k + n))).b b t
      let far : BoxMember k n fun a ↦ (K a).len :=
        { M with lo := fun a b ↦ (J₀ a).a b t, hi := fun a b ↦ (J₀ a).b b t }
      let mid : BoxMember k n fun a ↦ (K a).len := { M with lo := lo, hi := hi }
      (IsWalled p side B far ∧ IsWalledFold side far) ∧
        (IsWalled p side B mid ∧ IsWalledFold side mid) ∧
          (IsWalled p side B₀ M ∧ IsWalledFold side M) ∧
            IsOutward side M.lo M.hi lo hi ∧ B.left ≤ B₀.left ∧ B₀.right ≤ B.right) :
    IsPlanePlaced (D.timedFrame R₀ a₀ fun _ ↦ 1).centre (D.timedFrame R₀ a₀ fun _ ↦ 1).plane
      ((D.timedFrame R₀ a₀ fun _ ↦ 1).timedHeight ax fun _ ↦ 0) (inIntervals p J₀ J₁ w) :=
  h.isPlanePlaced_of_walled hax hn hR₀ (p := p) (DualEnds.contDiff_moveTime _)
    (fun s ↦ by simp [StraightFrame.moveTime, acrossScale_one]) _ fun s ↦ by
    obtain ⟨side, B₀, B, hfar, hmid, hend, ho, hwin⟩ := hwalls s
    obtain ⟨B', hB, hB'⟩ :=
      exists_isWalled_inIntervals (p := p) (w := w) hfar hmid hend ho hwin
    have e : (⟨StraightFrame.moveTime (fun _ ↦ 1) s.1,
        by simp [StraightFrame.moveTime, acrossScale_one]⟩ : I) = 1 :=
      Subtype.ext (by simp [StraightFrame.moveTime, acrossScale_one])
    rw [e]
    exact ⟨side, B', hB, hB'⟩

end IsDualEnds

namespace DualChoice

variable {ι : Type} [Fintype ι] {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} {a₀ : ι}
  (C : DualChoice S ax R₀ a₀) (p : Fin (n + 1))
  (J₁ : ∀ {L}, S.Data L → ∀ a, IntSimplex (d.unop a).len L.unop.len)
  (congr₁ : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → J₁ D = J₁ D')
  (natural₁ : ∀ {L L'} (f : L ⟶ L') (D : S.Data L),
    J₁ (S.comap f D) = fun a ↦ (J₁ D a).spatial f.unop.toOrderHom)
  (hplaced : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
    IsPlanePlaced ((C.ends D).timedFrame R₀ a₀ fun _ ↦ 1).centre
      ((C.ends D).timedFrame R₀ a₀ fun _ ↦ 1).plane
      (((C.ends D).timedFrame R₀ a₀ fun _ ↦ 1).timedHeight ax fun _ ↦ 0)
      (inIntervals p (C.intervals D) (J₁ D) w))
  (hmem : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
    dualGraph (C.isDualEnds D) C.action (hplaced w D) (C.source (fun _ ↦ 1) D) (C.point D)
      (C.point_mem _ D) (C.isSource _ D) ∈ Z.obj L)

/-- **Walls in after the move**: the intervals move in to the given ones over the graphs at the
time one. -/
def inMove : IntervalMove C.toGraphChoice.heldEnd where
  intervals w D := inIntervals p (C.intervals D) (J₁ D) w
  placed w D := hplaced w D
  mem w D := hmem w D
  congr w _ _ h := by rw [(C.congr h).1, congr₁ h]
  natural f w D := by
    rw [(C.natural f D).1, natural₁ f D]
    exact inIntervals_spatial p (C.intervals D) (J₁ D) w f.unop.toOrderHom

/-- **Walls in end at the given intervals.** -/
theorem intervals_inMove_one {L : SimplexCategoryᵒᵖ} (D : S.Data L) :
    (C.inMove p J₁ congr₁ natural₁ hplaced hmem).intervals (fun _ ↦ 1) D = J₁ D :=
  inIntervals_one p _ _

/-- **Walls in keep reached deformations.** -/
theorem _root_.TangleGeneral.Higher.SimplexData.Stage.IsReached.wallsIn {f₀ : S.Stage}
    (hreach : SimplexData.Stage.IsReached f₀ C.dualStage) :
    SimplexData.Stage.IsReached f₀
      (C.inMove p J₁ congr₁ natural₁ hplaced hmem).toGraphChoice.stage :=
  hreach.step fun _ D ↦
    (C.inMove p J₁ congr₁ natural₁ hplaced hmem).toSimplex_heldEnd_zero D
      (inIntervals_zero p _ _)

end DualChoice

end TangleGeneral.Higher
