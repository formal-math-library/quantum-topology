import Canon.TangleGeneral.Higher.Proofs.Birth.GraphZoom
import Canon.TangleGeneral.Higher.Proofs.Birth.NewReach
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightAxisData
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightStage

/-!
# Raising the weight at the end of a straight move

The end of a straight move, taken as the start of a straight move to its model with another weight,
moves through multiples of one model form over a constant profile, so the weight can pass margins
which later moves ask for.

## Main definitions

* `TangleGeneral.Higher.StraightFrame.raised F M`: **the frame which moves the weight to `M`.**
* `TangleGeneral.Higher.FrameChoice.raised`: **the straight stage which raises the weights.**

## Main results

* `TangleGeneral.Higher.IsStraightFrame.raised`: it is one of straight moves, for the same slopes.
* `TangleGeneral.Higher.StraightFrame.timedHeight_raised_zero`: it starts at the end.
* `TangleGeneral.Higher.SimplexData.Stage.IsReached.raised`: **the stage is reached.**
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

variable {k n i l : ℕ}

namespace StraightFrame

variable (F : StraightFrame k n i l)

/-- **The frame which moves the weight at the end to `M`**: the model as the start, its profile
staying. -/
def raised (M : (Fin (l + 1) → ℝ) → ℝ) : StraightFrame k n i l :=
  { F with
    axis := fun u ↦ dualRow (F.rows u) (Fin.last i)
    form := fun u ↦
      F.weight u • birthModelForm (F.scale u) (F.rows u) (dualRow (F.rows u) (Fin.last i))
    profile := F.model
    weight := M }

/-- **It starts at the end of the move.** -/
theorem timedHeight_raised_zero (M : (Fin (l + 1) → ℝ) → ℝ) (ax : Fin (k + n))
    (y : Fin (k + n) → ℝ) (s : ExtSimplex l) :
    (F.raised M).timedHeight ax (fun _ ↦ 0) (y, s.1) =
      F.timedHeight ax (fun _ ↦ 1) (y, s.1) := by
  rw [timedHeight_zero, timedHeight_one]
  rfl

/-- It depends at each parameter on the fields and the weight there alone. -/
theorem raised_fixed_congr {m : ℕ} {F : StraightFrame k n i l} {F' : StraightFrame k n i m}
    {M : (Fin (l + 1) → ℝ) → ℝ} {M' : (Fin (m + 1) → ℝ) → ℝ} {u : Fin (l + 1) → ℝ}
    {u' : Fin (m + 1) → ℝ} (hF : F.fixed u = F'.fixed u') (hM : M u = M' u') :
    (F.raised M).fixed u = (F'.raised M').fixed u' := by
  rw [show (F.raised M).fixed u = (F.fixed u).raised fun _ ↦ M u from rfl,
    show (F'.raised M').fixed u' = (F'.fixed u').raised fun _ ↦ M' u' from rfl, hF, hM]

end StraightFrame

/-- **The frame is one of straight moves, for the same slopes.** -/
theorem IsStraightFrame.raised {ι : Type*} [Fintype ι]
    {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
    {F : StraightFrame k n i l} (h : IsStraightFrame R F) {M : (Fin (l + 1) → ℝ) → ℝ}
    (hM : ContDiff ℝ ∞ M) (hpos : ∀ u, 0 < M u) : IsStraightFrame R (F.raised M) :=
  have hone : ∀ u, straightPathAxis (F.rows u) (F.axis u) (pieceClock 1 1) =
      dualRow (F.rows u) (Fin.last i) ∧ F.formAt 1 u =
        F.weight u • birthModelForm (F.scale u) (F.rows u) (dualRow (F.rows u) (Fin.last i)) :=
    fun u ↦ by
      rw [pieceClock_one (by norm_num), (straightPath_one 0 0 (F.rows u) (F.axis u) 0).1]
      exact ⟨rfl, by simp [StraightFrame.formAt, pieceClock_one, (straightPath_one _ _ _ _ _).2]⟩
  have hmem := fun u ↦ (hone u).1 ▸ (hone u).2 ▸ h.straightPath_mem 1 u
  have hrow : ∀ u, dualRow (F.rows u) (Fin.last i) ≠ 0 := fun u e ↦ by
    simpa [e] using congrFun (mulVec_dualRow (h.isUnit_det u) (Fin.last i)) (Fin.last i)
  { h with
    contDiff_axis := fun a ↦ contDiff_iff_contDiffAt.2 fun u ↦
      contDiffAt_dualRow (fun a b ↦ (h.contDiff_rows a b).contDiffAt) (h.isUnit_det u) _ a
    contDiff_form := fun a b ↦ by
      have e : ContDiff ℝ ∞ fun u ↦ F.formAt 1 u a b := contDiff_iff_contDiffAt.2 fun u ↦
        contDiffAt_straightPathForm h.contDiff_scale.contDiffAt h.contDiff_weight.contDiffAt
          contDiffAt_const contDiffAt_const (fun a b ↦ (h.contDiff_rows a b).contDiffAt)
          (fun a ↦ (h.contDiff_axis a).contDiffAt) (fun a b ↦ (h.contDiff_form a b).contDiffAt)
          (h.isUnit_det u) (h.axis_span u) (h.axis_dual u) (pieceClock_mem 1 _) a b
      exact (funext fun u ↦ congrFun (congrFun (hone u).2 a) b :
        (fun u ↦ F.formAt 1 u a b) = _) ▸ e
    contDiff_profile := h.contDiff_model
    contDiff_weight := hM
    axis_span := fun u ↦ rowProjection_mulVec_dualRow (h.isUnit_det u) _
    axis_dual := fun u ↦ (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _).lt_of_ne
      (Ne.symm (mt dotProduct_self_eq_zero.1 (hrow u)))
    axis_rise := fun u a ↦ ((hmem u).1 a).2.1
    isAligned := fun u ↦ (hmem u).2.1
    isSlopeForm := fun u a ↦ (hmem u).2.2 a
    weight_pos := hpos
    inflected := fun u ↦
      let ⟨x₀, _, h₂, _⟩ := h.inflected u
      ⟨x₀, h₂, h₂, Iff.rfl⟩ }

section Stage

variable {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d).Subcomplex}
  {S : SimplexData (Z : SSet)} {ι : Type} [Fintype ι] {ax : Fin (k + n)}
  {R : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  (C : FrameChoice S ax R) (M : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ℝ)
  (hM : ∀ {L} (D : S.Data L), ContDiff ℝ ∞ (M D)) (hpos : ∀ {L} (D : S.Data L) u, 0 < M D u)
  (hcongr : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' →
    ∀ s : ExtSimplex L.unop.len, M D s.1 = M D' s.1)
  (hnat : ∀ {L L'} (f : L ⟶ L') (D : S.Data L) (s : ExtSimplex L'.unop.len),
    M (S.comap f D) s.1 = M D (ExtSimplex.map f.unop.toOrderHom s).1)
  (hplaced : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
    IsPlanePlaced (C.frame D).centre (C.frame D).plane
      (((C.frame D).raised (M D)).timedHeight ax w) (C.intervals D))
  (hmem : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
    frameGraph ((C.isStraightFrame D).raised (hM D) (hpos D)) (hplaced w D) C.action (C.source D)
      (C.point D) (C.point_mem D) (C.isSource D) ∈ Z.obj L)

/-- **The straight stage which raises the weights at the end**, over the intervals and sources of
the one before. -/
def FrameChoice.raised : FrameChoice S ax R where
  frame D := (C.frame D).raised (M D)
  intervals := C.intervals
  source := C.source
  point := C.point
  point_mem := C.point_mem
  isStraightFrame D := (C.isStraightFrame D).raised (hM D) (hpos D)
  action := C.action
  isSource := C.isSource
  placed := hplaced
  mem := hmem
  congr h :=
    let ⟨hI, hs, hp⟩ := C.congr h
    ⟨hI, hs, fun s ↦ ⟨(hp s).1, StraightFrame.raised_fixed_congr (hp s).2 (hcongr h s)⟩⟩
  natural f D :=
    let ⟨hI, hs, hp⟩ := C.natural f D
    ⟨hI, hs, fun s ↦ ⟨(hp s).1, StraightFrame.raised_fixed_congr (hp s).2 (hnat f D s)⟩⟩

/-- **Raising the weights keeps reached deformations.** -/
theorem SimplexData.Stage.IsReached.raised {f₀ : S.Stage}
    (hreach : SimplexData.Stage.IsReached f₀ C.straightStage) :
    SimplexData.Stage.IsReached f₀
      (C.raised M hM hpos hcongr hnat hplaced hmem).straightStage :=
  hreach.step fun L D ↦ by
    refine (C.toGraphChoice.toSimplex_stage _ D).trans ?_
    refine (GraphChoice.graph_eq_graph (C := C.toGraphChoice)
      (C' := (C.raised M hM hpos hcongr hnat hplaced hmem).toGraphChoice) rfl rfl rfl rfl
      fun s ↦ ⟨rfl, rfl, rfl, fun y ↦ ?_⟩).trans
        ((C.raised M hM hpos hcongr hnat hplaced hmem).toGraphChoice.toSimplex_stage _ D).symm
    exact ((C.frame D).timedHeight_raised_zero (M D) ax y s).symm

end Stage

end TangleGeneral.Higher

end
