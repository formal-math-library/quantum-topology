import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossScale
import Canon.TangleGeneral.Higher.Proofs.Birth.PlaneGraph
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightPath

/-!
# Frames of straight moves of births

A straight member of a birth is given at each parameter by a point of its axis, its plane,
coordinates of all horizontal vectors in which the product of the marks is the standard one, and
in these the rows of its framing, its axis, its form across the axis and its profile; the model
has a scale, a weight and a profile of its own.  These fields need no coordinates on the plane, so
they are pulled back along maps of vertices, and the straight path gives from them one height on
all horizontal coordinates at every time, which is smooth, starts at the given member and
commutes with the pullback.

## Main definitions

* `TangleGeneral.Higher.StraightFrame`: the fields.
* `TangleGeneral.Higher.IsStraightFrame ax R F`: their hypotheses.
* `TangleGeneral.Higher.StraightFrame.timedHeight ax F w`: the heights on the way.

## Main results

* `TangleGeneral.Higher.IsStraightFrame.straightPath_mem`: the classes are kept.
* `TangleGeneral.Higher.IsStraightFrame.contDiff_timedHeight`: smoothness.
-/

open Matrix Set HigherBord
open scoped ContDiff

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i l m : ℕ}

/-- **The fields of a straight move** of births. -/
structure StraightFrame (k n i l : ℕ) where
  /-- The points of the axes. -/
  centre : (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ
  /-- The planes. -/
  plane : (Fin (l + 1) → ℝ) → (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)
  /-- The coordinates of horizontal vectors. -/
  read : (Fin (l + 1) → ℝ) → (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)
  /-- The vectors with given coordinates. -/
  lift : (Fin (l + 1) → ℝ) → (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)
  /-- The rows of the framings, in the coordinates. -/
  rows : (Fin (l + 1) → ℝ) → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ
  /-- The axes. -/
  axis : (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ
  /-- The forms across them. -/
  form : (Fin (l + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (k + n)) ℝ
  /-- The profiles. -/
  profile : ℝ × (Fin (l + 1) → ℝ) → ℝ
  /-- The profiles at the end. -/
  model : ℝ × (Fin (l + 1) → ℝ) → ℝ
  /-- The scales of the models. -/
  scale : (Fin (l + 1) → ℝ) → ℝ
  /-- Their weights. -/
  weight : (Fin (l + 1) → ℝ) → ℝ

namespace StraightFrame

/-- The fields pulled back along a map of vertices. -/
def spatial (F : StraightFrame k n i l) (f : Fin (m + 1) → Fin (l + 1)) :
    StraightFrame k n i m where
  centre := F.centre ∘ ExtSimplex.pushforward f
  plane := F.plane ∘ ExtSimplex.pushforward f
  read := F.read ∘ ExtSimplex.pushforward f
  lift := F.lift ∘ ExtSimplex.pushforward f
  rows := F.rows ∘ ExtSimplex.pushforward f
  axis := F.axis ∘ ExtSimplex.pushforward f
  form := F.form ∘ ExtSimplex.pushforward f
  profile z := F.profile (z.1, ExtSimplex.pushforward f z.2)
  model z := F.model (z.1, ExtSimplex.pushforward f z.2)
  scale := F.scale ∘ ExtSimplex.pushforward f
  weight := F.weight ∘ ExtSimplex.pushforward f

/-- The fields at one parameter. -/
def fixed (F : StraightFrame k n i l) (u : Fin (l + 1) → ℝ) : StraightFrame k n i 0 where
  centre _ := F.centre u
  plane _ := F.plane u
  read _ := F.read u
  lift _ := F.lift u
  rows _ := F.rows u
  axis _ := F.axis u
  form _ := F.form u
  profile z := F.profile (z.1, u)
  model z := F.model (z.1, u)
  scale _ := F.scale u
  weight _ := F.weight u

/-- The time of a straight move at times `w` of the vertices. -/
def moveTime (w u : Fin (l + 1) → ℝ) : ℝ :=
  1 - acrossScale w u

/-- The form at a time. -/
def formAt (F : StraightFrame k n i l) (τ : ℝ) (u : Fin (l + 1) → ℝ) :
    Matrix (Fin (k + n)) (Fin (k + n)) ℝ :=
  straightPathForm (F.scale u) (F.weight u) (F.rows u) (F.axis u) (F.form u) (pieceClock 0 τ)
    (pieceClock 1 τ)

/-- The profile at a time. -/
def profileAt (F : StraightFrame k n i l) (τ X : ℝ) (u : Fin (l + 1) → ℝ) : ℝ :=
  (1 - pieceClock 2 τ) * F.profile (X, u) + pieceClock 2 τ * F.model (X, u)

/-- **The height at the times `w`** on all horizontal coordinates, with `ax` that of the axis. -/
def timedHeight (ax : Fin (k + n)) (F : StraightFrame k n i l) (w : Fin (l + 1) → ℝ)
    (q : (Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ)) : ℝ :=
  F.profileAt (moveTime w q.2) (q.1 ax) q.2 +
    1 / 2 * (F.read q.2 (q.1 - F.centre q.2) ⬝ᵥ
      F.formAt (moveTime w q.2) q.2 *ᵥ F.read q.2 (q.1 - F.centre q.2))

/-- Equal fields at two parameters and equal times there give equal heights there. -/
theorem timedHeight_congr {F : StraightFrame k n i l} {F' : StraightFrame k n i m}
    {u : Fin (l + 1) → ℝ} {u' : Fin (m + 1) → ℝ} {w : Fin (l + 1) → ℝ} {w' : Fin (m + 1) → ℝ}
    (h : F.fixed u = F'.fixed u') (hw : moveTime w u = moveTime w' u') (ax : Fin (k + n))
    (y : Fin (k + n) → ℝ) : F.timedHeight ax w (y, u) = F'.timedHeight ax w' (y, u') := by
  have e₁ : F.centre u = F'.centre u' := congrArg (fun G ↦ G.centre 0) h
  have e₂ : F.rows u = F'.rows u' := congrArg (fun G ↦ G.rows 0) h
  have e₃ : F.axis u = F'.axis u' := congrArg (fun G ↦ G.axis 0) h
  have e₄ : F.form u = F'.form u' := congrArg (fun G ↦ G.form 0) h
  have e₅ : F.scale u = F'.scale u' := congrArg (fun G ↦ G.scale 0) h
  have e₆ : F.weight u = F'.weight u' := congrArg (fun G ↦ G.weight 0) h
  have e₇ : F.profile (y ax, u) = F'.profile (y ax, u') :=
    congrArg (fun G ↦ G.profile (y ax, 0)) h
  have e₈ : F.model (y ax, u) = F'.model (y ax, u') := congrArg (fun G ↦ G.model (y ax, 0)) h
  have e₉ : F.read u = F'.read u' := congrArg (fun G ↦ G.read 0) h
  simp only [timedHeight, profileAt, formAt, hw, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉]

/-- At the time zero the height is that of the given member. -/
theorem timedHeight_zero (ax : Fin (k + n)) (F : StraightFrame k n i l) (y : Fin (k + n) → ℝ)
    (s : ExtSimplex l) :
    F.timedHeight ax (fun _ ↦ 0) (y, s.1) = F.profile (y ax, s.1) +
      1 / 2 * (F.read s.1 (y - F.centre s.1) ⬝ᵥ
        F.form s.1 *ᵥ F.read s.1 (y - F.centre s.1)) := by
  simp [timedHeight, moveTime, acrossScale_zero, profileAt, formAt, pieceClock_zero,
    (straightPath_zero _ _ _ _ _ _).2]

/-- **At the time one it is the model** over the dual vector of the last row. -/
theorem timedHeight_one (ax : Fin (k + n)) (F : StraightFrame k n i l) (y : Fin (k + n) → ℝ)
    (s : ExtSimplex l) :
    F.timedHeight ax (fun _ ↦ 1) (y, s.1) = F.model (y ax, s.1) +
      1 / 2 * (F.read s.1 (y - F.centre s.1) ⬝ᵥ
        (F.weight s.1 • birthModelForm (F.scale s.1) (F.rows s.1)
          (dualRow (F.rows s.1) (Fin.last i))) *ᵥ F.read s.1 (y - F.centre s.1)) := by
  simp [timedHeight, moveTime, acrossScale_one, profileAt, formAt, pieceClock_one,
    (straightPath_one _ _ _ _ _).2]

end StraightFrame

/-- **The hypotheses of a straight move**, for slopes `R`: smooth fields, planes which hold the
span, allowed aligned forms killing the axes in the cones, small scales and profiles with one
inflection, the slopes there both positive or neither. -/
structure IsStraightFrame {ι : Type*} [Fintype ι]
    (R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ)
    (F : StraightFrame k n i l) : Prop where
  /-- The centres are smooth. -/
  contDiff_centre : ContDiff ℝ ∞ F.centre
  /-- The planes form a field. -/
  isPlaneField : IsPlaneField F.plane
  /-- The coordinates are smooth. -/
  contDiff_read : ContDiff ℝ ∞ F.read
  /-- They are those of the lifted vectors. -/
  read_lift : ∀ u x, F.read u (F.lift u x) = x
  /-- And determine the vectors. -/
  lift_read : ∀ u y, F.lift u (F.read u y) = y
  /-- The rows are smooth. -/
  contDiff_rows : ∀ a b, ContDiff ℝ ∞ fun u ↦ F.rows u a b
  /-- So are the axes. -/
  contDiff_axis : ∀ a, ContDiff ℝ ∞ fun u ↦ F.axis u a
  /-- And the forms. -/
  contDiff_form : ∀ a b, ContDiff ℝ ∞ fun u ↦ F.form u a b
  /-- And the profiles. -/
  contDiff_profile : ContDiff ℝ ∞ F.profile
  /-- And those at the end. -/
  contDiff_model : ContDiff ℝ ∞ F.model
  /-- And the scales. -/
  contDiff_scale : ContDiff ℝ ∞ F.scale
  /-- And the weights. -/
  contDiff_weight : ContDiff ℝ ∞ F.weight
  /-- The planes hold the span. -/
  span_mem : ∀ (s : ExtSimplex l) c,
    F.plane s.1 (F.lift s.1 ((F.rows s.1)ᵀ *ᵥ c)) = F.lift s.1 ((F.rows s.1)ᵀ *ᵥ c)
  /-- The rows are independent. -/
  isUnit_det : ∀ u, IsUnit (F.rows u * (F.rows u)ᵀ).det
  /-- The axes are in the span. -/
  axis_span : ∀ u, rowProjection (F.rows u) *ᵥ F.axis u = F.axis u
  /-- They pair positively with the dual vector of the last row. -/
  axis_dual : ∀ u, 0 < dualRow (F.rows u) (Fin.last i) ⬝ᵥ F.axis u
  /-- They rise along all slopes. -/
  axis_rise : ∀ u a, 0 < (R u a *ᵥ F.axis u) (Fin.last i)
  /-- The forms are aligned. -/
  isAligned : ∀ u, IsAlignedBirthForm (F.rows u) (F.axis u) (F.form u)
  /-- The slopes allow them. -/
  isSlopeForm : ∀ u a, IsSlopeForm (R u a) (F.rows u) (F.form u)
  /-- The scales are positive. -/
  scale_pos : ∀ u, 0 < F.scale u
  /-- They are small for the slopes. -/
  scale_le : ∀ u, F.scale u ≤ slopeScale (R u) (F.rows u)
  /-- The weights are positive. -/
  weight_pos : ∀ u, 0 < F.weight u
  /-- The profiles have one inflection, with slopes there of one sign. -/
  inflected : ∀ u, ∃ x₀, IsInflectedProfile (fun X ↦ F.profile (X, u)) x₀ ∧
    IsInflectedProfile (fun X ↦ F.model (X, u)) x₀ ∧
      (deriv (fun X ↦ F.profile (X, u)) x₀ ≤ 0 ↔ deriv (fun X ↦ F.model (X, u)) x₀ ≤ 0)

namespace IsStraightFrame

variable {ι : Type*} [Fintype ι]
  {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {F : StraightFrame k n i l} (h : IsStraightFrame R F)
include h

/-- **All the way the axis is in the cones and the form aligned and allowed.** -/
theorem straightPath_mem (τ : ℝ) (u : Fin (l + 1) → ℝ) :
    (∀ a, straightPathAxis (F.rows u) (F.axis u) (pieceClock 1 τ) ∈ slopeCone (R u a) (F.rows u)) ∧
      IsAlignedBirthForm (F.rows u) (straightPathAxis (F.rows u) (F.axis u) (pieceClock 1 τ))
        (F.formAt τ u) ∧
      ∀ a, IsSlopeForm (R u a) (F.rows u) (F.formAt τ u) :=
  (TangleGeneral.Higher.straightPath_mem (h.isAligned u) (h.isSlopeForm u) (h.isUnit_det u)
    (h.scale_pos u) (h.scale_le u) (h.weight_pos u) (h.axis_span u) (h.axis_dual u) (h.axis_rise u)
    (pieceClock_mem 0 τ) (pieceClock_mem 1 τ) (pieceClock_succ 0 τ)).2

/-- The profile at each time has the inflection. -/
theorem exists_isInflectedProfile (τ : ℝ) (u : Fin (l + 1) → ℝ) :
    ∃ x₀, IsInflectedProfile (fun X ↦ F.profileAt τ X u) x₀ :=
  let ⟨x₀, h₁, h₂, _⟩ := h.inflected u
  ⟨x₀, h₁.blend h₂ (pieceClock_mem 2 τ)⟩

/-- **The heights are smooth** in the point and the parameter. -/
theorem contDiff_timedHeight (ax : Fin (k + n)) (w : Fin (l + 1) → ℝ) :
    ContDiff ℝ ∞ (F.timedHeight ax w) := by
  have hτ : ContDiff ℝ ∞ fun q : (Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ) ↦
      StraightFrame.moveTime w q.2 :=
    (contDiff_const.sub (contDiff_acrossScale w)).comp contDiff_snd
  have hX : ContDiff ℝ ∞ fun q : (Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ) ↦ (q.1 ax, q.2) :=
    ((contDiff_apply ℝ ℝ ax).comp contDiff_fst).prodMk contDiff_snd
  have hy : ∀ a, ContDiff ℝ ∞ fun q : (Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ) ↦
      F.read q.2 (q.1 - F.centre q.2) a := fun a ↦
    (contDiff_apply ℝ ℝ a).comp ((h.contDiff_read.comp contDiff_snd).clm_apply
      (contDiff_fst.sub (h.contDiff_centre.comp contDiff_snd)))
  have hM : ∀ a b, ContDiff ℝ ∞ fun q : (Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ) ↦
      F.formAt (StraightFrame.moveTime w q.2) q.2 a b := fun a b ↦
    contDiff_iff_contDiffAt.2 fun q ↦ contDiffAt_straightPathForm
      (h.contDiff_scale.comp contDiff_snd).contDiffAt
      (h.contDiff_weight.comp contDiff_snd).contDiffAt
      ((contDiff_pieceClock 0).comp hτ).contDiffAt ((contDiff_pieceClock 1).comp hτ).contDiffAt
      (fun a b ↦ ((h.contDiff_rows a b).comp contDiff_snd).contDiffAt)
      (fun a ↦ ((h.contDiff_axis a).comp contDiff_snd).contDiffAt)
      (fun a b ↦ ((h.contDiff_form a b).comp contDiff_snd).contDiffAt) (h.isUnit_det q.2)
      (h.axis_span q.2) (h.axis_dual q.2) (pieceClock_mem 1 _) a b
  refine ((((contDiff_const (c := (1 : ℝ))).sub ((contDiff_pieceClock 2).comp hτ)).mul
    (h.contDiff_profile.comp hX)).add (((contDiff_pieceClock 2).comp hτ).mul
      (h.contDiff_model.comp hX))).add (contDiff_const.mul ?_)
  simp only [dotProduct, mulVec]
  exact ContDiff.sum fun a _ ↦ (hy a).mul (ContDiff.sum fun b _ ↦ (hM a b).mul (hy b))

/-- The lifts are continuous, as inverses of the coordinates. -/
theorem continuous_lift : Continuous F.lift := by
  have hu : ∀ u, (F.read u : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) * F.lift u = 1 ∧
      F.lift u * F.read u = 1 := fun u ↦
    ⟨ContinuousLinearMap.ext (h.read_lift u), ContinuousLinearMap.ext (h.lift_read u)⟩
  have he : F.lift = fun u ↦ Ring.inverse (F.read u) := funext fun u ↦
    (Ring.inverse_unit (⟨F.read u, F.lift u, (hu u).1, (hu u).2⟩ : (_)ˣ)).symm
  rw [he]
  exact continuous_iff_continuousAt.2 fun u ↦
    ContinuousAt.comp (g := Ring.inverse) (f := F.read)
      (NormedRing.inverse_continuousAt (⟨F.read u, F.lift u, (hu u).1, (hu u).2⟩ : (_)ˣ) : _)
      h.contDiff_read.continuous.continuousAt

/-- The forms on the way are continuous in parameter and time. -/
theorem continuous_formAt :
    Continuous fun q : (Fin (l + 1) → ℝ) × ℝ ↦ F.formAt q.2 q.1 :=
  continuous_matrix fun a b ↦ ContDiff.continuous (n := ∞) <| contDiff_iff_contDiffAt.2 fun q ↦
    contDiffAt_straightPathForm (h.contDiff_scale.comp contDiff_fst).contDiffAt
      (h.contDiff_weight.comp contDiff_fst).contDiffAt
      ((contDiff_pieceClock 0).comp contDiff_snd).contDiffAt
      ((contDiff_pieceClock 1).comp contDiff_snd).contDiffAt
      (fun a b ↦ ((h.contDiff_rows a b).comp contDiff_fst).contDiffAt)
      (fun a ↦ ((h.contDiff_axis a).comp contDiff_fst).contDiffAt)
      (fun a b ↦ ((h.contDiff_form a b).comp contDiff_fst).contDiffAt) (h.isUnit_det q.1)
      (h.axis_span q.1) (h.axis_dual q.1) (pieceClock_mem 1 _) a b

/-- The axes lie in the planes on the way. -/
theorem plane_straightPathAxis (τ : ℝ) (s : ExtSimplex l) :
    F.plane s.1 (F.lift s.1 (straightPathAxis (F.rows s.1) (F.axis s.1) (pieceClock 1 τ))) =
      F.lift s.1 (straightPathAxis (F.rows s.1) (F.axis s.1) (pieceClock 1 τ)) := by
  have hmem : ∀ {x}, rowProjection (F.rows s.1) *ᵥ x = x →
      F.plane s.1 (F.lift s.1 x) = F.lift s.1 x := fun {x} hx ↦ by
    rw [← hx, rowProjection, ← mulVec_mulVec, ← mulVec_mulVec]
    exact h.span_mem s _
  exact hmem (by
    rw [straightPathAxis, mulVec_add, mulVec_smul, mulVec_smul, h.axis_span,
      rowProjection_mulVec_dualRow (h.isUnit_det _)])

end IsStraightFrame

end TangleGeneral.Higher
