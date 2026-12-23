import Canon.Lemmas.Bordism.Higher.PBordSimplex
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.UnitInterval

/-!
# Graphs over horizontal planes with given turns, in every dimension

A model member of dimension `n + 1` in `k + (n + 1)` coordinates is the graph of a height over a
horizontal plane, given by a frame that is smooth in the parameter.  A continuous turn, a path of
frames from the horizontal one to the frame of the last coordinates, frames it: the turn is sheared
by the differential of the height, so that at horizontal points the framing is the turn itself.

## Main definitions

* `TangleGeneral.Higher.Member`: the data of such a family.
* `TangleGeneral.Higher.Member.point`, `Member.lineAt`: the points and the sheared turns.

## Main results

* `TangleGeneral.Higher.Member.injective_lineAt`: the sheared turns are frames.
* `TangleGeneral.Higher.Member.lineAt_zero`, `lineAt_one`: from the differential to the last
  coordinates.
* `TangleGeneral.Higher.Member.lineAt_of_slope_eq_zero`: at horizontal points they are the turn.
* `TangleGeneral.Higher.Member.lineAt_spatial`: naturality in the simplex.
-/

open HigherBord ContinuousLinearMap
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable (k n : ℕ)

/-- The horizontal coordinates, all but the last. -/
def horizontal : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + n) → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.castSucc

/-- The vectors with the given horizontal coordinates and last coordinate zero. -/
def horizontalIncl : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  ContinuousLinearMap.pi
    (Fin.snoc (α := fun _ => (Fin (k + n) → ℝ) →L[ℝ] ℝ) (fun i => ContinuousLinearMap.proj i) 0)

/-- The last unit vector. -/
def lastUnit : Fin (k + (n + 1)) → ℝ := Pi.single (Fin.last (k + n)) 1

/-- The frame of the last `n + 1` coordinates. -/
def lastFrame : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  ContinuousLinearMap.pi (Fin.append (α := (Fin (n + 1) → ℝ) →L[ℝ] ℝ) 0
    fun i => ContinuousLinearMap.proj i)

variable {k n}

/-- The horizontal coordinates of a horizontal vector. -/
@[simp]
theorem horizontal_horizontalIncl (v : Fin (k + n) → ℝ) :
    horizontal k n (horizontalIncl k n v) = v := by
  funext i
  simp [horizontal, horizontalIncl]

/-- The last unit vector has no horizontal coordinates. -/
@[simp]
theorem horizontal_lastUnit : horizontal k n (lastUnit k n) = 0 := by
  funext i
  simp [horizontal, lastUnit, Fin.castSucc_ne_last]

/-- The data of a family of graphs over horizontal planes: frame, left inverse, height and
turn. -/
structure Member (k n l : ℕ) where
  /-- The frame of the plane. -/
  dir : (Fin (l + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)
  /-- The coordinates along the plane. -/
  along : (Fin (l + 1) → ℝ) → (Fin (k + n) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)
  /-- The height, with the point of the plane first. -/
  height : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ
  /-- The turn from the frame to that of the last coordinates. -/
  turn : ExtSimplex l × unitInterval → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)
  /-- The frame is smooth. -/
  smooth_dir : ContDiff ℝ ∞ dir
  /-- The coordinates are continuous. -/
  continuous_along : Continuous along
  /-- They are a left inverse of the frame. -/
  along_dir : ∀ (s : ExtSimplex l) v, along s.1 (dir s.1 v) = v
  /-- The height is smooth. -/
  smooth_height : ContDiff ℝ ∞ height
  /-- The turn is continuous. -/
  continuous_turn : Continuous turn
  /-- Its values are frames. -/
  injective_turn : ∀ q, Function.Injective (turn q)
  /-- It starts at the frame of the plane. -/
  turn_zero : ∀ s : ExtSimplex l, turn (s, 0) = (horizontalIncl k n).comp (dir s.1)
  /-- It ends at the frame of the last coordinates. -/
  turn_one : ∀ s : ExtSimplex l, turn (s, 1) = lastFrame k n

namespace Member

variable {l : ℕ} (M : Member k n l)

/-- The differential of the height along the plane. -/
def slope (q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)) : (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
  (fderiv ℝ M.height q).comp (ContinuousLinearMap.inl ℝ _ _)

/-- The differential is continuous. -/
theorem continuous_slope : Continuous M.slope :=
  (M.smooth_height.continuous_fderiv (by simp)).clm_comp continuous_const

/-- The points of the members. -/
def point (q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)) : Fin (k + (n + 1)) → ℝ :=
  horizontalIncl k n (M.dir q.2 q.1) + M.height q • lastUnit k n

/-- The points are smooth in the point of the plane and the parameter. -/
theorem smooth_point : ContDiff ℝ ∞ M.point :=
  ((horizontalIncl k n).contDiff.comp
    ((M.smooth_dir.comp contDiff_snd).clm_apply contDiff_fst)).add
      (M.smooth_height.smul contDiff_const)

/-- The horizontal coordinates of a point. -/
@[simp]
theorem horizontal_point (q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)) :
    horizontal k n (M.point q) = M.dir q.2 q.1 := by
  simp [point]

/-- The coordinates along the plane give the point back. -/
theorem along_point (τ : Fin (n + 1) → ℝ) (s : ExtSimplex l) :
    M.along s.1 (horizontal k n (M.point (τ, s.1))) = τ := by
  rw [horizontal_point, M.along_dir]

/-- The differential of the members along the plane. -/
theorem fderiv_point_inl (q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)) :
    (fderiv ℝ M.point q).comp (ContinuousLinearMap.inl ℝ _ _) =
      (horizontalIncl k n).comp (M.dir q.2) + (M.slope q).smulRight (lastUnit k n) := by
  have hp : HasFDerivAt (fun τ : Fin (n + 1) → ℝ => (τ, q.2))
      (ContinuousLinearMap.inl ℝ (Fin (n + 1) → ℝ) (Fin (l + 1) → ℝ)) q.1 :=
    (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)
  have h : HasFDerivAt (fun τ => M.point (τ, q.2))
      ((horizontalIncl k n).comp (M.dir q.2) + (M.slope q).smulRight (lastUnit k n)) q.1 := by
    refine ((horizontalIncl k n).comp (M.dir q.2)).hasFDerivAt.add ?_
    exact ((M.smooth_height.differentiable (by simp) q).hasFDerivAt.comp q.1 hp).smul_const _
  have h' : HasFDerivAt (fun τ => M.point (τ, q.2))
      ((fderiv ℝ M.point q).comp (ContinuousLinearMap.inl ℝ _ _)) q.1 :=
    HasFDerivAt.comp (g := M.point) q.1
      ((M.smooth_point.differentiable (by simp) q).hasFDerivAt :
        HasFDerivAt M.point (fderiv ℝ M.point q) (q.1, q.2)) hp
  exact h'.unique h

/-- The turns sheared by the differential of the height. -/
def lineAt (q : (Fin (n + 1) → ℝ) × ExtSimplex l × unitInterval) :
    (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  M.turn q.2 + ((1 - (q.2.2 : ℝ)) • (M.slope (q.1, q.2.1.1)).comp
    ((M.along q.2.1.1).comp ((horizontal k n).comp (M.turn q.2)))).smulRight (lastUnit k n)

/-- The sheared turns are continuous. -/
theorem continuous_lineAt : Continuous M.lineAt := by
  have ht : Continuous fun q : (Fin (n + 1) → ℝ) × ExtSimplex l × unitInterval => M.turn q.2 :=
    M.continuous_turn.comp continuous_snd
  have hs : Continuous fun q : (Fin (n + 1) → ℝ) × ExtSimplex l × unitInterval => q.2.1.1 :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  refine ht.add ((Continuous.clm_apply ((ContinuousLinearMap.smulRightL ℝ (Fin (n + 1) → ℝ)
    (Fin (k + (n + 1)) → ℝ)).continuous.comp ?_) continuous_const).congr fun _ => rfl)
  exact (continuous_const.sub (continuous_subtype_val.comp
    (continuous_snd.comp continuous_snd))).smul
      ((M.continuous_slope.comp (continuous_fst.prodMk hs)).clm_comp
        ((M.continuous_along.comp hs).clm_comp (continuous_const.clm_comp ht)))

/-- **The sheared turns are frames**, as the shear moves only the last coordinate. -/
theorem injective_lineAt (q : (Fin (n + 1) → ℝ) × ExtSimplex l × unitInterval) :
    Function.Injective (M.lineAt q) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h : horizontal k n (M.turn q.2 v) = 0 := by
    simpa [lineAt] using congrArg (horizontal k n) hv
  refine (injective_iff_map_eq_zero _).1 (M.injective_turn q.2) v ?_
  simpa [lineAt, h] using hv

/-- The sheared turns start at the differential of the members. -/
theorem lineAt_zero (τ : Fin (n + 1) → ℝ) (s : ExtSimplex l) :
    M.lineAt (τ, s, 0) =
      (fderiv ℝ M.point (τ, s.1)).comp (ContinuousLinearMap.inl ℝ _ _) := by
  rw [fderiv_point_inl]
  refine ContinuousLinearMap.ext fun v => ?_
  simp [lineAt, M.turn_zero, M.along_dir]

/-- The sheared turns end at the frame of the last coordinates. -/
theorem lineAt_one (τ : Fin (n + 1) → ℝ) (s : ExtSimplex l) :
    M.lineAt (τ, s, 1) = lastFrame k n := by
  simp [lineAt, M.turn_one]

/-- **At horizontal points the sheared turn is the turn.** -/
theorem lineAt_of_slope_eq_zero {τ : Fin (n + 1) → ℝ} {s : ExtSimplex l}
    (h : M.slope (τ, s.1) = 0) (t : unitInterval) : M.lineAt (τ, s, t) = M.turn (s, t) := by
  simp [lineAt, h]

/-- The data over a map of vertices. -/
def spatial {m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) : Member k n m where
  dir σ := M.dir (ExtSimplex.pushforward f σ)
  along σ := M.along (ExtSimplex.pushforward f σ)
  height q := M.height (q.1, ExtSimplex.pushforward f q.2)
  turn q := M.turn (ExtSimplex.map f q.1, q.2)
  smooth_dir := M.smooth_dir.comp (ExtSimplex.pushforward f).contDiff
  continuous_along := M.continuous_along.comp (ExtSimplex.pushforward f).continuous
  along_dir s := M.along_dir (ExtSimplex.map f s)
  smooth_height := M.smooth_height.comp
    (contDiff_fst.prodMk ((ExtSimplex.pushforward f).contDiff.comp contDiff_snd))
  continuous_turn := M.continuous_turn.comp
    (((ExtSimplex.continuous_map f).comp continuous_fst).prodMk continuous_snd)
  injective_turn _ := M.injective_turn _
  turn_zero s := M.turn_zero (ExtSimplex.map f s)
  turn_one s := M.turn_one (ExtSimplex.map f s)

/-- The differential of the height over a map of vertices. -/
theorem slope_spatial {m : ℕ} (f : Fin (m + 1) → Fin (l + 1))
    (q : (Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    (M.spatial f).slope q = M.slope (q.1, ExtSimplex.pushforward f q.2) := by
  have h : HasFDerivAt (M.spatial f).height
      ((fderiv ℝ M.height (q.1, ExtSimplex.pushforward f q.2)).comp
        ((ContinuousLinearMap.id ℝ (Fin (n + 1) → ℝ)).prodMap (ExtSimplex.pushforward f))) q :=
    (M.smooth_height.differentiable (by simp) _).hasFDerivAt.comp q
      ((ContinuousLinearMap.id ℝ (Fin (n + 1) → ℝ)).prodMap
        (ExtSimplex.pushforward f)).hasFDerivAt
  rw [slope, h.fderiv]
  refine ContinuousLinearMap.ext fun v => ?_
  simp [slope]

/-- **The sheared turns commute with maps of vertices.** -/
theorem lineAt_spatial {m : ℕ} (f : Fin (m + 1) → Fin (l + 1))
    (q : (Fin (n + 1) → ℝ) × ExtSimplex m × unitInterval) :
    (M.spatial f).lineAt q = M.lineAt (q.1, ExtSimplex.map f q.2.1, q.2.2) := by
  simp only [lineAt, slope_spatial]
  rfl

end Member

end TangleGeneral.Higher
