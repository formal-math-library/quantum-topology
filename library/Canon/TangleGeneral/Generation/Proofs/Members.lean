import Canon.TangleGeneral.Generation.Proofs.CurveFamily
import Canon.TangleGeneral.Generation.Proofs.Turn
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Families of curves over a horizontal line with a given turn

A member of the families of extrema and of pairs is the graph of a height over a horizontal line.
The direction of the line and the height are smooth in the parameter, and a continuous turn from
the direction to the last unit vector frames the curves: the turn is sheared by the slope of the
height, so that at the points of horizontal tangent the framing is the turn itself.

## Main definitions

* `TangleGeneral.Generation.Member`: the data of such a family.
* `TangleGeneral.Generation.Member.ofTurn`: the data from a continuous family of turns.
* `TangleGeneral.Generation.Member.curve`: the framed family of curves.

## Main results

* `TangleGeneral.Generation.Member.isPlaced_curve`: when the curves are placed.
* `TangleGeneral.Generation.Member.tangle_spatial`: naturality in the simplex.
-/

open Set Function Metric HigherBord HigherTangle
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Generation

variable {k l : ℕ}

/-- The data of a family of graphs over horizontal lines in `k + 1` box coordinates: direction,
height and turn. -/
structure Member (k l : ℕ) where
  /-- The direction of the line. -/
  dir : (Fin (l + 1) → ℝ) → Fin k → ℝ
  /-- The height, with the time first. -/
  height : ℝ × (Fin (l + 1) → ℝ) → ℝ
  /-- The turn from the direction to the last unit vector. -/
  turn : ExtSimplex l × unitInterval → Fin (k + 1) → ℝ
  /-- The direction is smooth. -/
  smooth_dir : ContDiff ℝ ∞ dir
  /-- The height is smooth. -/
  smooth_height : ContDiff ℝ ∞ height
  /-- The turn is continuous. -/
  continuous_turn : Continuous turn
  /-- It does not vanish. -/
  turn_ne_zero : ∀ q, turn q ≠ 0
  /-- It starts at the direction. -/
  turn_zero : ∀ s : ExtSimplex l, turn (s, 0) = Fin.snoc (α := fun _ ↦ ℝ) (dir s.1) 0
  /-- It ends at the last unit vector. -/
  turn_one : ∀ s : ExtSimplex l, turn (s, 1) = Pi.single (Fin.last k) 1

namespace Member

/-- The data from a smooth direction, a height and a continuous family of turns starting in the
direction. -/
def ofTurn (u : (Fin (l + 1) → ℝ) → Fin k → ℝ) (hu : ContDiff ℝ ∞ u)
    (h : ℝ × (Fin (l + 1) → ℝ) → ℝ) (hh : ContDiff ℝ ∞ h) (B : C(ExtSimplex l, Turn 0 k))
    (hB : ∀ (s : ExtSimplex l) i,
      ((Turn.start (B s)).1 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr i.castSucc) =
        u s.1 i) : Member k l where
  dir := u
  height := h
  turn q i := ((B q.1).1 q.2 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr i)
  smooth_dir := hu
  smooth_height := hh
  continuous_turn := continuous_pi fun i ↦ (PiLp.continuous_apply 2 _ _).comp
    (continuous_subtype_val.comp (((continuous_subtype_val.comp B.continuous).comp
      continuous_fst).eval continuous_snd))
  turn_ne_zero q e := ne_of_mem_sphere ((B q.1).1 q.2).2 one_ne_zero (by
    ext (i | i)
    · exact i.elim0
    · exact congrFun e i)
  turn_zero s := funext fun i ↦ by
    cases i using Fin.lastCases with
    | cast i => rw [Fin.snoc_castSucc, ← hB]; rfl
    | last => rw [Fin.snoc_last]; exact (B s).2.1
  turn_one s := funext fun i ↦ by
    rw [(B s).2.2]
    simp [upward, Pi.single_apply]

variable (M : Member k l)

/-- The slope of the height. -/
def slope (q : ℝ × (Fin (l + 1) → ℝ)) : ℝ :=
  fderiv ℝ M.height q (1, 0)

/-- The slope is continuous. -/
theorem continuous_slope : Continuous M.slope :=
  (M.smooth_height.continuous_fderiv (by simp)).clm_apply continuous_const

/-- The direction does not vanish over the extended simplex. -/
theorem dotProduct_dir_ne_zero (s : ExtSimplex l) :
    dotProduct (M.dir s.1) (M.dir s.1) ≠ 0 := fun e ↦ by
  refine M.turn_ne_zero (s, 0) ?_
  rw [M.turn_zero, dotProduct_self_eq_zero.1 e]
  funext i
  cases i using Fin.lastCases <;> simp

/-- The projection of a parameter to the extended simplex. -/
def flat (σ : Fin (l + 1) → ℝ) : Fin (l + 1) → ℝ :=
  Curve.affineChart fun i ↦ σ i.succ

/-- The projection is continuous. -/
theorem continuous_flat : Continuous (flat (l := l)) := by
  refine continuous_pi fun i ↦ ?_
  cases i using Fin.cases with
  | zero => simp only [flat, Curve.affineChart, Fin.cons_zero]; fun_prop
  | succ i => simp only [flat, Curve.affineChart, Fin.cons_succ]; fun_prop

/-- The coordinate along the line. -/
def along (p : (Fin (k + 1) → ℝ) × (Fin (l + 1) → ℝ)) : ℝ :=
  dotProduct (M.dir (flat p.2)) (fun i ↦ p.1 i.castSucc) /
    dotProduct (M.dir (flat p.2)) (M.dir (flat p.2))

/-- The coordinate along the line is continuous. -/
theorem continuous_along : Continuous M.along := by
  have h : Continuous fun p : (Fin (k + 1) → ℝ) × (Fin (l + 1) → ℝ) ↦ M.dir (flat p.2) :=
    M.smooth_dir.continuous.comp (continuous_flat.comp continuous_snd)
  exact (h.dotProduct (continuous_pi fun i ↦ (continuous_apply _).comp continuous_fst)).div
    (h.dotProduct h) fun p ↦
      M.dotProduct_dir_ne_zero ⟨flat p.2, Curve.sum_affineChart _⟩

/-- Over the extended simplex it is the pairing with the direction. -/
theorem along_val (x : Fin (k + 1) → ℝ) (s : ExtSimplex l) :
    M.along (x, s.1) =
      dotProduct (M.dir s.1) (fun i ↦ x i.castSucc) / dotProduct (M.dir s.1) (M.dir s.1) := by
  simp only [along, flat, Curve.affineChart_succ]

/-- The point of the curves at a time. -/
def point (q : ℝ × (Fin (l + 1) → ℝ)) : Fin (k + 1) → ℝ :=
  Fin.snoc (α := fun _ ↦ ℝ) (q.1 • M.dir q.2) (M.height q)

/-- The points are smooth in the time and the parameter. -/
theorem smooth_point : ContDiff ℝ ∞ M.point := contDiff_pi.2 fun i ↦ by
  cases i using Fin.lastCases with
  | cast i =>
    simp only [point, Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul]
    exact contDiff_fst.mul ((contDiff_apply ℝ ℝ i).comp (M.smooth_dir.comp contDiff_snd))
  | last => simpa only [point, Fin.snoc_last] using M.smooth_height

/-- The velocity of the points. -/
theorem fderiv_point (q : ℝ × (Fin (l + 1) → ℝ)) :
    fderiv ℝ M.point q (1, 0) = Fin.snoc (α := fun _ ↦ ℝ) (M.dir q.2) (M.slope q) := by
  have hd := (M.smooth_point.differentiable (by simp) q).hasFDerivAt
  funext i
  have hi : HasFDerivAt (fun p ↦ M.point p i)
      ((ContinuousLinearMap.proj i).comp (fderiv ℝ M.point q)) q :=
    hasFDerivAt_pi'.1 hd i
  rw [show fderiv ℝ M.point q (1, 0) i =
    (ContinuousLinearMap.proj i).comp (fderiv ℝ M.point q) (1, 0) from rfl, ← hi.fderiv]
  cases i using Fin.lastCases with
  | cast i =>
    simp only [point, Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul]
    have h := hasFDerivAt_fst (𝕜 := ℝ) (p := q) |>.mul
      ((hasFDerivAt_pi'.1 (M.smooth_dir.differentiable (by simp) q.2).hasFDerivAt i).comp q
        hasFDerivAt_snd)
    rw [HasFDerivAt.fderiv (f := fun p : ℝ × (Fin (l + 1) → ℝ) ↦ p.1 * M.dir p.2 i) h]
    simp
  | last => simp only [point, Fin.snoc_last, slope]

/-- The turning vectors: the turn sheared by the slope. -/
def lineAt (q : ℝ × ExtSimplex l × unitInterval) : Fin (k + 1) → ℝ :=
  M.turn (q.2.1, q.2.2) +
    ((1 - (q.2.2 : ℝ)) * M.slope (q.1, q.2.1.1) * M.along (M.turn (q.2.1, q.2.2), q.2.1.1)) •
      Pi.single (Fin.last k) 1

/-- The turning vectors do not vanish, as the shear moves only the last coordinate. -/
theorem lineAt_ne_zero (q : ℝ × ExtSimplex l × unitInterval) : M.lineAt q ≠ 0 := fun e ↦ by
  have h0 : ∀ i : Fin k, M.turn (q.2.1, q.2.2) i.castSucc = 0 := fun i ↦ by
    simpa [lineAt, Fin.castSucc_ne_last] using congrFun e i.castSucc
  refine M.turn_ne_zero (q.2.1, q.2.2) ?_
  simpa [lineAt, along_val, dotProduct, h0] using e

/-- **The framed family of curves of the data.** -/
def curve : Curve k l where
  path := M.point
  coord := M.along
  velocity q := Fin.snoc (α := fun _ ↦ ℝ) (M.dir q.2) (M.slope q)
  line := M.lineAt
  smooth_path := M.smooth_point
  continuous_coord := M.continuous_along
  coord_path τ s := by
    rw [along_val]
    simp only [point, Fin.snoc_castSucc]
    exact (div_eq_iff (M.dotProduct_dir_ne_zero s)).2 (dotProduct_smul τ _ _)
  fderiv_path τ s := M.fderiv_point _
  continuous_line := by
    have ht : Continuous fun q : ℝ × ExtSimplex l × unitInterval ↦ M.turn (q.2.1, q.2.2) :=
      M.continuous_turn.comp continuous_snd
    have hs : Continuous fun q : ℝ × ExtSimplex l × unitInterval ↦ q.2.1.1 :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
    exact ht.add ((((continuous_const.sub (continuous_subtype_val.comp
      (continuous_snd.comp continuous_snd))).mul
        (M.continuous_slope.comp (continuous_fst.prodMk hs))).mul
          (M.continuous_along.comp (ht.prodMk hs))).smul continuous_const)
  line_ne_zero := M.lineAt_ne_zero
  line_zero τ s := by
    funext i
    rw [lineAt]
    simp only [M.turn_zero, along_val, Fin.snoc_castSucc, div_self (M.dotProduct_dir_ne_zero s)]
    cases i using Fin.lastCases <;> simp [Fin.castSucc_ne_last]
  line_one τ s := by simp [lineAt, M.turn_one]

/-- The horizontal coordinates of the curves. -/
@[simp]
theorem curve_path_castSucc (q : ℝ × (Fin (l + 1) → ℝ)) (i : Fin k) :
    M.curve.path q i.castSucc = q.1 * M.dir q.2 i := by
  simp [curve, point]

/-- The last coordinate of the curves is the height. -/
@[simp]
theorem curve_path_last (q : ℝ × (Fin (l + 1) → ℝ)) :
    M.curve.path q (Fin.last k) = M.height q := by
  simp [curve, point]

/-- The last velocity is the slope. -/
@[simp]
theorem curve_velocity_last (q : ℝ × (Fin (l + 1) → ℝ)) :
    M.curve.velocity q (Fin.last k) = M.slope q := by
  simp [curve]

variable {kk : Fin (k + 1) → ℕ} {I : ∀ i, IntSimplex (kk i) l}

/-- **When the curves are placed**: in the boxes the horizontal coordinates avoid the intervals
and the critical values of the height avoid those of the last direction. -/
theorem isPlaced_curve
    (havoid : ∀ (τ : ℝ) (s : ExtSimplex l), (M.curve.path (τ, s.1), s) ∈ boxFamily I →
      ∀ i : Fin k, ∀ j, τ * M.dir s.1 i < (I i.castSucc).a j s ∨
        (I i.castSucc).b j s < τ * M.dir s.1 i)
    (hcrit : ∀ (τ : ℝ) (s : ExtSimplex l), (M.curve.path (τ, s.1), s) ∈ boxFamily I →
      M.slope (τ, s.1) = 0 → ∀ j, M.height (τ, s.1) < (I (Fin.last k)).a j s ∨
        (I (Fin.last k)).b j s < M.height (τ, s.1)) :
    M.curve.IsPlaced I where
  avoid τ s hbox i j h := by
    rw [curve_path_castSucc] at h ⊢
    exact (havoid τ s hbox i j).resolve_left (not_lt.2 h)
  transverse τ s hbox j h h' := by
    rw [curve_path_last] at h h'
    rw [curve_velocity_last]
    intro e
    rcases hcrit τ s hbox e j with h'' | h'' <;> linarith

/-- The data over a map of vertices. -/
def spatial {m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) : Member k m where
  dir σ := M.dir (ExtSimplex.pushforward f σ)
  height q := M.height (q.1, ExtSimplex.pushforward f q.2)
  turn q := M.turn (ExtSimplex.map f q.1, q.2)
  smooth_dir := M.smooth_dir.comp (ExtSimplex.pushforward f).contDiff
  smooth_height := M.smooth_height.comp
    (contDiff_fst.prodMk ((ExtSimplex.pushforward f).contDiff.comp contDiff_snd))
  continuous_turn := M.continuous_turn.comp
    (((ExtSimplex.continuous_map f).comp continuous_fst).prodMk continuous_snd)
  turn_ne_zero _ := M.turn_ne_zero _
  turn_zero s := M.turn_zero (ExtSimplex.map f s)
  turn_one s := M.turn_one (ExtSimplex.map f s)

/-- The slope over a map of vertices. -/
theorem slope_spatial {m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (q : ℝ × (Fin (m + 1) → ℝ)) :
    (M.spatial f).slope q = M.slope (q.1, ExtSimplex.pushforward f q.2) := by
  have h : HasFDerivAt (fun p : ℝ × (Fin (m + 1) → ℝ) ↦
      M.height (p.1, ExtSimplex.pushforward f p.2))
      ((fderiv ℝ M.height (q.1, ExtSimplex.pushforward f q.2)).comp
        ((ContinuousLinearMap.id ℝ ℝ).prodMap (ExtSimplex.pushforward f))) q :=
    (M.smooth_height.differentiable (by simp) _).hasFDerivAt.comp q
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (ExtSimplex.pushforward f)).hasFDerivAt
  change fderiv ℝ (fun p : ℝ × (Fin (m + 1) → ℝ) ↦
    M.height (p.1, ExtSimplex.pushforward f p.2)) q (1, 0) = _
  rw [h.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_prodMap',
    Prod.map_apply, map_zero]
  rfl

/-- **The tangles of the data commute with maps of vertices.** -/
theorem tangle_spatial (hI : M.curve.IsPlaced I) {m : ℕ} (f : Fin (m + 1) → Fin (l + 1))
    (hI' : (M.spatial f).curve.IsPlaced fun i ↦ (I i).spatial f) :
    (M.curve.tangle hI).spatial f = (M.spatial f).curve.tangle hI' := by
  rw [Curve.tangle_spatial]
  refine Curve.tangle_congr (M.curve.spatial f) (C' := (M.spatial f).curve)
    (fun τ s ↦ rfl) (funext fun q ↦ ?_) _ _
  change M.lineAt (q.1, ExtSimplex.map f q.2.1, q.2.2) = (M.spatial f).lineAt q
  simp only [lineAt, slope_spatial, along_val]
  rfl

end Member

end TangleGeneral.Generation
