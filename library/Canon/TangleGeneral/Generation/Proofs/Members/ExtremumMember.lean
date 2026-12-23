import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.Minimum
import Canon.TangleGeneral.Generation.Proofs.Arc.Member
import Canon.TangleGeneral.Generation.Proofs.Members.CellMap
import Canon.TangleGeneral.Generation.Proofs.Members.Jets
import Canon.TangleGeneral.Generation.Proofs.Steps.MarkSign

/-!
# The marked extrema in the cell

The extremum of the data of a member, in the intervals of the cell, marked by the starting
direction of its turn times a chosen sign, the mark fading out towards the two ends, which carry
none. Its members are one arc through the origin, which is a
minimum for one choice of the side and, as the mark does not vanish on the starting direction, a
marked maximum for the other.

## Main definitions

* `TangleGeneral.Generation.cellExtremum`: the extremum in intervals which are all one.
* `TangleGeneral.Generation.endCutoff`: one at the origin, zero at the two ends.
* `TangleGeneral.Generation.extremumMember`: the same, marked.

## Main results

* `TangleGeneral.Generation.extremumMember_spatial`: naturality in the simplex.
* `TangleGeneral.Generation.isHorizontal_extremumMember_iff`: the horizontal points.
* `TangleGeneral.Generation.isMinimum_extremumMember`, `isMaximum_extremumMember`: the origins.
* `TangleGeneral.Generation.isArcMember_extremumMember`: one arc through the origin.
-/

open Set HigherBord HigherTangle
open TangleGeneral.DimensionOne (signOf extremumCurve signOf_ne_zero bend_eq_self)
open scoped ContDiff Matrix

noncomputable section

namespace TangleGeneral.Generation

variable {k l : ℕ} {kk : Fin (k + 1) → ℕ} (M : Member k l) (up : Bool)
  (h : ∀ (s : ExtSimplex l) i, |M.dir s.1 i| ≤ 1) (hk : ∀ i, kk i = 1)

include h hk in
/-- The extremum is placed in standard intervals which are all one. -/
theorem isPlaced_standardIntervals :
    (extremumCurve M up).IsPlaced fun i ↦ standardIntervals (kk i) l := by
  obtain rfl : kk = fun _ ↦ 1 := funext hk
  exact DimensionOne.isPlaced_extremumCurve M up h

/-- The extremum in standard intervals which are all one. -/
def cellExtremum : TangSimplex 0 k 1 kk l :=
  (extremumCurve M up).tangle (isPlaced_standardIntervals M up h hk)

/-- **The turns of the extremum of a turn are that turn.** -/
theorem turnAt_cellExtremum (u : (Fin (l + 1) → ℝ) → Fin k → ℝ) (hu : ContDiff ℝ ∞ u)
    (B : C(ExtSimplex l, Turn 0 k))
    (hB : ∀ (s : ExtSimplex l) i,
      ((Turn.start (B s)).1 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr i.castSucc) =
        u s.1 i)
    (h : ∀ (s : ExtSimplex l) i, |u s.1 i| ≤ 1)
    (p : HorizontalPoint (cellExtremum (Member.ofTurn u hu (fun _ ↦ 0) contDiff_const B hB) up h
      hk)) :
    turnAt _ p = B p.1.1.2 := by
  obtain rfl : kk = fun _ ↦ 1 := funext hk
  exact DimensionOne.turnAt_extremum up u hu B hB h p

/-- A function which is one at the origin and zero where the horizontal coordinates are half the
starting direction or its negative. -/
def endCutoff (y : Fin (k + 1) → ℝ) (s : ExtSimplex l) : ℝ :=
  1 - 4 * (((fun i : Fin k ↦ y i.castSucc) ⬝ᵥ M.dir s.1) / (M.dir s.1 ⬝ᵥ M.dir s.1)) ^ 2

/-- The cutoff is one at the origin. -/
@[simp]
theorem endCutoff_zero (s : ExtSimplex l) : endCutoff M 0 s = 1 := by
  simp [endCutoff, dotProduct]

/-- The cutoff vanishes at the two ends. -/
theorem endCutoff_eq_zero {y : Fin (k + 1) → ℝ} {s : ExtSimplex l} {c : ℝ} (hc : c ^ 2 = 1 / 4)
    (e : ∀ i : Fin k, y i.castSucc = c * M.dir s.1 i) : endCutoff M y s = 0 := by
  rw [endCutoff, show (fun i : Fin k ↦ y i.castSucc) = c • M.dir s.1 from funext e, smul_dotProduct,
    smul_eq_mul, mul_div_assoc, div_self (M.dotProduct_dir_ne_zero s), mul_one, hc]
  norm_num

/-- The cutoff is continuous. -/
theorem continuous_endCutoff :
    Continuous fun q : (Fin (k + 1) → ℝ) × ExtSimplex l ↦ endCutoff M q.1 q.2 := by
  have hd : Continuous fun q : (Fin (k + 1) → ℝ) × ExtSimplex l ↦ M.dir q.2.1 :=
    M.smooth_dir.continuous.comp (continuous_subtype_val.comp continuous_snd)
  have hn : Continuous fun q : (Fin (k + 1) → ℝ) × ExtSimplex l ↦
      (fun i : Fin k ↦ q.1 i.castSucc) ⬝ᵥ M.dir q.2.1 :=
    Continuous.dotProduct (continuous_pi fun i ↦ (continuous_apply _).comp continuous_fst) hd
  have hq : Continuous fun q : (Fin (k + 1) → ℝ) × ExtSimplex l ↦
      (fun i : Fin k ↦ q.1 i.castSucc) ⬝ᵥ M.dir q.2.1 / (M.dir q.2.1 ⬝ᵥ M.dir q.2.1) :=
    hn.div (Continuous.dotProduct hd hd) fun q ↦ M.dotProduct_dir_ne_zero q.2
  unfold endCutoff
  fun_prop

/-- The position of a point of a family is continuous. -/
theorem continuous_pointPosition {N : Set (Total 0 (k + 1) l)} :
    Continuous fun q : Labels.points N ↦
      ((fun j ↦ q.1.1 (Sum.inr j)), q.1.2) := by
  have h₁ : Continuous fun q : Labels.points N ↦ q.1.1 := continuous_fst.comp continuous_subtype_val
  exact (continuous_pi fun j ↦ (PiLp.continuous_apply 2 _ (Sum.inr j)).comp h₁).prodMk
    (continuous_snd.comp continuous_subtype_val)

/-- **The marked extremum**: the mark at a point of a member is the starting direction of its
turn times the cutoff, negated for a false sign. -/
def extremumMember (b : C(ExtSimplex l, Bool)) : MarkedSimplex kk l where
  toTangSimplex := cellExtremum M up h hk
  mark := ⟨fun q ↦
      (endCutoff M (fun j ↦ q.1.1 (Sum.inr j)) q.1.2 * signOf (b q.1.2)) •
        DimensionOne.startVector M q.1.2,
    (((continuous_endCutoff M).comp continuous_pointPosition).mul
      ((continuous_of_discreteTopology (f := signOf)).comp
        (b.continuous.comp (continuous_snd.comp continuous_subtype_val)))).smul
      ((M.smooth_dir.continuous.comp (continuous_subtype_val.comp
        (continuous_snd.comp continuous_subtype_val))).finSnoc continuous_const)⟩

variable {M up h hk} {b : C(ExtSimplex l, Bool)}

/-- The mark at a point. -/
theorem markAt_extremumMember {x : Total 0 (k + 1) l}
    (hx : x ∈ (extremumMember M up h hk b).M) :
    (extremumMember M up h hk b).markAt hx =
      (endCutoff M x.2.1 x.2.2 * signOf (b x.2.2)) • DimensionOne.startVector M x.2.2 :=
  rfl

/-- At the origins the mark is the starting direction of the turn with the sign. -/
theorem markAt_extremumMember_origin {s : ExtSimplex l}
    (hx : ((0 : Fin 0 → ℝ), (0 : Fin (k + 1) → ℝ), s) ∈ (extremumMember M up h hk b).M) :
    (extremumMember M up h hk b).markAt hx = signOf (b s) • DimensionOne.startVector M s := by
  simp [markAt_extremumMember]

/-- The marked extremum only depends on the directions over the simplex, the turn and the sign. -/
theorem extremumMember_congr {M' : Member k l} {h' : ∀ (s : ExtSimplex l) i, |M'.dir s.1 i| ≤ 1}
    {b' : C(ExtSimplex l, Bool)} (hd : ∀ s : ExtSimplex l, M.dir s.1 = M'.dir s.1)
    (ht : M.turn = M'.turn) (hb : ∀ s, b s = b' s) :
    extremumMember M up h hk b = extremumMember M' up h' hk b' := by
  refine MarkedSimplex.ext_mark (Curve.tangle_congr (extremumCurve M up)
    (C' := extremumCurve M' up) (fun τ s ↦ ?_) (funext fun q ↦ ?_) _ _) fun q _ _ ↦ ?_
  · change DimensionOne.bentPath M up (τ, s.1) = DimensionOne.bentPath M' up (τ, s.1)
    simp only [DimensionOne.bentPath, hd]
  · change DimensionOne.bentLine M up q = DimensionOne.bentLine M' up q
    simp only [DimensionOne.bentLine, DimensionOne.bentDirection, DimensionOne.startVector, ht, hd]
  · change (endCutoff M (fun j ↦ q.1 (Sum.inr j)) q.2 * signOf (b q.2)) •
        DimensionOne.startVector M q.2 =
      (endCutoff M' (fun j ↦ q.1 (Sum.inr j)) q.2 * signOf (b' q.2)) •
        DimensionOne.startVector M' q.2
    simp only [endCutoff, DimensionOne.startVector, hd, hb]

/-- **Marked extrema commute with maps of vertices.** -/
theorem extremumMember_spatial {m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) :
    (extremumMember M up h hk b).spatial f =
      extremumMember (M.spatial f) up (fun s ↦ h (ExtSimplex.map f s)) hk
        (b.comp ⟨ExtSimplex.map f, ExtSimplex.continuous_map f⟩) :=
  MarkedSimplex.ext_mark ((Curve.tangle_spatial _ _ f).trans
    (Curve.tangle_congr ((extremumCurve M up).spatial f) (C' := extremumCurve (M.spatial f) up)
      (fun _ _ ↦ rfl) (funext fun _ ↦ rfl) _ _)) fun _ _ _ ↦ rfl

/-- The curves pass through the origin at the time zero. -/
theorem extremumCurve_path_zero (σ : Fin (l + 1) → ℝ) : (extremumCurve M up).path (0, σ) = 0 :=
  funext fun i ↦ by
    cases i using Fin.lastCases with
    | cast i => simp [DimensionOne.extremumCurve_path_castSucc, bend_eq_self]
    | last => simp [DimensionOne.extremumCurve_path_last]

/-- The origin lies on the extremum. -/
theorem origin_mem_extremumMember (s : ExtSimplex l) :
    (((0 : Fin 0 → ℝ), (0 : Fin (k + 1) → ℝ), s) : Total 0 (k + 1) l) ∈
      (extremumMember M up h hk b).M := by
  obtain rfl : kk = fun _ ↦ 1 := funext hk
  exact DimensionOne.origin_mem_extremum M up h s

/-- **Exactly the origins are horizontal.** -/
theorem isHorizontal_extremumMember_iff {x : Total 0 (k + 1) l}
    (hx : x ∈ (extremumMember M up h hk b).M) :
    IsHorizontal (extremumMember M up h hk b).M x ↔ x.2.1 = 0 := by
  refine ((extremumCurve M up).isHorizontal_iff (isPlaced_standardIntervals M up h hk) hx).trans
    ⟨fun e ↦ ?_, fun e ↦ ?_⟩
  · rw [hx.2, DimensionOne.eq_zero_of_velocity_eq_zero M up e, extremumCurve_path_zero]
  · rw [e, ← extremumCurve_path_zero (M := M) (up := up) x.2.2.1, (extremumCurve M up).coord_path]
    simp [extremumCurve]

/-- The curve through an origin has the height of the parabola. -/
theorem heightDeriv_origin (s : ExtSimplex l) :
    heightDeriv ((extremumCurve M up).parameterAt ((0 : Fin 0 → ℝ), 0, s)) 2 = 8 * signOf up := by
  have hc : (extremumCurve M up).coord (0, s.1) = 0 := by
    rw [← extremumCurve_path_zero (M := M) (up := up) s.1, (extremumCurve M up).coord_path]
  rw [Curve.heightDeriv_parameterAt, hc]
  simp only [DimensionOne.extremumCurve_path_last]
  simp [iteratedDeriv_const_mul_field]
  ring

/-- The curve through an origin starts in the starting direction. -/
theorem deriv_parameterAt_origin (s : ExtSimplex l) :
    deriv ((extremumCurve M up).parameterAt ((0 : Fin 0 → ℝ), 0, s)) 0 =
      DimensionOne.startVector M s := by
  have hc : (extremumCurve M up).coord (0, s.1) = 0 := by
    rw [← extremumCurve_path_zero (M := M) (up := up) s.1, (extremumCurve M up).coord_path]
  have hd : HasDerivAt (fun t : ℝ ↦ (extremumCurve M up).path (t, s.1))
      ((extremumCurve M up).velocity (0, s.1)) 0 := by
    rw [← (extremumCurve M up).fderiv_path 0 s]
    exact ((extremumCurve M up).smooth_path.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 s.1))
  rw [show (extremumCurve M up).parameterAt ((0 : Fin 0 → ℝ), 0, s) =
      fun t ↦ (extremumCurve M up).path (t, s.1) from funext fun t ↦ by
        change (extremumCurve M up).path (_ + t, s.1) = _
        rw [hc, zero_add], hd.deriv, ← (extremumCurve M up).line_zero 0 s]
  exact (DimensionOne.bentLine_zero M up s 0).trans (M.turn_zero s)

/-- The member has the curve as a parameter at the origins. -/
theorem isCurveAt_extremumMember (s : ExtSimplex l) :
    IsCurveAt (extremumMember M up h hk b).M ((0 : Fin 0 → ℝ), 0, s)
      ((extremumCurve M up).parameterAt ((0 : Fin 0 → ℝ), 0, s)) :=
  (extremumCurve M up).isCurveAt (isPlaced_standardIntervals M up h hk)
    (origin_mem_extremumMember (h := h) (hk := hk) (b := b) s)

/-- **At the origins of the rising extremum there are minima.** -/
theorem isMinimum_extremumMember (s : ExtSimplex l) :
    IsMinimum (extremumMember M true h hk b).M ((0 : Fin 0 → ℝ), 0, s) :=
  ⟨(isHorizontal_extremumMember_iff (origin_mem_extremumMember s)).2 rfl, _,
    isCurveAt_extremumMember s, by rw [heightDeriv_origin]; norm_num [signOf]⟩

/-- **At the origins of the falling extremum there are marked maxima.** -/
theorem isMaximum_extremumMember (s : ExtSimplex l) :
    IsMaximum (extremumMember M false h hk b).M ((0 : Fin 0 → ℝ), 0, s)
      (signOf (b s) • DimensionOne.startVector M s) := by
  refine ⟨(isHorizontal_extremumMember_iff (origin_mem_extremumMember s)).2 rfl, _,
    isCurveAt_extremumMember s, by rw [heightDeriv_origin]; norm_num [signOf], ?_⟩
  rw [deriv_parameterAt_origin, smul_dotProduct, smul_eq_mul]
  refine mul_ne_zero (signOf_ne_zero _) ?_
  simpa [dotProduct, DimensionOne.startVector, Fin.sum_univ_castSucc] using
    M.dotProduct_dir_ne_zero s

/-- The falling extremum has no minimum at the origins. -/
theorem not_isMinimum_extremumMember (s : ExtSimplex l) :
    ¬ IsMinimum (extremumMember M false h hk b).M ((0 : Fin 0 → ℝ), 0, s) := fun e ↦ by
  have hpos := IsMinimum.pos (extremumMember M false h hk b).toPBordSimplex
    (origin_mem_extremumMember (h := h) (hk := hk) (b := b) s) e (isCurveAt_extremumMember s)
  rw [heightDeriv_origin] at hpos
  norm_num [signOf] at hpos

/-- The boxes contain the points with small horizontal coordinates and moderate height. -/
theorem path_mem_boxFamily_iff (τ : ℝ) (s : ExtSimplex l) (hk : ∀ i, kk i = 1)
    (h : ∀ (s : ExtSimplex l) i, |M.dir s.1 i| ≤ 1) :
    ((extremumCurve M up).path (τ, s.1), s) ∈ boxFamily (fun i ↦ standardIntervals (kk i) l) ↔
      signOf up * (4 * τ ^ 2) ∈ Ioo (-3 : ℝ) 3 := by
  obtain rfl : kk = fun _ ↦ 1 := funext hk
  refine ⟨fun e ↦ ?_, fun e i ↦ ?_⟩
  · have := e (Fin.last k)
    simp only [DimensionOne.extremumCurve_path_last] at this
    norm_num [standardIntervals] at this ⊢
    exact this
  · cases i using Fin.lastCases with
    | cast i =>
      simp only [DimensionOne.extremumCurve_path_castSucc]
      have hb : |DimensionOne.bend τ * M.dir s.1 i| ≤ 1 / 2 := by
        rw [abs_mul]
        exact (mul_le_mul (DimensionOne.abs_bend_le τ) (h s i) (abs_nonneg _)
          (by norm_num)).trans_eq (mul_one _)
      obtain ⟨h₁, h₂⟩ := abs_le.1 hb
      norm_num [standardIntervals]
      constructor <;> linarith
    | last =>
      simp only [DimensionOne.extremumCurve_path_last]
      norm_num [standardIntervals] at e ⊢
      exact e

/-- A smaller parameter keeps the height between zero and that of the larger. -/
theorem height_mem_of_abs_le {J : Set ℝ} (hJ : J.OrdConnected) (h₀ : (0 : ℝ) ∈ J) {τ a : ℝ}
    (hle : |τ| ≤ |a|) (ha : signOf up * (4 * a ^ 2) ∈ J) : signOf up * (4 * τ ^ 2) ∈ J := by
  have hsq : τ ^ 2 ≤ a ^ 2 := sq_le_sq.2 hle
  refine hJ.uIcc_subset h₀ ha (Set.mem_uIcc.2 ?_)
  cases up
  · exact Or.inr ⟨by norm_num [signOf]; linarith, by norm_num [signOf]; positivity⟩
  · exact Or.inl ⟨by norm_num [signOf]; positivity, by norm_num [signOf]; linarith⟩

/-- **The members are one arc through the origin**, when this is new. -/
theorem isArcMember_extremumMember {P₀ : PointCondition k}
    (h₀ : ∀ s, ¬ P₀ (extremumMember M up h hk b).M ((0 : Fin 0 → ℝ), 0, s)
      (signOf (b s) • DimensionOne.startVector M s)) :
    IsArcMember P₀ (extremumMember M up h hk b) where
  isNewPoint_of_isHorizontal x hx hh := by
    obtain ⟨x₀, x₁, s⟩ := x
    obtain rfl : x₁ = 0 := (isHorizontal_extremumMember_iff hx).1 hh
    obtain rfl : x₀ = 0 := Subsingleton.elim _ _
    exact ⟨hx, hh, (markAt_extremumMember_origin hx).symm ▸ h₀ s⟩
  isPreconnected s J hJ := by
    rintro ⟨y, ⟨hy, hh, -⟩, hyJ⟩
    obtain rfl : y = 0 := (isHorizontal_extremumMember_iff hy).1 hh
    set T := {τ : ℝ | signOf up * (4 * τ ^ 2) ∈ J ∩ Ioo (-3 : ℝ) 3}
    have hT : T.OrdConnected := ⟨fun a ha c hc τ hτ ↦ by
      have hJ' := hJ.inter (ordConnected_Ioo (a := (-3 : ℝ)) (b := 3))
      have h00 : (0 : ℝ) ∈ J ∩ Ioo (-3 : ℝ) 3 := ⟨hyJ, by norm_num⟩
      rcases le_max_iff.1 (abs_le_max_abs_abs hτ.1 hτ.2) with e | e
      · exact height_mem_of_abs_le hJ' h00 e ha
      · exact height_mem_of_abs_le hJ' h00 e hc⟩
    have e : {z ∈ memberSet (extremumMember M up h hk b) s | z (Fin.last k) ∈ J} =
        (fun τ ↦ (extremumCurve M up).path (τ, s.1)) '' T := by
      ext z
      constructor
      · rintro ⟨hz, hzJ⟩
        obtain ⟨hbox, τ, hτ⟩ := (extremumCurve M up).mem_carrier_iff.1 hz
        replace hτ : z = (extremumCurve M up).path (τ, s.1) := hτ
        subst hτ
        rw [DimensionOne.extremumCurve_path_last] at hzJ
        exact ⟨τ, ⟨hzJ, (path_mem_boxFamily_iff τ s hk h).1 hbox⟩, rfl⟩
      · rintro ⟨τ, ⟨hτJ, hτ⟩, rfl⟩
        refine ⟨(extremumCurve M up).mem_carrier_iff.2
          ⟨(path_mem_boxFamily_iff τ s hk h).2 hτ, τ, rfl⟩, ?_⟩
        change (extremumCurve M up).path (τ, s.1) (Fin.last k) ∈ J
        rwa [DimensionOne.extremumCurve_path_last]
    rw [e]
    exact hT.isPreconnected.image _
      ((extremumCurve M up).smooth_path.continuous.comp
        (continuous_id.prodMk continuous_const)).continuousOn

end TangleGeneral.Generation
