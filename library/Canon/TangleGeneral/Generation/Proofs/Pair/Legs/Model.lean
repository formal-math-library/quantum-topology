import Canon.Lemmas.Bordism.Higher.IntSimplex
import Canon.Tangle.Higher.Point
import Canon.TangleGeneral.Generation.Proofs.Pair.Cubic
import Canon.TangleGeneral.Generation.Proofs.Pair.DataCentre

/-!
# The standard data of a pair and their move to the middle of a standard cell

Intervals, a centre in a cell, a nonnegative excess, a smooth horizontal unit direction, a sign
and a turn at the centre give standard data: the straight arc within the radius, with the standard
cubic as height, marked by the velocities.  Moving the intervals linearly to the standard ones,
the centre to the middle of the cell and the excess to zero deforms them to the standard model of
their direction, sign and turn.

## Main definitions

* `TangleGeneral.Generation.StandardParams`: what standard data are made from.
* `TangleGeneral.Generation.StandardParams.toData`: the standard data.
* `TangleGeneral.Generation.PairData.standardParams`: those of pair data.
* `TangleGeneral.Generation.centreDeformation`: the move, as a deformation of pair data.

## Main results

* `TangleGeneral.Generation.StandardParams.agree_toData`: dependence on the values alone.
* `TangleGeneral.Generation.centreDeformation_zero`, `centreDeformation_one`: the two ends.
-/

open Set Filter HigherBord HigherTangle
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.Generation

variable {k l m : ℕ}

variable (kk : Fin (k + 1) → ℕ) (c : ∀ i, Fin (kk i))

/-- What standard data of a pair are made from. -/
structure StandardParams (l : ℕ) where
  /-- The intervals. -/
  I : ∀ i, IntSimplex (kk i) l
  /-- The gap of the last direction is not empty. -/
  gap_lt : ∀ s, gapLo I c s (Fin.last k) < gapHi I c s (Fin.last k)
  /-- The centre. -/
  centre : ExtSimplex l → Fin k → ℝ
  /-- The centre is smooth. -/
  smooth_centre : ExtSimplex.IsSmooth centre
  /-- The centre is in the cell. -/
  mem_cell : ∀ s, InCell I c centre s
  /-- The excess. -/
  excess : ExtSimplex l → ℝ
  /-- The excess is smooth. -/
  smooth_excess : ExtSimplex.IsSmooth excess
  /-- The excess is not negative. -/
  excess_nonneg : ∀ s, 0 ≤ excess s
  /-- The direction. -/
  dir : ExtSimplex l → Fin k → ℝ
  /-- The direction is smooth. -/
  smooth_dir : ExtSimplex.IsSmooth dir
  /-- It is a unit vector. -/
  dir_unit : ∀ s, dir s ⬝ᵥ dir s = 1
  /-- The sign. -/
  up : Bool
  /-- The turn at the centre. -/
  turn : ExtSimplex l × unitInterval → Fin (k + 1) → ℝ
  /-- The turn is continuous. -/
  continuous_turn : Continuous turn
  /-- It does not vanish. -/
  turn_ne_zero : ∀ p, turn p ≠ 0
  /-- It starts at the signed direction. -/
  turn_zero : ∀ s, turn (s, 0) = orientation up • Fin.snoc (α := fun _ ↦ ℝ) (dir s) 0
  /-- It ends at the upward vector. -/
  turn_one : ∀ s, turn (s, 1) = Pi.single (Fin.last k) 1

variable {kk c}

namespace StandardParams

variable (P : StandardParams kk c l) (c₀ : ℝ)

/-- The straight arc within the radius with the standard cubic. -/
def arc : PairArc k l :=
  PairArc.straight {q | |q.1| < cellRadius P.I c P.centre (OpenCurve.simplexPoint q.2)}
    (isOpen_lt continuous_fst.abs
      ((contDiff_cellRadius P.smooth_centre P.mem_cell).continuous.comp continuous_snd))
    (fun s ↦ by simpa using cellRadius_pos (P.mem_cell _))
    (fun s ↦ by
      rw [show {v : ℝ | (v, s.1) ∈ {q : ℝ × (Fin (l + 1) → ℝ) |
          |q.1| < cellRadius P.I c P.centre (OpenCurve.simplexPoint q.2)}} =
        Ioo (-cellRadius P.I c P.centre (OpenCurve.simplexPoint s.1))
          (cellRadius P.I c P.centre (OpenCurve.simplexPoint s.1)) from Set.ext fun v ↦
            (abs_lt : |v| < cellRadius P.I c P.centre (OpenCurve.simplexPoint s.1) ↔ _)]
      exact ordConnected_Ioo)
    (fun s₀ ↦ ⟨cellRadius P.I c P.centre (OpenCurve.simplexPoint s₀.1) + 1,
      ((((contDiff_cellRadius P.smooth_centre P.mem_cell).continuous.comp
        continuous_subtype_val).tendsto s₀).eventually (Iio_mem_nhds (lt_add_one _))).mono
          fun _ hs _ hv ↦ (hv.trans hs).le⟩)
    (fun x ↦ P.centre (OpenCurve.simplexPoint x)) (fun x ↦ P.dir (OpenCurve.simplexPoint x))
    (contDiff_comp_simplexPoint P.smooth_centre) (contDiff_comp_simplexPoint P.smooth_dir)
    (fun s e ↦ by simpa [e] using P.dir_unit (OpenCurve.simplexPoint s.1))
    (fun q ↦ standardHeight P.I c P.centre P.excess c₀ (OpenCurve.simplexPoint q.2) q.1)
    (contDiff_standardHeight P.smooth_centre P.mem_cell P.smooth_excess
      P.excess_nonneg).contDiffOn

/-- The times of the arc. -/
theorem times_arc (s : ExtSimplex l) :
    (P.arc c₀).times s = {v | |v| < cellRadius P.I c P.centre s} := by
  ext v
  simp [arc, PairArc.straight, PairArc.times, OpenCurve.simplexPoint_val]

/-- The curves of the arc. -/
theorem path_arc (v : ℝ) (s : ExtSimplex l) :
    (P.arc c₀).path (v, s.1) = Fin.snoc (α := fun _ ↦ ℝ) (P.centre s + v • P.dir s)
      (standardHeight P.I c P.centre P.excess c₀ s v) := by
  simp [arc, PairArc.straight, OpenCurve.simplexPoint_val]

/-- The height along the arc is the standard cubic. -/
theorem height_arc (s : ExtSimplex l) :
    (P.arc c₀).height s = standardHeight P.I c P.centre P.excess c₀ s :=
  funext fun v ↦ by simp [PairArc.height, path_arc]

/-- The horizontal velocity is the direction. -/
theorem dir_arc {s : ExtSimplex l} {v : ℝ} (hv : v ∈ (P.arc c₀).times s) :
    (P.arc c₀).dir s v = P.dir s :=
  funext fun i ↦ (PairArc.velocity_straight_castSucc _ _ _ _ _ _ _ _ _ _ _ _ hv i).trans
    (by rw [OpenCurve.simplexPoint_val])

/-- **The standard data.** -/
def toData : PairData kk c l where
  I := P.I
  arc := P.arc c₀
  cell s v hv i := by
    rw [times_arc] at hv
    refine mem_gap_of_abs_le (P.mem_cell s) ?_
    simp only [path_arc, Fin.snoc_castSucc, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_sub_cancel_left, abs_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg v) ?_) hv
    refine (abs_le_one_iff_mul_self_le_one).2 ((P.dir_unit s).le.trans' ?_)
    exact Finset.single_le_sum (f := fun j ↦ P.dir s j * P.dir s j)
      (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
  profile s := by
    obtain ⟨hd, hdr, -⟩ := halfWidth_bounds (P.mem_cell s) (P.excess_nonneg s)
    rw [height_arc, times_arc]
    refine isPairProfile_standardHeight (P.mem_cell s) (P.excess_nonneg s) (P.gap_lt s) ?_ ?_
    · rwa [mem_ofPred_eq, abs_neg, abs_of_pos hd]
    · rwa [mem_ofPred_eq, abs_of_pos hd]
  unit s := by
    rw [P.dir_arc c₀ ((P.arc c₀).zero_mem s)]
    exact P.dir_unit s
  up := P.up
  turn q := P.turn q.2
  continuousOn_turn := (P.continuous_turn.comp continuous_snd).continuousOn
  turn_ne_zero _ _ := P.turn_ne_zero _
  turn_zero s v hv := by
    rw [P.turn_zero, P.dir_arc c₀ hv]
  turn_one s _ _ := P.turn_one s
  mark p := (P.arc c₀).velocity p.2 p.1
  continuousOn_mark := (P.arc c₀).continuousOn_velocity
  mark_pos _ _ hv := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    fun e ↦ (P.arc c₀).velocity_ne_zero hv (dotProduct_self_eq_zero.1 e.symm)

/-- The least slopes of standard data lie in each cone which contains the given number. -/
theorem hasSlopes_toData {J : Set ℝ} (hJ : ∀ a : ℝ, 0 < a → ∀ x ∈ J, a * x ∈ J)
    (hc₀ : c₀ ∈ J) : (P.toData c₀).HasSlopes J := fun s ↦ by
  change deriv ((P.arc c₀).height s) 0 ∈ J
  rw [height_arc]
  exact deriv_standardHeight_mem (P.mem_cell s) (P.excess_nonneg s) (P.gap_lt s) hJ hc₀

/-- **Standard data depend on the values alone**, also over a map of vertices. -/
theorem agree_comap_toData (f : Fin (m + 1) → Fin (l + 1)) (Q : StandardParams kk c m)
    (hI : ∀ i, (P.I i).spatial f = Q.I i) (hup : P.up = Q.up)
    (hz : ∀ s, P.centre (ExtSimplex.map f s) = Q.centre s)
    (he : ∀ s, P.excess (ExtSimplex.map f s) = Q.excess s)
    (hu : ∀ s, P.dir (ExtSimplex.map f s) = Q.dir s)
    (hturn : ∀ s t, ∃ a : ℝ, 0 < a ∧ Q.turn (s, t) = a • P.turn (ExtSimplex.map f s, t)) :
    ((P.toData c₀).comap f).Agree (Q.toData c₀) := by
  have hI' : ((P.toData c₀).comap f).I = (Q.toData c₀).I := funext hI
  have hr : ∀ s, cellRadius P.I c P.centre (ExtSimplex.map f s) = cellRadius Q.I c Q.centre s :=
    fun s ↦ by simp only [cellRadius, gapLo, gapHi, ← hI, ← hz, IntSimplex.spatial_a,
      IntSimplex.spatial_b]
  have hh : ∀ s, standardHeight P.I c P.centre P.excess c₀ (ExtSimplex.map f s) =
      standardHeight Q.I c Q.centre Q.excess c₀ s := fun s ↦ funext fun v ↦ by
    simp only [standardHeight, stiffness, tiltTerm, halfWidth, hr, gapLo, gapHi, topLevel,
      botLevel, ← hI, ← he, IntSimplex.spatial_a, IntSimplex.spatial_b]
  have ht : ∀ s, ((P.toData c₀).comap f).arc.times s = (Q.toData c₀).arc.times s := fun s ↦ by
    change (P.arc c₀).times (ExtSimplex.map f s) = (Q.arc c₀).times s
    rw [times_arc, times_arc, hr]
  have hp : ∀ (s : ExtSimplex m) (v : ℝ),
      ((P.toData c₀).comap f).arc.path (v, s.1) = (Q.toData c₀).arc.path (v, s.1) := fun s v ↦ by
    change (P.arc c₀).path (v, (ExtSimplex.map f s).1) = (Q.arc c₀).path (v, s.1)
    rw [path_arc, path_arc, hz, hu, hh]
  refine ⟨hI', hup, fun s ↦ ?_, fun s v _ ↦ hp s v, fun s v _ ↦ ?_, fun s v _ t ↦ hturn s t⟩
  · ext v
    simp only [PairData.boxedTimes, mem_ofPred_eq, ht, hp, hI']
  · change deriv (fun u ↦ ((P.toData c₀).comap f).arc.path (u, s.1)) v =
      deriv (fun u ↦ (Q.toData c₀).arc.path (u, s.1)) v
    rw [funext (hp s)]

/-- Standard data of parameters with the same values agree. -/
theorem agree_toData (Q : StandardParams kk c l) (hI : P.I = Q.I) (hup : P.up = Q.up)
    (hz : ∀ s, P.centre s = Q.centre s) (he : ∀ s, P.excess s = Q.excess s)
    (hu : ∀ s, P.dir s = Q.dir s)
    (hturn : ∀ s t, ∃ a : ℝ, 0 < a ∧ Q.turn (s, t) = a • P.turn (s, t)) :
    (P.toData c₀).Agree (Q.toData c₀) := by
  have h := P.agree_comap_toData c₀ id Q (fun i ↦ by rw [IntSimplex.spatial_id, hI]) hup
    (fun s ↦ by rw [ExtSimplex.map_id]; exact hz s) (fun s ↦ by rw [ExtSimplex.map_id]; exact he s)
    (fun s ↦ by rw [ExtSimplex.map_id]; exact hu s)
    (fun s t ↦ by rw [ExtSimplex.map_id]; exact hturn s t)
  have h₀ : (P.toData c₀).Agree ((P.toData c₀).comap id) := by
    refine ⟨funext fun i ↦ (IntSimplex.spatial_id _).symm, rfl, fun s ↦ ?_, fun s v _ ↦ ?_,
      fun s v _ ↦ ?_, fun s v _ t ↦ ⟨1, one_pos, ?_⟩⟩
    · ext v
      change v ∈ (P.arc c₀).times s ∧ ((P.arc c₀).path (v, s.1), s) ∈ boxFamily P.I ↔
        v ∈ (P.arc c₀).times (ExtSimplex.map id s) ∧
          ((P.arc c₀).path (v, (ExtSimplex.map id s).1), s) ∈
            boxFamily fun i ↦ (P.I i).spatial id
      simp only [ExtSimplex.map_id, IntSimplex.spatial_id]
    · change (P.arc c₀).path (v, s.1) = (P.arc c₀).path (v, (ExtSimplex.map id s).1)
      rw [ExtSimplex.map_id]
    · change (P.arc c₀).velocity s v = (P.arc c₀).velocity (ExtSimplex.map id s) v
      rw [ExtSimplex.map_id]
    · change P.turn (ExtSimplex.map id s, t) = (1 : ℝ) • P.turn (s, t)
      rw [ExtSimplex.map_id, one_smul]
  exact h₀.trans h

/-- The middle of the cell of standard intervals. -/
def middle (c : ∀ i, Fin (kk i)) (i : Fin k) : ℝ :=
  4 * ((c i.castSucc : ℕ) : ℝ)

omit P in
/-- A point between two ends mixes with a point between two others to one between the mixed
ends. -/
theorem mix_lt_mix {τ a b a' b' : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (h : a < b) (h' : a' < b') :
    (1 - τ) * a + τ * a' < (1 - τ) * b + τ * b' := by
  rcases hτ.1.eq_or_lt with rfl | h₀
  · simpa using h
  · nlinarith [mul_le_mul_of_nonneg_left h.le (sub_nonneg.2 hτ.2), mul_lt_mul_of_pos_left h' h₀]

variable (w : Fin (l + 1) → ℝ)

omit P in
/-- The ramp of the deformations weighs the convex combinations of intervals. -/
theorem vertexRamp_eq (s : ExtSimplex l) :
    vertexRamp w s.1 = Real.smoothTransition (ExtSimplex.affine w s) :=
  congrArg Real.smoothTransition (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

omit P in
/-- The ramp is smooth on the extended simplex. -/
theorem isSmooth_vertexRamp : ExtSimplex.IsSmooth fun s : ExtSimplex l ↦ vertexRamp w s.1 :=
  ⟨vertexRamp w, contDiff_vertexRamp w, fun _ ↦ rfl⟩

/-- **The move to the middle of the standard cell.** -/
def moved : StandardParams kk c l where
  I i := IntSimplex.conv w (P.I i) (standardIntervals (kk i) l)
  gap_lt s := by
    simp only [gapLo, gapHi, IntSimplex.conv, ← vertexRamp_eq]
    exact mix_lt_mix (vertexRamp_mem w s.1) (P.gap_lt s) (by
      simp only [standardIntervals, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      linarith)
  centre s := (1 - vertexRamp w s.1) • P.centre s + vertexRamp w s.1 • middle c
  smooth_centre := (((ExtSimplex.isSmooth_const 1).sub (isSmooth_vertexRamp w)).smul
    P.smooth_centre).add ((isSmooth_vertexRamp w).smul (ExtSimplex.isSmooth_const _))
  mem_cell s i := by
    simp only [gapLo, gapHi, IntSimplex.conv, ← vertexRamp_eq]
    exact ⟨mix_lt_mix (vertexRamp_mem w s.1) (P.mem_cell s i).1 (by
        simp [standardIntervals, middle]),
      mix_lt_mix (vertexRamp_mem w s.1) (P.mem_cell s i).2 (by
        simp [standardIntervals, middle]; linarith)⟩
  excess s := (1 - vertexRamp w s.1) * P.excess s
  smooth_excess := ((ExtSimplex.isSmooth_const 1).sub (isSmooth_vertexRamp w)).mul P.smooth_excess
  excess_nonneg s := mul_nonneg (sub_nonneg.2 (vertexRamp_mem w s.1).2) (P.excess_nonneg s)
  dir := P.dir
  smooth_dir := P.smooth_dir
  dir_unit := P.dir_unit
  up := P.up
  turn := P.turn
  continuous_turn := P.continuous_turn
  turn_ne_zero := P.turn_ne_zero
  turn_zero := P.turn_zero
  turn_one := P.turn_one

/-- **The standard model** of the direction, sign and turn. -/
def model : StandardParams kk c l :=
  { P with
    I := fun i ↦ standardIntervals (kk i) l
    gap_lt := fun _ ↦ by
      simp only [gapLo, gapHi, standardIntervals, Fin.val_castSucc, Fin.val_succ, Nat.cast_add,
        Nat.cast_one]
      linarith
    centre := fun _ ↦ middle c
    smooth_centre := ExtSimplex.isSmooth_const _
    mem_cell := fun _ i ↦ by
      constructor <;> simp [gapLo, gapHi, standardIntervals, middle]; linarith
    excess := fun _ ↦ 0
    smooth_excess := ExtSimplex.isSmooth_const 0
    excess_nonneg := fun _ ↦ le_rfl }

/-- Without moving nothing changes. -/
theorem agree_moved_zero : ((P.moved fun _ ↦ 0).toData c₀).Agree (P.toData c₀) :=
  agree_toData _ c₀ P (funext fun _ ↦ IntSimplex.conv_eq_left (fun _ ↦ rfl) _ _) rfl
    (fun s ↦ by simp [moved])
    (fun s ↦ by simp [moved]) (fun _ ↦ rfl)
    fun _ _ ↦ ⟨1, one_pos, (one_smul _ _).symm⟩

/-- **The move ends at the standard model.** -/
theorem agree_moved_one : ((P.moved fun _ ↦ 1).toData c₀).Agree (P.model.toData c₀) :=
  agree_toData _ c₀ P.model (funext fun _ ↦ IntSimplex.conv_eq_right (fun _ ↦ rfl) _ _) rfl
    (fun s ↦ by simp [moved, model])
    (fun s ↦ by simp [moved, model]) (fun _ ↦ rfl)
    fun _ _ ↦ ⟨1, one_pos, (one_smul _ _).symm⟩

end StandardParams

namespace PairData

variable (D : PairData kk c l)

/-- The horizontal velocity at time `0` is smooth. -/
theorem isSmooth_dir_zero : ExtSimplex.IsSmooth fun s ↦ D.arc.dir s 0 := by
  have hd : ContDiffOn ℝ ∞ (fun q ↦ fderiv ℝ D.arc.path q (1, 0)) D.arc.domain :=
    (D.arc.smooth.fderiv_of_isOpen (m := ∞) D.arc.isOpen_domain le_rfl).clm_apply contDiffOn_const
  have hs : ContDiff ℝ ∞ fun x ↦ (OpenCurve.simplexPoint (l := l) x).1 :=
    contDiff_comp_simplexPoint (g := Subtype.val) ⟨id, contDiff_id, fun _ ↦ rfl⟩
  refine ⟨fun x i ↦ fderiv ℝ D.arc.path (0, (OpenCurve.simplexPoint x).1) (1, 0) i.castSucc,
    contDiff_pi.2 fun i ↦ contDiffOn_univ.1 ((contDiffOn_pi.1 hd i.castSucc).comp
      (contDiff_const.prodMk hs).contDiffOn fun x _ ↦
        D.arc.zero_mem (OpenCurve.simplexPoint x)), fun s ↦ funext fun i ↦ ?_⟩
  dsimp only
  rw [OpenCurve.simplexPoint_val]
  exact congrFun (D.arc.velocity_eq_fderiv (s := s) (D.arc.zero_mem s)).symm i.castSucc

/-- The intervals, centre, excess, direction, sign and turn at time `0` of pair data. -/
def standardParams : StandardParams kk c l where
  I := D.I
  gap_lt := D.gapLo_lt_gapHi
  centre := D.centre
  smooth_centre := D.isSmooth_centre
  mem_cell := D.inCell_centre
  excess := D.excess
  smooth_excess := D.isSmooth_excess
  excess_nonneg s := (D.excess_pos s).le
  dir s := D.arc.dir s 0
  smooth_dir := D.isSmooth_dir_zero
  dir_unit := D.unit
  up := D.up
  turn p := D.turn (0, p.1, p.2)
  continuous_turn := D.continuousOn_turn.comp_continuous
    (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)) fun p ↦ D.arc.zero_mem p.1
  turn_ne_zero p := D.turn_ne_zero _ (D.arc.zero_mem p.1)
  turn_zero s := D.turn_zero s 0 (D.arc.zero_mem s)
  turn_one s := D.turn_one s 0 (D.arc.zero_mem s)

end PairData

variable (kk c) in
/-- **The move of standard data to the standard model**, keeping the least slopes in a cone. -/
def centreDeformation {J : Set ℝ} (hJ : ∀ a : ℝ, 0 < a → ∀ x ∈ J, a * x ∈ J) {c₀ : ℝ}
    (hc₀ : c₀ ∈ J) : PairDeformation kk c J where
  deform w D := (D.standardParams.moved w).toData c₀
  agree w D D' _ h := by
    refine StandardParams.agree_toData _ c₀ _ ?_ h.up_eq (fun s ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_)
      fun s t ↦ h.turn_eq s 0 (D.zero_mem_boxedTimes s) t
    · exact congrArg (fun I i ↦ IntSimplex.conv w (I i) (standardIntervals (kk i) _)) h.I_eq
    · simp only [StandardParams.moved, PairData.standardParams, h.centre_eq s]
    · simp only [StandardParams.moved, PairData.standardParams, h.excess_eq s]
    · exact funext fun i ↦ congrFun (h.velocity_eq (D.zero_mem_boxedTimes s)) i.castSucc
  comap f w D _ := by
    refine StandardParams.agree_comap_toData _ c₀ f _ (fun i ↦ IntSimplex.conv_spatial f w _ _)
      rfl (fun s ↦ ?_) (fun s ↦ ?_) (fun s ↦ rfl) fun s t ↦ ⟨1, one_pos, (one_smul _ _).symm⟩
    · simp only [StandardParams.moved, PairData.standardParams, vertexRamp_comp,
        PairData.centre_comap, ExtSimplex.map_val]
    · simp only [StandardParams.moved, PairData.standardParams, vertexRamp_comp,
        PairData.excess_comap, ExtSimplex.map_val]
  slopes w D _ := StandardParams.hasSlopes_toData _ c₀ hJ hc₀

variable {J : Set ℝ} (hJ : ∀ a : ℝ, 0 < a → ∀ x ∈ J, a * x ∈ J) {c₀ : ℝ} (hc₀ : c₀ ∈ J)
  (D : PairData kk c l)

/-- The move starts at the standard data of the given ones. -/
theorem centreDeformation_zero :
    ((centreDeformation kk c hJ hc₀).deform (fun _ ↦ 0) D).Agree (D.standardParams.toData c₀) :=
  D.standardParams.agree_moved_zero c₀

/-- **It ends at the standard model.** -/
theorem centreDeformation_one :
    ((centreDeformation kk c hJ hc₀).deform (fun _ ↦ 1) D).Agree
      (D.standardParams.model.toData c₀) :=
  D.standardParams.agree_moved_one c₀

end TangleGeneral.Generation
