import Canon.TangleGeneral.Values.Proofs.Exchange.Members.CornerPath
import Canon.TangleGeneral.Values.Proofs.ForcedUnits.Paths

/-!
# Intervals moving from the corner of the cubic to the configuration of a pair

Along an edge of parameters there are three stages.  In the second the scale of the last direction
grows from a quarter to one and the sides of the last `c` depths before the three directions move
from far out to the walls at eight, in the third the others follow.  At the start the intervals are
those of the planar members at the corner of the cubic.

## Main definitions

* `TangleGeneral.Values.seamPhase`, `seamTime`: the stages.
* `TangleGeneral.Values.seamIntervals`: the intervals on the faces of the corner.

## Main results

* `TangleGeneral.Values.seamIntervals_side`: the sides avoid zero and are bounded.
* `TangleGeneral.Values.seamIntervals_spatial_zero`: **the start.**
-/

open CategoryTheory Opposite Set CobordismLow HigherBord
open CobordismLow.Local (pairIndex)
open CobordismLow.Sites (pairGrid)
open CobordismGeneral.Values (consIndex)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Values

/-- The values at the two vertices of the time of a stage of the edge. -/
def seamPhase (i : ℕ) : Fin 2 → ℝ := ![-(i : ℝ), 3 - i]

/-- The time of a stage of the edge. -/
def seamTime (i : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition (3 * t - i)

/-- It lies between zero and one. -/
theorem seamTime_mem (i : ℕ) (t : ℝ) : seamTime i t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- It is smooth. -/
theorem contDiff_seamTime (i : ℕ) : ContDiff ℝ ∞ (seamTime i) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- Each stage waits for the one before. -/
theorem seamTime_eq_zero_or (i : ℕ) (t : ℝ) : seamTime (i + 1) t = 0 ∨ seamTime i t = 1 := by
  rcases le_total (3 * t - i) 1 with h | h
  · exact Or.inl (Real.smoothTransition.zero_of_nonpos (by push_cast; linarith))
  · exact Or.inr (Real.smoothTransition.one_of_one_le h)

/-- The stages run from zero to one. -/
theorem seamTime_ends {i : ℕ} (hi : i ≤ 2) : seamTime i 0 = 0 ∧ seamTime i 1 = 1 := by
  have h : (i : ℝ) ≤ 2 := by exact_mod_cast hi
  exact ⟨Real.smoothTransition.zero_of_nonpos (by simp),
    Real.smoothTransition.one_of_one_le (by linarith)⟩

/-- The time of a stage on the extended edge. -/
theorem smoothTransition_affine_seamPhase (i : ℕ) (s : ExtSimplex 1) :
    Real.smoothTransition (ExtSimplex.affine (seamPhase i) s) = seamTime i (s.1 1) := by
  refine congrArg Real.smoothTransition ?_
  have h := s.2
  rw [Fin.sum_univ_two] at h
  show ∑ a, s.1 a * seamPhase i a = _
  rw [Fin.sum_univ_two, show s.1 0 = 1 - s.1 1 by linarith]
  simp [seamPhase]
  ring

/-- The scale of the last direction. -/
def seamScale (t : ℝ) : ℝ :=
  (1 + 3 * seamTime 1 t) / 4

/-- It is a quarter to one. -/
theorem seamScale_mem (t : ℝ) : seamScale t ∈ Icc (1 / 4 : ℝ) 1 := by
  obtain ⟨h₀, h₁⟩ := seamTime_mem 1 t
  constructor <;> simp only [seamScale] <;> linarith

/-- It is smooth. -/
theorem contDiff_seamScale : ContDiff ℝ ∞ seamScale :=
  (contDiff_const.add (contDiff_const.mul (contDiff_seamTime 1))).div_const 4

/-- **The intervals of the three directions**: those of the cubic, the last scaled. -/
def seamGrid : SolidGrid ℝ ((consIndex (.mk 1) 2).obj pairIndex) where
  lo r y t := (if r = 2 then 4 * seamScale t else 1) * cubicGrid.lo r y t
  hi r y t := (if r = 2 then 4 * seamScale t else 1) * cubicGrid.hi r y t
  contDiff_lo r y := by
    refine ContDiff.mul ?_ (cubicGrid.contDiff_lo r y)
    split_ifs
    exacts [contDiff_const.mul contDiff_seamScale, contDiff_const]
  contDiff_hi r y := by
    refine ContDiff.mul ?_ (cubicGrid.contDiff_hi r y)
    split_ifs
    exacts [contDiff_const.mul contDiff_seamScale, contDiff_const]
  lo_lt_hi r y t := by
    refine mul_lt_mul_of_pos_left (cubicGrid.lo_lt_hi r y t) ?_
    have := (seamScale_mem t).1
    split_ifs <;> linarith
  monotone_lo r t y y' hy := by
    refine mul_le_mul_of_nonneg_left (cubicGrid.monotone_lo r t hy) ?_
    have := (seamScale_mem t).1
    split_ifs <;> linarith
  monotone_hi r t y y' hy := by
    refine mul_le_mul_of_nonneg_left (cubicGrid.monotone_hi r t hy) ?_
    have := (seamScale_mem t).1
    split_ifs <;> linarith

/-- The intervals of the edge of a square. -/
theorem seamGrid_zero (y : Fin 2) (t : ℝ) :
    seamGrid.lo 0 y t = (![-9, 8] : Fin 2 → ℝ) y ∧
      seamGrid.hi 0 y t = (![-8, 9] : Fin 2 → ℝ) y := by
  obtain ⟨h₁, h₂⟩ := cubicGrid_apply_zero y t
  exact ⟨(one_mul _).trans h₁, (one_mul _).trans h₂⟩

/-- The intervals along the axis are those of a pair. -/
theorem seamGrid_one (y : Fin 4) (t : ℝ) :
    seamGrid.lo 1 y t = (pairGrid Unit).lo 0 y () ∧
      seamGrid.hi 1 y t = (pairGrid Unit).hi 0 y () := by
  obtain ⟨h₁, h₂⟩ := cubicGrid_apply 0 y t
  exact ⟨(one_mul _).trans (h₁.trans (one_mul _)), (one_mul _).trans (h₂.trans (one_mul _))⟩

/-- Those of the last direction are the scaled ones. -/
theorem seamGrid_two (y : Fin 3) (t : ℝ) :
    seamGrid.lo 2 y t = seamScale t * (pairGrid Unit).lo 1 y () ∧
      seamGrid.hi 2 y t = seamScale t * (pairGrid Unit).hi 1 y () := by
  obtain ⟨h₁, h₂⟩ := cubicGrid_apply 1 y t
  constructor
  · show 4 * seamScale t * cubicGrid.lo (1 : Fin 2).succ y t = _
    rw [h₁]
    simp
    ring
  · show 4 * seamScale t * cubicGrid.hi (1 : Fin 2).succ y t = _
    rw [h₂]
    simp
    ring

/-- The walls at eight. -/
def wallIntervals (l : ℕ) : IntSimplex 1 l :=
  fixedIntervals (![-9, 8] : Fin 2 → ℝ) ![-8, 9] (Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩)
    (Fin.monotone_iff_le_succ.2 fun i ↦ by fin_cases i; norm_num)
    (Fin.monotone_iff_le_succ.2 fun i ↦ by fin_cases i; norm_num) l

/-- The stage in which the sides of a depth move. -/
def seamStage (c d : ℕ) : ℕ := if d ≤ c then 1 else 2

/-- The sides of a depth: from far out to the walls. -/
def seamSide (p c d : ℕ) : IntSimplex 1 1 :=
  IntSimplex.conv (seamPhase (seamStage c d))
    (squareIntervals 1 1 (squareFar p d) (squareFar_pos p d)) (wallIntervals 1)

variable {K : Fin 3 → SimplexCategory}

/-- The seam intervals over given vertices of the three directions. -/
def seamIntervals (j p c : ℕ) (θ : K ⟶ (consIndex (.mk 1) 2).obj pairIndex)
    (i : Fin (j + 1 + (p + 2))) : IntSimplex ((solidLevel j p).obj K i).len 1 :=
  nestedIntervals (seamSide p c) ((seamGrid.reindex θ).pull ![0, 1]) (j + p)
    (Fin.cast (solidLevel_count j p) i)

variable {j p c : ℕ} (θ : K ⟶ (consIndex (.mk 1) 2).obj pairIndex)

/-- Selecting vertices. -/
theorem seamIntervals_reindex {K' : Fin 3 → SimplexCategory} (η : K' ⟶ K) :
    (fun i ↦ (seamIntervals j p c θ i).reindex ((solidLevel j p).map η i).toOrderHom) =
      seamIntervals j p c (η ≫ θ) :=
  funext fun _ ↦ nestedIntervals_reindex _ ((seamGrid.reindex θ).pull ![0, 1]) η _ _

/-- **The sides** are bounded and avoid zero: at a time `u` of their stage they lie between the
mixed bounds. -/
theorem seamIntervals_side (i : Fin (j + 1 + (p + 2))) (hi : (i : ℕ) < j + p)
    (t : Fin (((solidLevel j p).obj K i).len + 1)) (s : ExtSimplex 1) {u d : ℝ}
    (hu : seamTime (seamStage c (j + p - i)) (s.1 1) = u) (hd : squareFar p (j + p - i) = d) :
    -((1 - u) * (2 * d) + u * 9) ≤ (seamIntervals j p c θ i).a t s ∧
      (seamIntervals j p c θ i).b t s ≤ (1 - u) * (2 * d) + u * 9 ∧
      ((seamIntervals j p c θ i).b t s ≤ -((1 - u) * d + u * 8) ∨
        (1 - u) * d + u * 8 ≤ (seamIntervals j p c θ i).a t s) := by
  obtain ⟨x, -, e₁, e₂⟩ := nestedIntervals_side (seamSide p c)
    ((seamGrid.reindex θ).pull ![0, 1]) (j + p) (Fin.cast (solidLevel_count j p) i) hi t
  have hu' : u ∈ Icc (0 : ℝ) 1 := hu ▸ seamTime_mem _ _
  have hd' : 0 < d := hd ▸ squareFar_pos p (j + p - i)
  have e : ∀ y : Fin 2, (seamSide p c (j + p - i)).a y s =
      (1 - u) * (if (y : ℕ) = 0 then -(2 * d) else d) + u * (![-9, 8] : Fin 2 → ℝ) y ∧
      (seamSide p c (j + p - i)).b y s =
      (1 - u) * (if (y : ℕ) = 0 then -d else 2 * d) + u * (![-8, 9] : Fin 2 → ℝ) y := fun y ↦ by
    simp only [seamSide, IntSimplex.conv, smoothTransition_affine_seamPhase, hu, ← hd]
    exact ⟨rfl, rfl⟩
  have h₁ : (seamIntervals j p c θ i).a t s = (seamSide p c (j + p - i)).a x s := congrFun e₁ s
  have h₂ : (seamIntervals j p c θ i).b t s = (seamSide p c (j + p - i)).b x s := congrFun e₂ s
  rw [h₁, h₂, (e x).1, (e x).2]
  fin_cases x <;> refine ⟨?_, ?_, ?_⟩
  pick_goal 3; · left; simp
  pick_goal 5; · right; simp
  all_goals (simp <;> nlinarith [hu'.1, hu'.2])

/-- **The three directions.** -/
theorem seamIntervals_last (i : Fin (j + 1 + (p + 2))) (r : Fin 3) (hi : (i : ℕ) = j + p + r)
    (s : ExtSimplex 1) :
    ((seamIntervals j p c θ i).a 0 s = (seamGrid.reindex θ).lo r 0 (s.1 1) ∧
      (seamIntervals j p c θ i).b (Fin.last _) s =
        (seamGrid.reindex θ).hi r (Fin.last _) (s.1 1)) ∧
    ∀ t : Fin (((solidLevel j p).obj K i).len + 1), ∃ x : Fin ((K r).len + 1), (x : ℕ) = t ∧
      (seamIntervals j p c θ i).a t s = (seamGrid.reindex θ).lo r x (s.1 1) ∧
      (seamIntervals j p c θ i).b t s = (seamGrid.reindex θ).hi r x (s.1 1) := by
  have e : interpolate (![0, 1] : Fin 2 → ℝ) s.1 = s.1 1 := by
    simp [interpolate_apply, Fin.sum_univ_two]
  obtain ⟨⟨h₁, h₂⟩, h⟩ := nestedIntervals_last (seamSide p c)
    ((seamGrid.reindex θ).pull ![0, 1]) (j + p) (Fin.cast (solidLevel_count j p) i) r hi
  refine ⟨⟨?_, ?_⟩, fun t ↦ ?_⟩
  · exact (congrFun h₁ s).trans (congrArg ((seamGrid.reindex θ).lo r 0) e)
  · exact (congrFun h₂ s).trans (congrArg ((seamGrid.reindex θ).hi r (Fin.last _)) e)
  · obtain ⟨x, hx, ha, hb⟩ := h t
    exact ⟨x, hx, (congrFun ha s).trans (congrArg ((seamGrid.reindex θ).lo r x) e),
      (congrFun hb s).trans (congrArg ((seamGrid.reindex θ).hi r x) e)⟩

/-- **At the start they are those of the planar members at the corner of the cubic.** -/
theorem seamIntervals_spatial_zero (i : Fin (j + 1 + (p + 2))) :
    (seamIntervals j p c θ i).spatial (fun _ : Fin 1 ↦ 0) =
      IsSolidModel.levelIntervals (cubicGrid.reindex θ) j p (fun _ : Fin 1 ↦ (0 : ℝ)) i := by
  have hs : ∀ s : ExtSimplex 0, (ExtSimplex.map (fun _ : Fin 1 ↦ (0 : Fin 2)) s).1 1 = 0 :=
    fun s ↦ by simp [ExtSimplex.map, ExtSimplex.pushforward]
  refine (nestedIntervals_spatial _ _ _ _ _).trans ?_
  refine congrArg₂ (fun side D ↦ nestedIntervals side D (j + p)
    (Fin.cast (solidLevel_count j p) i)) (funext fun d ↦ ?_) (funext fun r ↦ ?_)
  · have hd : seamStage c d ≤ 2 := by unfold seamStage; split_ifs <;> omega
    refine IntSimplex.ext (funext fun y ↦ funext fun s ↦ ?_) (funext fun y ↦ funext fun s ↦ ?_) <;>
    · simp only [IntSimplex.spatial, seamSide, IntSimplex.conv,
        smoothTransition_affine_seamPhase, hs, (seamTime_ends hd).1]
      simp [squareIntervals]
  · have h0 : ∀ s : ExtSimplex 0, interpolate (![0, 1] : Fin 2 → ℝ)
        (ExtSimplex.map (fun _ : Fin 1 ↦ (0 : Fin 2)) s).1 = 0 := fun s ↦ by
      simpa [interpolate_apply, Fin.sum_univ_two] using hs s
    refine IntSimplex.ext (funext fun y ↦ funext fun s ↦ ?_) (funext fun y ↦ funext fun s ↦ ?_) <;>
    · simp only [IntSimplex.spatial, SolidGrid.pull, SolidGrid.reindex, seamGrid, h0, seamScale,
        (seamTime_ends (show 1 ≤ 2 by norm_num)).1]
      simp [interpolate_apply]

end TangleGeneral.Values
