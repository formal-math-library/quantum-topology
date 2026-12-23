import Canon.TangleGeneral.Higher.Proofs.Box.Framed
import Canon.TangleGeneral.Higher.Proofs.Cap.Straight.Shape

/-!
# The straightened bowls are placed

In the moved boxes the graphs of a straightening are closed and cross the intervals transversally:
the horizontal coordinates miss the intervals, as long as the flattening lasts by the gaps of the
feet and later by the size, and away from the centre the height rises along the rays.

## Main results

* `TangleGeneral.Higher.StraightBowl.coord_avoid`: the horizontal coordinates miss the intervals.
* `TangleGeneral.Higher.StraightBowl.rise_pos`: the height rises along the rays.
* `TangleGeneral.Higher.StraightBowl.isPlacedIn_graph`: the graphs are placed.
-/

open Set Filter Function HigherBord HigherTangle
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Higher.StraightBowl

variable {k n : ℕ} {K : Fin (k + (n + 1)) → ℕ}
  {g : ∀ i, Fin (K i + 1) →o Fin (capLengths k n i + 1)} {l : ℕ} (B : StraightBowl g l)
  (ξ : Progress l)

/-- The room at the centre off an interval, at most one. -/
def room (i : Fin (k + (n + 1))) (j : Fin (K i + 1)) (s : ExtSimplex l) : ℝ :=
  min 1 (clearance (B.tangle.I i) j s (B.centre s i))

/-- It is positive. -/
theorem room_pos (i : Fin (k + (n + 1))) (j : Fin (K i + 1)) (s : ExtSimplex l) :
    0 < B.room i j s :=
  lt_min one_pos (B.framed.clearance_pos i j s)

/-- The height of the top of the box over the centre. -/
def top (s : ExtSimplex l) : ℝ :=
  (B.tangle.I (Fin.last (k + n))).b (Fin.last (K (Fin.last (k + n)))) s -
    B.centre s (Fin.last (k + n))

/-- The size with the room exceeds the top, also the standard one. -/
theorem clear (i : Fin (k + (n + 1))) (j : Fin (K i + 1)) (s : ExtSimplex l) :
    max (B.top s) 3 < B.size s * B.room i j s ^ 2 :=
  (B.isBowlSize s).clear i j

/-- A size exceeds three. -/
theorem three_lt_size (s : ExtSimplex l) : 3 < B.size s := by
  have h := (le_max_right (B.top s) 3).trans_lt (B.clear (Fin.last (k + n)) 0 s)
  have hm : B.room (Fin.last (k + n)) 0 s ^ 2 ≤ 1 :=
    pow_le_one₀ (B.room_pos _ 0 s).le (min_le_left _ _)
  nlinarith [(B.isBowlSize s).pos]

/-- The moved sizes exceed three. -/
theorem three_lt_sizeAt (s : ExtSimplex l) : 3 < B.sizeAt ξ s := by
  have h := B.three_lt_size s
  obtain ⟨h₀, h₁⟩ := ξ.mem_Icc 4 s
  rw [sizeAt]
  rcases le_or_gt (B.size s) 4 with h' | h'
  · nlinarith
  · nlinarith

/-- The sides of the selection are the first and the second. -/
theorem selection_cases (i : Fin (k + (n + 1))) (j : Fin (K i + 1)) :
    (g i j : ℕ) = 0 ∨ (g i j : ℕ) = 1 := by
  have := (g i j).isLt
  have := capLengths_eq (k := k) (n := n) i
  omega

/-- **Near the moved centre a number misses the moved intervals.** -/
theorem lt_a_or_b_lt_of_abs {i : Fin (k + (n + 1))} (j : Fin (K i + 1)) {s : ExtSimplex l} {w : ℝ}
    (hw : |w| < (1 - ξ.step 3 s) * B.room i j s + ξ.step 3 s) :
    B.centreAt ξ s i + w < (B.intervalsAt ξ i).a j s ∨
      (B.intervalsAt ξ i).b j s < B.centreAt ξ s i + w := by
  obtain ⟨h₀, h₁⟩ := ξ.mem_Icc 3 s
  obtain ⟨hw₁, hw₂⟩ := abs_lt.1 hw
  have hm : B.room i j s ≤ clearance (B.tangle.I i) j s (B.centre s i) := min_le_right _ _
  have hlt := (B.tangle.I i).lt j s
  rcases selection_cases i j (g := g) with hg | hg
  · refine Or.inr ?_
    have hb := (B.side i j s).1 hg
    have hcl : clearance (B.tangle.I i) j s (B.centre s i) =
        B.centre s i - (B.tangle.I i).b j s := max_eq_right (by linarith)
    simp only [intervalsAt, blendIntervals, IntSimplex.reindex_b, standardIntervals, centreAt,
      Pi.smul_apply, smul_eq_mul, hg, Nat.cast_zero]
    nlinarith [mul_le_mul_of_nonneg_left (hm.trans_eq hcl) (sub_nonneg.2 h₁)]
  · refine Or.inl ?_
    have ha := (B.side i j s).2 hg
    have hcl : clearance (B.tangle.I i) j s (B.centre s i) =
        (B.tangle.I i).a j s - B.centre s i := max_eq_left (by linarith)
    simp only [intervalsAt, blendIntervals, IntSimplex.reindex_a, standardIntervals, centreAt,
      Pi.smul_apply, smul_eq_mul, hg, Nat.cast_one]
    nlinarith [mul_le_mul_of_nonneg_left (hm.trans_eq hcl) (sub_nonneg.2 h₁)]

/-- The moved centres miss the moved intervals. -/
theorem centreAt_avoid (i : Fin (k + (n + 1))) (j : Fin (K i + 1)) (s : ExtSimplex l) :
    B.centreAt ξ s i < (B.intervalsAt ξ i).a j s ∨
      (B.intervalsAt ξ i).b j s < B.centreAt ξ s i := by
  obtain ⟨h₀, h₁⟩ := ξ.mem_Icc 3 s
  have h : |(0 : ℝ)| < (1 - ξ.step 3 s) * B.room i j s + ξ.step 3 s := by
    rw [abs_zero]
    rcases h₀.eq_or_lt with h | h
    · rw [← h]
      linarith [B.room_pos i j s]
    · nlinarith [mul_nonneg (sub_nonneg.2 h₁) (B.room_pos i j s).le]
  simpa using B.lt_a_or_b_lt_of_abs ξ j h

/-- The frames are horizontal. -/
theorem frame_last (s : ExtSimplex l) (v : Fin (n + 1) → ℝ) :
    B.frame s v (Fin.last (k + n)) = 0 :=
  B.framed.frame_last s v

/-- The last coordinate of a point. -/
theorem point_last (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) :
    B.point ξ v s (Fin.last (k + n)) = (1 - ξ.step 3 s) * B.centre s (Fin.last (k + n)) +
      ((1 - ξ.step 1 s) * B.rest v s (Fin.last (k + n)) +
        ξ.step 0 s * B.sizeAt ξ s * sqLength (B.frame s v)) := by
  simp [point, centreAt, disp, B.frame_last, lastUnit]

/-- A horizontal coordinate of a point. -/
theorem point_of_ne_last (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) {i : Fin (k + (n + 1))}
    (hi : i ≠ Fin.last (k + n)) :
    B.point ξ v s i =
      B.centreAt ξ s i + (B.frame s v i + (1 - ξ.step 1 s) * B.rest v s i) := by
  simp [point, disp, lastUnit, hi, add_assoc]

/-- **The bowl adds no negative height.** -/
theorem flattened_nonneg {v : Fin (n + 1) → ℝ} {s : ExtSimplex l} (h : B.InDom ξ v s) :
    0 ≤ (1 - ξ.step 1 s) * B.rest v s (Fin.last (k + n)) := by
  rcases h with h | h
  · refine mul_nonneg (sub_nonneg.2 (ξ.mem_Icc 1 s).2) ?_
    have hm := (B.framed.footLift_mem h).1
    rw [toSimplex_val] at hm
    have hle := B.framed.le _ hm
    simp only [rest, Pi.sub_apply, B.frame_last, sub_zero]
    exact sub_nonneg.2 hle
  · rw [step_one_of_shift ξ h, sub_self, zero_mul]

/-- **Below the moved top the paraboloid is low.** -/
theorem paraboloid_lt {v : Fin (n + 1) → ℝ} {s : ExtSimplex l} (h : B.InDom ξ v s)
    (hbox : B.point ξ v s (Fin.last (k + n)) <
      (B.intervalsAt ξ (Fin.last (k + n))).b (Fin.last _) s) :
    ξ.step 0 s * B.sizeAt ξ s * sqLength (B.frame s v) <
      (1 - ξ.step 3 s) * B.top s + ξ.step 3 s * 3 := by
  obtain ⟨h₀, -⟩ := ξ.mem_Icc 3 s
  have hn := B.flattened_nonneg ξ h
  rw [B.point_last] at hbox
  simp only [intervalsAt, blendIntervals, IntSimplex.reindex_b, standardIntervals] at hbox
  have hle : ((g (Fin.last (k + n)) (Fin.last _) : ℕ) : ℝ) ≤ 1 := by
    rcases selection_cases (g := g) (Fin.last (k + n)) (Fin.last _) with e | e <;> rw [e] <;> simp
  rw [top, mul_sub]
  nlinarith [mul_le_mul_of_nonneg_left hle h₀]

/-- **The horizontal coordinates of the points in the boxes miss the intervals.** -/
theorem coord_avoid {v : Fin (n + 1) → ℝ} {s : ExtSimplex l} (h : B.InDom ξ v s)
    (hbox : B.point ξ v s (Fin.last (k + n)) <
      (B.intervalsAt ξ (Fin.last (k + n))).b (Fin.last _) s)
    {i : Fin (k + (n + 1))} (hi : i ≠ Fin.last (k + n)) (j : Fin (K i + 1)) :
    B.point ξ v s i < (B.intervalsAt ξ i).a j s ∨
      (B.intervalsAt ξ i).b j s < B.point ξ v s i := by
  by_cases hθ : ξ.step 3 s = 0
  · have hf : (v, s.1) ∈ footRegion B.tangle.toPBordSimplex B.centre B.frame :=
      h.resolve_right (not_not.2 hθ)
    have hm := (B.framed.footLift_mem hf).1
    have hc := (B.framed.footLift_mem hf).2
    rw [toSimplex_val] at hm hc
    set y := footLift B.tangle.toPBordSimplex B.centre B.frame (v, s.1)
    have hgap := B.framed.same_gap _ hm i hi j
    have hav := B.framed.notMem_interval hm i (Or.inl hi) j
    rw [B.framed.centreFoot_eq, planeFoot, hc] at hgap
    simp only [Pi.add_apply] at hgap
    obtain ⟨h₀, h₁⟩ := ξ.mem_Icc 1 s
    rw [B.point_of_ne_last ξ v s hi]
    simp only [intervalsAt, blendIntervals, centreAt, hθ, rest, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, sub_zero, one_mul, zero_mul, add_zero]
    rcases lt_or_ge (y i) ((B.tangle.I i).a j s) with hy | hy
    · have hfa := hgap.1 hy
      refine Or.inl ?_
      rcases h₀.eq_or_lt with e | e
      · rw [← e]
        linarith
      · nlinarith [mul_lt_mul_of_pos_left hfa e, mul_le_mul_of_nonneg_left hy.le (sub_nonneg.2 h₁)]
    · have hy' : (B.tangle.I i).b j s < y i := not_le.1 fun e ↦ hav ⟨hy, e⟩
      have hfb := hgap.2 hy'
      refine Or.inr ?_
      rcases h₀.eq_or_lt with e | e
      · rw [← e]
        linarith
      · nlinarith [mul_lt_mul_of_pos_left hfb e, mul_le_mul_of_nonneg_left hy'.le (sub_nonneg.2 h₁)]
  · have hq : ξ.step 0 s = 1 := ξ.eq_one_of_ne_zero (by decide) hθ
    have hp := B.paraboloid_lt ξ h hbox
    rw [hq, one_mul] at hp
    rw [B.point_of_ne_last ξ v s hi, step_one_of_shift ξ hθ, sub_self, zero_mul, add_zero]
    refine B.lt_a_or_b_lt_of_abs ξ j ?_
    obtain ⟨h₀, h₁⟩ := ξ.mem_Icc 3 s
    have hsq := sq_le_sqLength (B.frame s v) i
    have hm₀ := (B.room_pos i j s).le
    have hm₁ : B.room i j s ≤ 1 := min_le_left _ _
    have hR : B.room i j s ≤ (1 - ξ.step 3 s) * B.room i j s + ξ.step 3 s := by nlinarith
    have hpos : 0 < B.sizeAt ξ s := by linarith [B.three_lt_sizeAt ξ s]
    have hpar := (mul_le_mul_of_nonneg_left hsq hpos.le).trans_lt hp
    by_cases hη : ξ.step 4 s = 0
    · have hsz : B.sizeAt ξ s = B.size s := by simp [sizeAt, hη]
      rw [hsz] at hpar hpos
      have hcl := B.clear i j s
      have hM₁ := mul_le_mul_of_nonneg_left (le_max_left (B.top s) 3) (sub_nonneg.2 h₁)
      have hM₂ := mul_le_mul_of_nonneg_left (le_max_right (B.top s) 3) h₀
      have hlt : B.frame s v i ^ 2 < B.room i j s ^ 2 :=
        lt_of_mul_lt_mul_left (by linarith) hpos.le
      refine lt_of_lt_of_le ?_ hR
      calc |B.frame s v i| < |B.room i j s| := sq_lt_sq.1 hlt
        _ = B.room i j s := abs_of_nonneg hm₀
    · have hθ1 : ξ.step 3 s = 1 := ξ.eq_one_of_ne_zero (by decide) hη
      rw [hθ1] at hpar ⊢
      have hlt : B.frame s v i ^ 2 < 1 := by nlinarith [B.three_lt_sizeAt ξ s]
      simpa using (sq_lt_one_iff_abs_lt_one _).1 hlt

/-- The squared length along a ray grows twice as fast as itself. -/
theorem fderiv_sqLength_apply_self (s : ExtSimplex l) (v : Fin (n + 1) → ℝ) :
    fderiv ℝ (fun w ↦ sqLength (B.frame s w)) v v = 2 * sqLength (B.frame s v) := by
  have hd : HasFDerivAt (fun w ↦ sqLength (B.frame s w))
      (fderiv ℝ (fun w ↦ sqLength (B.frame s w)) v) v :=
    ((contDiff_sqLength.comp (B.frame s).contDiff).differentiable (by simp) v).hasFDerivAt
  have h₁ : HasDerivAt (fun t : ℝ ↦ sqLength (B.frame s (t • v)))
      (fderiv ℝ (fun w ↦ sqLength (B.frame s w)) v v) 1 :=
    HasFDerivAt.comp_hasDerivAt (l := fun w ↦ sqLength (B.frame s w)) (f := fun t : ℝ ↦ t • v) 1
      (by simpa using hd) (((hasDerivAt_id (1 : ℝ)).smul_const v).congr_deriv (one_smul ℝ v))
  have h₂ : HasDerivAt (fun t : ℝ ↦ sqLength (B.frame s (t • v)))
      (2 * sqLength (B.frame s v)) 1 := by
    have e : (fun t : ℝ ↦ sqLength (B.frame s (t • v))) =
        fun t ↦ t ^ 2 * sqLength (B.frame s v) := funext fun t ↦ by
      simp [sqLength, mul_pow, Finset.mul_sum]
    rw [e]
    simpa using ((hasDerivAt_pow 2 (1 : ℝ)).mul_const (sqLength (B.frame s v)))
  exact h₁.unique h₂

/-- **Away from the centre the height rises along the rays.** -/
theorem rise_pos {v : Fin (n + 1) → ℝ} {s : ExtSimplex l} (h : B.InDom ξ v s) (hv : v ≠ 0) :
    0 < (B.frame s + B.dispSlope ξ v s) v (Fin.last (k + n)) := by
  have hsq : 0 < sqLength (B.frame s v) := by
    refine (sqLength_nonneg _).lt_of_ne fun e ↦ hv ?_
    refine B.framed.injective_frame s (Eq.trans (funext fun i ↦ ?_) (map_zero _).symm)
    have := sq_le_sqLength (B.frame s v) i
    rw [← e] at this
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
  have hsize : 0 < B.sizeAt ξ s := by linarith [B.three_lt_sizeAt ξ s]
  simp only [dispSlope, add_apply, smul_apply, sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.smulRight_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    B.fderiv_sqLength_apply_self, lastUnit, Pi.single_eq_same, mul_one, B.frame_last, zero_add,
    sub_zero]
  rcases eq_or_ne (ξ.step 1 s) 1 with hr | hr
  · have hq : ξ.step 0 s = 1 := ξ.eq_one_of_ne_zero (i := 0) (j := 1) (by decide)
      (by rw [hr]; exact one_ne_zero)
    rw [hr, hq, sub_self, zero_mul, zero_add, one_mul]
    positivity
  · have hf := h.resolve_right fun h' ↦ hr (step_one_of_shift ξ h')
    have hm := (B.framed.footLift_mem hf).1
    have hc := (B.framed.footLift_mem hf).2
    rw [toSimplex_val] at hm hc
    obtain ⟨hw, hwv⟩ := B.framed.fderiv_footLift_mem hf v
    have hne : footLift B.tangle.toPBordSimplex B.centre B.frame (v, s.1) ≠ B.centre s := fun e ↦ by
      rw [e, sub_self, map_zero] at hc
      exact hv hc.symm
    have hpos := B.framed.radial _ hm hne _ hw (by
      rw [← B.framed.frame_leftInverse, hwv, ← B.framed.frame_leftInverse, hc])
    refine add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 ((ξ.mem_Icc 1 s).2.lt_of_ne hr)) hpos) ?_
    exact mul_nonneg (mul_nonneg (ξ.mem_Icc 0 s).1 hsize.le)
      (mul_nonneg zero_le_two (sqLength_nonneg _))

/-- The coordinates from the moved centre move continuously. -/
theorem continuous_coord : Continuous fun x : Total 0 (k + (n + 1)) l ↦
    (B.coord ξ x.2.1 x.2.2, x.2.2.1) := by
  have hy : Continuous fun x : Total 0 (k + (n + 1)) l ↦ (position x).2 :=
    continuous_snd.comp continuous_position
  refine (((B.contDiff_leftInverse_frame.continuous.comp hy).clm_apply
    ((continuous_fst.comp continuous_position).sub ((B.contDiff_centreAt ξ).continuous.comp hy))
      ).prodMk hy).congr fun x ↦ ?_
  simp [position, coord]

/-- The points in the boxes. -/
theorem mem_carrierIn_iff (x : Total 0 (k + (n + 1)) l) :
    x ∈ (B.graph ξ).carrierIn (B.intervalsAt ξ) ↔ x.2 ∈ boxFamily (B.intervalsAt ξ) ∧
      B.InDom ξ (B.coord ξ x.2.1 x.2.2) x.2.2 ∧
        x.2.1 = B.point ξ (B.coord ξ x.2.1 x.2.2) x.2.2 :=
  and_congr_right fun _ ↦ B.mem_carrier_iff ξ _ _

/-- At the edge, where the paraboloid is complete, the coordinates are those of feet: they lie
under the top. -/
theorem mem_footRegion_of_step_eq_one {x : Total 0 (k + (n + 1)) l}
    (hx : x ∈ closure ((B.graph ξ).carrierIn (B.intervalsAt ξ)))
    (hθ : ξ.step 3 x.2.2 = 0)
    (htop : x.2.1 (Fin.last (k + n)) <
      (B.tangle.I (Fin.last (k + n))).b (Fin.last _) x.2.2)
    (hq : ξ.step 0 x.2.2 = 1) :
    (B.coord ξ x.2.1 x.2.2, x.2.2.1) ∈
      footRegion B.tangle.toPBordSimplex B.centre B.frame := by
  have hs : Continuous fun z : Total 0 (k + (n + 1)) l ↦ z.2.2 :=
    continuous_snd.comp continuous_snd
  have hl : Continuous fun z : Total 0 (k + (n + 1)) l ↦ z.2.1 (Fin.last (k + n)) :=
    (continuous_apply _).comp (continuous_fst.comp continuous_snd)
  have hη : ξ.step 4 x.2.2 = 0 := ξ.chain 3 4 _ (by decide) (by rw [hθ]; exact zero_ne_one)
  refine (B.isBowlSize x.2.2).mem_footRegion _ ?_
  have hclosed : IsClosed {z : Total 0 (k + (n + 1)) l |
      ξ.step 0 z.2.2 * B.sizeAt ξ z.2.2 * sqLength (B.frame z.2.2 (B.coord ξ z.2.1 z.2.2)) ≤
        z.2.1 (Fin.last (k + n)) - B.centreAt ξ z.2.2 (Fin.last (k + n))} := by
    have hy : Continuous fun z : Total 0 (k + (n + 1)) l ↦ z.2.2.1 :=
      continuous_subtype_val.comp hs
    refine isClosed_le ?_ (hl.sub ((continuous_apply _).comp
      (((B.contDiff_centreAt ξ).continuous.comp hy).congr fun z ↦ by simp [centreAt])))
    exact ((((contDiff_toSimplex_of_isSmooth (ξ.smooth 0)).continuous.comp hy).mul
      ((B.contDiff_sizeAt ξ).continuous.comp hy)).mul (contDiff_sqLength.continuous.comp
        ((B.contDiff_frame.continuous.comp hy).clm_apply
          (continuous_fst.comp (B.continuous_coord ξ))))).congr fun z ↦ by simp
  have hsub : (B.graph ξ).carrierIn (B.intervalsAt ξ) ⊆ {z : Total 0 (k + (n + 1)) l |
      ξ.step 0 z.2.2 * B.sizeAt ξ z.2.2 * sqLength (B.frame z.2.2 (B.coord ξ z.2.1 z.2.2)) ≤
        z.2.1 (Fin.last (k + n)) - B.centreAt ξ z.2.2 (Fin.last (k + n))} := fun z hz ↦ by
    obtain ⟨-, hd, he⟩ := (B.mem_carrierIn_iff ξ z).1 hz
    have hp := congrFun he (Fin.last (k + n))
    rw [B.point_last] at hp
    have hn := B.flattened_nonneg ξ hd
    simp only [mem_ofPred_eq, centreAt, Pi.smul_apply, smul_eq_mul]
    linarith
  have hle := hclosed.closure_subset_iff.2 hsub hx
  simp only [mem_ofPred_eq, hq, one_mul, sizeAt, hη, zero_mul, add_zero, centreAt, hθ, sub_zero,
    one_smul] at hle
  exact hle.trans (sub_le_sub_right htop.le _)

/-- At the edge, where the paraboloid is not complete, the coordinates are those of feet: nothing
has moved nearby, and the low points are compact. -/
theorem mem_footRegion_of_step_ne_one {x : Total 0 (k + (n + 1)) l}
    (hx : x ∈ closure ((B.graph ξ).carrierIn (B.intervalsAt ξ)))
    (htop : x.2.1 (Fin.last (k + n)) <
      (B.tangle.I (Fin.last (k + n))).b (Fin.last _) x.2.2)
    (hq : ξ.step 0 x.2.2 ≠ 1) :
    (B.coord ξ x.2.1 x.2.2, x.2.2.1) ∈
      footRegion B.tangle.toPBordSimplex B.centre B.frame := by
  have hs : Continuous fun z : Total 0 (k + (n + 1)) l ↦ z.2.2 :=
    continuous_snd.comp continuous_snd
  have hl : Continuous fun z : Total 0 (k + (n + 1)) l ↦ z.2.1 (Fin.last (k + n)) :=
    (continuous_apply _).comp (continuous_fst.comp continuous_snd)
  obtain ⟨u, hu₁, hu₂⟩ := exists_between htop
  have : LocallyCompactSpace (ExtSimplex l) := ExtSimplex.isLocallyCompactSpace l
  obtain ⟨S, hS, hSsub, hSc⟩ := LocallyCompactSpace.local_compact_nhds x.2.2 _
    (Filter.inter_mem ((ξ.isOpen_ne_one 0).mem_nhds hq)
      ((isOpen_lt continuous_const (ExtSimplex.IsSmooth.continuous
        ((B.tangle.I (Fin.last (k + n))).smooth_b _))).mem_nhds hu₂))
  have hC := (B.framed.isCompact_sublevel hSc (continuous_const (y := u))
    fun s hs ↦ (hSsub hs).2).image (f := fun y : Total 0 (k + (n + 1)) l ↦
      (planeFoot B.centre B.frame y, y.2.2.1)) ((((B.contDiff_leftInverse_frame.continuous.comp
        (continuous_subtype_val.comp hs)).clm_apply ((continuous_fst.comp continuous_snd).sub
          (B.framed.continuous_centre.comp hs))).congr fun y ↦ by simp [planeFoot]).prodMk
            (continuous_subtype_val.comp hs))
  have hev : ∀ᶠ z in 𝓝 x, z.2.2 ∈ S ∧ z.2.1 (Fin.last (k + n)) ≤ u :=
    (hs.continuousAt.eventually (p := (· ∈ S)) hS).and
      ((hl.continuousAt.eventually (eventually_lt_nhds hu₁)).mono fun _ h ↦ le_of_lt h)
  have hmem : (B.coord ξ x.2.1 x.2.2, x.2.2.1) ∈ closure ((fun y : Total 0 (k + (n + 1)) l ↦
      (planeFoot B.centre B.frame y, y.2.2.1)) '' (B.tangle.M ∩
        {y | y.2.2 ∈ S ∧ y.2.1 (Fin.last (k + n)) ≤ u})) := by
    refine map_mem_closure (B.continuous_coord ξ)
      (s := (B.graph ξ).carrierIn (B.intervalsAt ξ) ∩
        {z | z.2.2 ∈ S ∧ z.2.1 (Fin.last (k + n)) ≤ u}) ?_ ?_
    · refine mem_closure_iff_nhds.2 fun U hU ↦ ?_
      obtain ⟨z, ⟨hzU, hz⟩, hzM⟩ := mem_closure_iff_nhds.1 hx _ (Filter.inter_mem hU hev)
      exact ⟨z, hzU, hzM, hz⟩
    · rintro z ⟨hz, hzS, hzu⟩
      obtain ⟨-, hd, he⟩ := (B.mem_carrierIn_iff ξ z).1 hz
      have hr : ξ.step 1 z.2.2 = 0 := ξ.chain 0 1 _ (by decide) (hSsub hzS).1
      have hθ' : ξ.step 3 z.2.2 = 0 := ξ.chain 0 3 _ (by decide) (hSsub hzS).1
      have hf := hd.resolve_right (not_not.2 hθ')
      have hm := (B.framed.footLift_mem hf).1
      have hc := (B.framed.footLift_mem hf).2
      rw [toSimplex_val] at hm hc
      refine ⟨_, ⟨hm, hzS, ?_⟩, Prod.ext hc rfl⟩
      have hp := congrFun he (Fin.last (k + n))
      rw [B.point_last, hr, hθ'] at hp
      simp only [sub_zero, one_mul, rest, Pi.sub_apply, B.frame_last] at hp
      have : 0 ≤ ξ.step 0 z.2.2 * B.sizeAt ξ z.2.2 *
          sqLength (B.frame z.2.2 (B.coord ξ z.2.1 z.2.2)) :=
        mul_nonneg (mul_nonneg (ξ.mem_Icc 0 _).1 (by linarith [B.three_lt_sizeAt ξ z.2.2]))
          (sqLength_nonneg _)
      show footLift _ _ _ _ (Fin.last (k + n)) ≤ u
      linarith
  obtain ⟨y, ⟨hy, -⟩, hye⟩ := hC.isClosed.closure_subset hmem
  rw [← hye]
  exact ⟨y, hy, (toSimplex_val _).symm, rfl⟩

/-- **Points at the edge of the graph in the boxes have coordinates which occur.** -/
theorem inDom_of_mem_closure {x : Total 0 (k + (n + 1)) l}
    (hx : x ∈ closure ((B.graph ξ).carrierIn (B.intervalsAt ξ)))
    (hbox : x.2 ∈ boxFamily (B.intervalsAt ξ)) :
    B.InDom ξ (B.coord ξ x.2.1 x.2.2) x.2.2 := by
  by_cases hθ : ξ.step 3 x.2.2 = 0
  swap
  · exact Or.inr hθ
  have htop : x.2.1 (Fin.last (k + n)) <
      (B.tangle.I (Fin.last (k + n))).b (Fin.last _) x.2.2 := by
    have := (hbox (Fin.last (k + n))).2
    simpa [intervalsAt, blendIntervals, hθ] using this
  by_cases hq : ξ.step 0 x.2.2 = 1
  exacts [Or.inl (B.mem_footRegion_of_step_eq_one ξ hx hθ htop hq),
    Or.inl (B.mem_footRegion_of_step_ne_one ξ hx htop hq)]

/-- **The graphs are placed in the moved boxes.** -/
theorem isPlacedIn_graph : (B.graph ξ).IsPlacedIn (B.intervalsAt ξ) where
  isClosed x hx hbox := by
    have hd := B.inDom_of_mem_closure ξ hx hbox
    refine (B.mem_carrier_iff ξ _ _).2 ⟨hd, ?_⟩
    have hd' : B.InDom ξ (B.coord ξ x.2.1 x.2.2) (toSimplex x.2.2.1) := by rwa [toSimplex_val]
    have hc : ContinuousAt (fun z : Total 0 (k + (n + 1)) l ↦
        B.point ξ (B.coord ξ z.2.1 z.2.2) z.2.2 - z.2.1) x :=
      ((ContinuousAt.comp (g := fun q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) ↦
          B.point ξ q.1 (toSimplex q.2))
        (f := fun z : Total 0 (k + (n + 1)) l ↦ (B.coord ξ z.2.1 z.2.2, z.2.2.1))
        (B.contDiffAt_point ξ hd').continuousAt (B.continuous_coord ξ).continuousAt).congr
          (Eventually.of_forall fun z ↦ by simp)).sub
        (continuous_fst.comp continuous_snd).continuousAt
    have h0 : ∀ z ∈ (B.graph ξ).carrierIn (B.intervalsAt ξ),
        B.point ξ (B.coord ξ z.2.1 z.2.2) z.2.2 - z.2.1 = 0 := fun z hz ↦
      sub_eq_zero.2 ((B.mem_carrierIn_iff ξ z).1 hz).2.2.symm
    have := hc.continuousWithinAt.eq_const_of_mem_closure hx h0
    exact (sub_eq_zero.1 this).symm
  transverse x hx i j h₁ h₂ := by
    obtain ⟨hbox, hd, he⟩ := (B.mem_carrierIn_iff ξ x).1 hx
    have htop : B.point ξ (B.coord ξ x.2.1 x.2.2) x.2.2 (Fin.last (k + n)) <
        (B.intervalsAt ξ (Fin.last (k + n))).b (Fin.last _) x.2.2 := he ▸ (hbox _).2
    obtain rfl : i = Fin.last (k + n) := by
      by_contra hi
      rw [he] at h₁ h₂
      rcases B.coord_avoid ξ hd htop hi j with e | e <;> linarith
    have hv : B.coord ξ x.2.1 x.2.2 ≠ 0 := fun e ↦ by
      rw [he, B.point_last, e] at h₁ h₂
      have hr : (1 - ξ.step 1 x.2.2) * B.rest 0 x.2.2 (Fin.last (k + n)) = 0 := by
        simp [rest, B.framed.footLift_zero]
      simp only [hr, map_zero, sqLength, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero, add_zero] at h₁ h₂
      rcases B.centreAt_avoid ξ (Fin.last (k + n)) j x.2.2 with e' | e' <;>
        simp only [centreAt, Pi.smul_apply, smul_eq_mul] at e' <;> linarith
    have hpos := B.rise_pos ξ hd hv
    intro w
    refine ⟨(w ⟨_, le_rfl⟩ / (B.frame x.2.2 + B.dispSlope ξ (B.coord ξ x.2.1 x.2.2) x.2.2)
      (B.coord ξ x.2.1 x.2.2) (Fin.last (k + n))) • B.coord ξ x.2.1 x.2.2, funext fun ⟨r, hr⟩ ↦ ?_⟩
    obtain rfl : r = Fin.last (k + n) := Fin.last_le_iff.1 hr
    rw [position, B.tangentMap_graph ξ hd]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    exact div_mul_cancel₀ _ hpos.ne'

end TangleGeneral.Higher.StraightBowl
