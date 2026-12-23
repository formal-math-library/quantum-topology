import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.BranchSlices
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.Evaluation
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.SnakeStrands

/-!
# The snake in its cube

Read in the cube across the snake the seven strands are branches over the levels, framed left and
directed as their colours have it, and the two squares are flat coupons.

## Main definitions

* `Canon.PantsShell.snakeBranch`, `Canon.PantsShell.squareCorner`,
  `Canon.PantsShell.squareHeight`

## Main results

* `Canon.PantsShell.IsSnakePicture.pulled_spec`, `Canon.PantsShell.IsSnakePicture.isBranched_cube`
* `Canon.PantsShell.IsSnakePicture.coupons_cube`
-/

noncomputable section

open Set Function Complex
open scoped Manifold ContDiff Topology

namespace Canon.PantsShell

open RoundPants (colour label)
open DecoratedSurface (gradingSphere)
open Skein (RibbonPicture SpacePicture RibbonPoint closedBox flatCoupon coord IsFramedLeft Branch
  IsBranched)

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} [n.AtLeastTwo] {l : ℤ} {o d r f : ℝ → ℝ}

/-- A strand of the snake over the levels of the cube. -/
def snakeBranch (o d r f : ℝ → ℝ) (l : ℤ) (n : ℕ) [n.AtLeastTwo] (k : Fin 7) :
    Branch (UnrolledWeightModule n) where
  tip := snakeTip l n k
  lo := max (-1) (snakeLevel (snakeSpan k).1)
  hi := min 1 (snakeLevel (snakeSpan k).2)
  point y := !₂[1 - snakeLane o d r f k (snakeHeight y) / 4, y, 0]

/-- The lower left corner in the cube of the flat square that begins at a height. -/
def squareCorner (w : ℝ) : E3 := !₂[21 / 40, snakeLevel w, 0]

/-- The height in the cube of the two squares. -/
def squareHeight : ℝ := 1 / (5 * (2 * sphereHeight + 1))

theorem squareHeight_pos : 0 < squareHeight :=
  one_div_pos.2 (mul_pos (by norm_num) (by linarith [sphereHeight_pos]))

/-- The corner of a square is at the level of its height. -/
theorem squareCorner_apply (w : ℝ) :
    squareCorner w 0 = 21 / 40 ∧ squareCorner w 1 = snakeLevel w ∧
      squareCorner w 1 + squareHeight = snakeLevel (w + 1 / 5) := by
  have h1 : squareCorner w 1 = snakeLevel w := by simp [squareCorner]
  refine ⟨by simp [squareCorner], h1, ?_⟩
  have := sphereHeight_pos
  rw [h1, snakeLevel, snakeLevel, squareHeight]
  field_simp
  ring

/-- A level on a branch is a height on the strand. -/
theorem snakeHeight_mem_span {k : Fin 7} {y : ℝ}
    (hy : y ∈ Icc (snakeBranch o d r f l n k).lo (snakeBranch o d r f l n k).hi) :
    |y| ≤ 1 ∧ snakeHeight y ∈ Icc (snakeSpan k).1 (snakeSpan k).2 := by
  obtain ⟨h1, h2⟩ := hy
  have hy' : |y| ≤ 1 := abs_le.2 ⟨(le_max_left _ _).trans h1, h2.trans (min_le_left _ _)⟩
  refine ⟨hy', ?_, ?_⟩
  · refine strictMono_snakeLevel.le_iff_le.1 ?_
    rw [snakeLevel_snakeHeight hy']
    exact (le_max_right _ _).trans h1
  · refine strictMono_snakeLevel.le_iff_le.1 ?_
    rw [snakeLevel_snakeHeight hy']
    exact h2.trans (min_le_right _ _)

/-- A level inside a branch is a height inside the strand. -/
theorem snakeHeight_mem_span_interior {k : Fin 7} {y : ℝ}
    (hy : y ∈ Ioo (snakeBranch o d r f l n k).lo (snakeBranch o d r f l n k).hi) :
    snakeHeight y ∈ Ioo (snakeSpan k).1 (snakeSpan k).2 := by
  obtain ⟨h1, h2⟩ := hy
  have hy' := (snakeHeight_mem_span (o := o) (d := d) (r := r) (f := f) (l := l) (n := n) (k := k)
    ⟨h1.le, h2.le⟩).1
  refine ⟨strictMono_snakeLevel.lt_iff_lt.1 ?_, strictMono_snakeLevel.lt_iff_lt.1 ?_⟩ <;>
    rw [snakeLevel_snakeHeight hy']
  · exact (le_max_right _ _).trans_lt h1
  · exact h2.trans_le (min_le_right _ _)

/-- The point of a branch is where the chart has the point of the strand. -/
theorem snakeChart_branch (k : Fin 7) (y : ℝ) :
    snakeChart ((snakeBranch o d r f l n k).point y) =
      slicePoint (planePos (snakeLane o d r f k (snakeHeight y)) (snakeHeight y)) :=
  snakeChart_place

variable {S : DecoratedCobordism (gradingSphere n l)
    ((DecoratedSurface.empty n).disjointUnion (gradingSphere n l))}
  {ι : S.Carrier → E3}

/-- A ribbon point of the snake in the range of the chart, read in the cube: in the middle plane
on a strand, framed to the left, with its colour and direction, and vertical beyond the net. -/
theorem IsSnakePicture.pulled_spec (h : IsSnakePicture S ι) (hl : IsLowerLanes o d r f) {x}
    (hx : x ∈ ((RibbonPicture.ofGraph S.graph).map ι :
      SpacePicture (UnrolledWeightModule n) (CouponColour (UnrolledWeightModule n))).ribbons)
    {z : E3} (hz : x.framed.proj = snakeChart z) :
    IsFramedLeft ((tangentMap (𝓡 3) (𝓡 3) snakeInv x.framed,
      tangentMap (𝓡 3) (𝓡 3) snakeInv x.direction, x.colour) :
        RibbonPoint (UnrolledWeightModule n) (𝓡 3) E3) ∧
    coord 2 (tangentMap (𝓡 3) (𝓡 3) snakeInv x.direction) = 0 ∧
    (snakeHeight (z 1) < -sphereHeight ∨ 3 * sphereHeight < snakeHeight (z 1) →
      coord 0 (tangentMap (𝓡 3) (𝓡 3) snakeInv x.direction) = 0) ∧
    ∃ k, snakeHeight (z 1) ∈ Icc (snakeSpan k).1 (snakeSpan k).2 ∧
      z = (snakeBranch o d r f l n k).point (z 1) ∧ x.colour = (snakeTip l n k).1 ∧
      (snakeHeight (z 1) ∈ Ioo (snakeSpan k).1 (snakeSpan k).2 →
        bif (snakeTip l n k).2 then 0 < coord 1 (tangentMap (𝓡 3) (𝓡 3) snakeInv x.direction)
        else coord 1 (tangentMap (𝓡 3) (𝓡 3) snakeInv x.direction) < 0) := by
  obtain ⟨η, ζ, a, c, him, hζ, ha, hc, hf, hdir, ⟨k, hk, hlane, hcol, hsgn⟩, -, hout⟩ :=
    h.ribbon_spec hl hx
  rw [hf] at hz
  have hz : slicePoint η = snakeChart z := hz
  have hwy : snakeHeight (z 1) = Real.log ‖η‖ := by
    rw [← norm_slicePoint η, hz, norm_snakeChart, Real.log_exp]
  set y := z 1
  have hchart : snakeChart !₂[1 - laneOf η / 4, y, 0] = slicePoint η := by
    rw [snakeChart_place, hwy, planePos_laneOf him.ne']
  have hpt : z = !₂[1 - laneOf η / 4, y, 0] := injective_snakeChart (hz.symm.trans hchart.symm)
  set m := deriv snakeHeight y with hm
  have hm0 : 0 < m := deriv_snakeHeight_pos y
  have hvec : ∀ ξ : ℂ, ∀ s : ℝ, (tangentMap (𝓡 3) (𝓡 3) snakeInv
      ⟨slicePoint η, s • slicePoint ξ⟩).2 = s • (!₂[-((1 + laneOf η ^ 2) / 8 * (ξ / η).im),
        (ξ / η).re / m, 0] : E3) := fun ξ s ↦ by
    show mfderiv (𝓡 3) (𝓡 3) snakeInv (slicePoint η) (s • slicePoint ξ) = _
    refine ((mfderiv (𝓡 3) (𝓡 3) snakeInv (slicePoint η)).map_smul s _).trans
      (congrArg (s • ·) ?_)
    have h' := mfderiv_snakeInv_plane (1 - laneOf η / 4) y ξ
    have e : 4 - 4 * (1 - laneOf η / 4) = laneOf η := by ring
    rwa [hchart, e, hwy, planePos_laneOf him.ne'] at h'
  refine ⟨⟨?_, ?_⟩, ?_, fun ho ↦ ?_, k, by rwa [hwy], ?_, hcol, fun hI ↦ ?_⟩
  · show EuclideanSpace.proj (2 : Fin 3) (tangentMap (𝓡 3) (𝓡 3) snakeInv x.framed).2 = 0
    rw [hf, hvec]
    simp
  · show 0 < EuclideanSpace.proj (0 : Fin 3) (tangentMap (𝓡 3) (𝓡 3) snakeInv x.direction).2 *
      EuclideanSpace.proj (1 : Fin 3) (tangentMap (𝓡 3) (𝓡 3) snakeInv x.framed).2 -
      EuclideanSpace.proj (1 : Fin 3) (tangentMap (𝓡 3) (𝓡 3) snakeInv x.direction).2 *
      EuclideanSpace.proj (0 : Fin 3) (tangentMap (𝓡 3) (𝓡 3) snakeInv x.framed).2
    rw [hf, hdir, hvec, hvec, mul_div_assoc I ζ η, I_mul_re, I_mul_im]
    have hz : 0 < normSq (ζ / η) :=
      normSq_pos.2 (div_ne_zero hζ (ne_zero_of_im_ne_zero him.ne'))
    rw [normSq_apply] at hz
    simp
    have : 0 < a * c * ((1 + laneOf η ^ 2) / 8) / m *
        ((ζ / η).re * (ζ / η).re + (ζ / η).im * (ζ / η).im) :=
      mul_pos (div_pos (mul_pos (mul_pos ha hc) (by positivity)) hm0) hz
    refine sub_pos.1 (this.trans_eq ?_)
    field_simp
    ring
  · show EuclideanSpace.proj (2 : Fin 3) (tangentMap (𝓡 3) (𝓡 3) snakeInv x.direction).2 = 0
    rw [hdir, hvec]
    simp
  · show EuclideanSpace.proj (0 : Fin 3) (tangentMap (𝓡 3) (𝓡 3) snakeInv x.direction).2 = 0
    rw [hwy] at ho
    rw [hdir, hvec, hout ho]
    simp
  · show _ = !₂[1 - snakeLane o d r f k (snakeHeight y) / 4, y, 0]
    rw [hwy, hlane]
    exact hpt
  · rw [hwy] at hI
    show bif (snakeTip l n k).2 then
      0 < EuclideanSpace.proj (1 : Fin 3) (tangentMap (𝓡 3) (𝓡 3) snakeInv x.direction).2 else
      EuclideanSpace.proj (1 : Fin 3) (tangentMap (𝓡 3) (𝓡 3) snakeInv x.direction).2 < 0
    rw [hdir, hvec]
    have hs := hsgn hI
    cases hb : (snakeTip l n k).2 <;> rw [hb] at hs <;> simp at hs ⊢
    · exact mul_neg_of_pos_of_neg hc (div_neg_of_neg_of_pos hs hm0)
    · exact mul_pos hc (div_pos hs hm0)

/-- A ribbon point of the snake in the cube, read in it: on a branch, framed to the left, with
the colour and direction of that branch. -/
theorem IsSnakePicture.cube_spec (h : IsSnakePicture S ι) (hl : IsLowerLanes o d r f) {x}
    (hx : x ∈ (inCube ((RibbonPicture.ofGraph S.graph).map ι :
      SpacePicture (UnrolledWeightModule n) (CouponColour (UnrolledWeightModule n)))).ribbons) :
    IsFramedLeft x ∧ ∃ k, ∃ y ∈ Icc (snakeBranch o d r f l n k).lo (snakeBranch o d r f l n k).hi,
      x.framed.proj = (snakeBranch o d r f l n k).point y ∧
      x.colour = (snakeTip l n k).1 ∧
      (snakeHeight y ∈ Ioo (snakeSpan k).1 (snakeSpan k).2 →
        bif (snakeTip l n k).2 then 0 < coord 1 x.direction else coord 1 x.direction < 0) := by
  obtain ⟨x', ⟨hx', z, hzbox, hz⟩, rfl⟩ := hx
  obtain ⟨hfl, -, -, k, hk, hpt, hcol, hs⟩ := h.pulled_spec hl hx' hz.symm
  have hy := abs_le.1 (hzbox 1)
  have hlev := snakeLevel_snakeHeight (hzbox 1)
  refine ⟨hfl, k, z 1, ⟨max_le hy.1 ?_, le_min hy.2 ?_⟩, ?_, hcol, hs⟩
  · exact (strictMono_snakeLevel.monotone hk.1).trans_eq hlev
  · exact hlev.symm.trans_le (strictMono_snakeLevel.monotone hk.2)
  · show snakeInv x'.framed.proj = _
    rw [← hz, snakeInv_snakeChart]
    exact hpt

/-- The picture in the cube is made of the seven branches. -/
theorem IsSnakePicture.isBranched_cube (h : IsSnakePicture S ι) (hl : IsLowerLanes o d r f)
    (hl0 : l ≠ 0) :
    IsBranched (inCube ((RibbonPicture.ofGraph S.graph).map ι :
      SpacePicture (UnrolledWeightModule n) (CouponColour (UnrolledWeightModule n))))
      (snakeBranch o d r f l n) := by
  refine ⟨7, Equiv.refl _, fun k ↦ ?_, fun k y _ ↦ ?_, Set.ext fun z ↦ ⟨?_, ?_⟩, fun x hx ↦ ?_⟩
  · show ContinuousOn
      (fun y ↦ (!₂[1 - snakeLane o d r f k (snakeHeight y) / 4, y, 0] : E3)) _
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i ↦ ?_)
    have := (hl.continuousOn_snakeLane k).comp contDiff_snakeHeight.continuous.continuousOn
      fun y hy ↦ (snakeHeight_mem_span (o := o) (d := d) (r := r) (f := f) (l := l) (n := n)
        (k := k) hy).2
    fin_cases i
    · exact continuousOn_const.sub (this.div_const _)
    · exact continuousOn_id
    · exact continuousOn_const
  · simp [snakeBranch]
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨-, k, y, hy, e, -⟩ := h.cube_spec hl hx
    exact mem_iUnion.2 ⟨k, y, hy, e.symm⟩
  · intro hz
    obtain ⟨k, y, hy, rfl⟩ := mem_iUnion.1 hz
    obtain ⟨hy1, hy2⟩ := snakeHeight_mem_span hy
    obtain ⟨x', hx', he⟩ := h.strand_subset hl hl0 hy2
    have he' : x'.framed.proj = snakeChart ((snakeBranch o d r f l n k).point y) :=
      he.trans (snakeChart_branch k y).symm
    refine ⟨_, ⟨x', ⟨hx', ?_⟩, rfl⟩, ?_⟩
    · rw [he']
      refine mem_image_of_mem _ fun i ↦ ?_
      obtain ⟨h0, h8⟩ := hl.snakeLane_bounds (k := k) hy2
      simp only [Equiv.refl_apply] at hy2
      fin_cases i <;> simp [snakeBranch, abs_le]
      · exact ⟨by linarith, by linarith⟩
      · exact abs_le.1 hy1
    · show snakeInv x'.framed.proj = _
      rw [he', snakeInv_snakeChart]
      rfl
  · obtain ⟨hfl, k, y, hy, e, hcol, hs⟩ := h.cube_spec hl hx
    refine ⟨hfl, fun k' y' hy' e' ↦ ?_⟩
    have hpt := e.symm.trans e'
    obtain rfl : y = y' := by
      simpa [snakeBranch] using congrArg (fun v : E3 ↦ v 1) hpt
    have hlane : snakeLane o d r f k (snakeHeight y) = snakeLane o d r f k' (snakeHeight y) := by
      simpa [snakeBranch] using congrArg (fun v : E3 ↦ v 0) hpt
    have hin : snakeHeight y ∈ Ioo (snakeSpan k').1 (snakeSpan k').2 :=
      snakeHeight_mem_span_interior hy'
    obtain rfl : k = k' := by
      by_contra hne
      have hk := (snakeHeight_mem_span hy).2
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · refine (hl.snakeLane_lt hlt hk (Ioo_subset_Icc_self hin) fun ht ↦ ?_).ne hlane.symm
        rcases ht with ⟨rfl, rfl, eW⟩ | ⟨rfl, rfl, eW⟩ <;> rw [eW] at hin
        · exact hin.2.false
        · exact hin.1.false
      · refine (hl.snakeLane_lt hlt (Ioo_subset_Icc_self hin) hk fun ht ↦ ?_).ne hlane
        rcases ht with ⟨rfl, rfl, eW⟩ | ⟨rfl, rfl, eW⟩ <;> rw [eW] at hin
        · exact hin.2.false
        · exact hin.1.false
    exact ⟨hcol, hs hin⟩

/-- In the cube the two squares are flat. -/
theorem IsSnakePicture.coupons_cube (h : IsSnakePicture S ι) :
    (inCube ((RibbonPicture.ofGraph S.graph).map ι :
      SpacePicture (UnrolledWeightModule n) (CouponColour (UnrolledWeightModule n)))).coupons =
    {((fun p : Icc (0 : ℝ × ℝ) 1 ↦ flatCoupon (squareCorner (-3 / 10)) (3 / 40)
        squareHeight p), label l (-l) n),
      ((fun p : Icc (0 : ℝ × ℝ) 1 ↦ flatCoupon
        (squareCorner (2 * sphereHeight + 1 / 10)) (3 / 40)
        squareHeight p), turnedLabel l n)} := by
  obtain ⟨hH, -⟩ := sphereHeight_mem
  have hflat : ∀ w₀ ∈ Icc (-1 / 2 : ℝ) (3 * sphereHeight), ∀ p : Icc (0 : ℝ × ℝ) 1,
      slicePoint (planePos (19 / 10 - 3 / 10 * p.1.1) (w₀ + 1 / 5 * p.1.2)) =
        snakeChart (flatCoupon (squareCorner w₀) (3 / 40)
          squareHeight p) ∧
      flatCoupon (squareCorner w₀) (3 / 40)
          squareHeight p ∈ closedBox := by
    intro w₀ hw₀ p
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := p.2
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at a1 a2 b1 b2
    have hlev : snakeLevel w₀ + squareHeight * p.1.2 = snakeLevel (w₀ + 1 / 5 * p.1.2) := by
      unfold snakeLevel squareHeight
      field_simp
      ring
    have hpt : flatCoupon (squareCorner w₀) (3 / 40)
        squareHeight p =
        !₂[1 - (19 / 10 - 3 / 10 * p.1.1) / 4, snakeLevel (w₀ + 1 / 5 * p.1.2), 0] := by
      rw [← hlev]
      ext i
      fin_cases i <;> simp [flatCoupon, squareCorner]
      ring
    have hmem : snakeLevel (w₀ + 1 / 5 * p.1.2) ∈ Icc (-1 : ℝ) 1 :=
      snakeLevel_mem_iff.2 ⟨by linarith [hw₀.1], by linarith [hw₀.2]⟩
    rw [hpt, snakeChart_place, snakeHeight_snakeLevel hmem]
    refine ⟨rfl, fun i ↦ ?_⟩
    fin_cases i <;> simp [abs_le]
    · constructor <;> linarith
    · simpa using hmem
  show _ '' _ = _
  have e1 : (fun p : Icc (0 : ℝ × ℝ) 1 ↦ slicePoint (shellSquare p.1)) = fun p ↦ snakeChart
      (flatCoupon (squareCorner (-3 / 10)) (3 / 40)
        squareHeight p.1) := funext fun p ↦ by
    rw [← (hflat _ ⟨by norm_num, by linarith⟩ p).1, shellSquare_of_mem p.2]
  have e2 : (fun p : Icc (0 : ℝ × ℝ) 1 ↦
      slicePoint (turnSlice (shellSquare (EmbeddedRibbonGraph.turnOver p.1)))) = fun p ↦ snakeChart
      (flatCoupon (squareCorner (2 * sphereHeight + 1 / 10)) (3 / 40)
        squareHeight p.1) := funext fun p ↦ by
    rw [← (hflat _ ⟨by linarith, by linarith⟩ p).1, turnSlice_shellSquare_turnOver p.2]
  have hall : ∀ c ∈ ((RibbonPicture.ofGraph S.graph).map ι :
      SpacePicture (UnrolledWeightModule n) (CouponColour (UnrolledWeightModule n))).coupons,
      ∃ p, c.1 p ∈ snakeChart '' closedBox := by
    intro c hc
    rw [h.coupons_map, e1, e2] at hc
    rcases hc with rfl | rfl <;>
      exact ⟨⟨0, left_mem_Icc.2 zero_le_one⟩, _,
        (hflat _ ⟨by linarith, by linarith⟩ _).2, rfl⟩
  rw [show (((RibbonPicture.ofGraph S.graph).map ι :
      SpacePicture (UnrolledWeightModule n) (CouponColour (UnrolledWeightModule n))).restrict
        (snakeChart '' closedBox)).coupons = _ from
      (sep_eq_self_iff_mem_true.2 hall).trans h.coupons_map, e1, e2, image_pair]
  simp [Function.comp_def, snakeInv_snakeChart]

end Canon.PantsShell

end
