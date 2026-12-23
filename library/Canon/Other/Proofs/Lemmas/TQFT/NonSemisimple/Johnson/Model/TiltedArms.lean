import Canon.Other.Proofs.Lemmas.QuantumInvariant.Encircling.Drawing
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SpanningBranches
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Drawing
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.TiltedCircle

/-!
# The arms of the leaning circle

Over the height the leaning circle consists of two arms. That on the left passes the legs above the
middle height and in front of them, that on the right below and behind them, and each passes every
place within reach once.

## Main definitions

* `Canon.JohnsonModel.armPoint`: an arm of the leaning circle, over the height.
* `Canon.JohnsonModel.passHeight`: the height at which an arm passes a place.
* `Canon.JohnsonModel.circlePicture`: the picture of the leaning circle.

## Main results

* `Canon.JohnsonModel.passHeight_spec`
* `Canon.JohnsonModel.isBranched_circlePicture`
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff

namespace Canon.JohnsonModel

open StandardSurface (Space)
open Skein (RibbonPicture SpacePicture IsBranched)
open Skein.Encircled (arm circlePoint side halfWidth)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-! ### The arms -/

variable (mid w : ℝ)

/-- The map that carries the circle drawn round lines to the leaning circle in the box. -/
def tiltPlace (p : Space) : Space :=
  !₂[mid + 3 / 2 * w * boxSpan (4 / 3 * p 0), 3 / 10 + 2 / 25 * p 1,
    Layout.lift (3 / 10 + 2 / 25 * p 1 + boxRise (4 / 3 * p 2))]

lemma tiltedCircle_eq (t : ℝ) : tiltedCircle mid w t = tiltPlace mid w (circlePoint true t) := by
  have hneg : ∀ s : ℝ, boxRise (-s) = -boxRise s := fun s => by simp [boxRise, neg_div]
  ext i
  fin_cases i <;>
    simp [tiltedCircle, turningCircle, tiltPlace, circlePoint, side, shift, ← mul_assoc, hneg] <;>
    ring_nf

/-- The height of the picture of the circle in the cube over a height. -/
def armHeight (h : ℝ) : ℝ := 25 / 2 * (h - 3 / 10)

/-- An arm of the leaning circle at a height. -/
def armPoint (b : Bool) (h : ℝ) : Space :=
  tiltPlace mid w (arm true b (armHeight h))

/-- An arm of the leaning circle: that on the right runs downwards. -/
def armBranch (u : κ) (b : Bool) : Skein.Branch κ :=
  ⟨(u, !b), 7 / 25, 8 / 25, armPoint mid w b⟩

/-- The heights at which an arm passes the legs. -/
def armRange (b : Bool) : Set ℝ := bif b then Icc (7 / 25) (3 / 10) else Icc (3 / 10) (8 / 25)

variable {mid w}

lemma abs_armHeight_le {h : ℝ} (hh : h ∈ Icc (7 / 25 : ℝ) (8 / 25)) : |armHeight h| ≤ 1 / 4 := by
  rw [armHeight, abs_le]
  constructor <;> linarith [hh.1, hh.2]

lemma armPoint_one (b : Bool) (h : ℝ) : armPoint mid w b h 1 = h := by
  simp [armPoint, tiltPlace, arm, armHeight]
  ring

lemma armRange_subset (b : Bool) : armRange b ⊆ Icc (7 / 25 : ℝ) (8 / 25) := by
  cases b <;> simp only [armRange, cond_true, cond_false] <;> refine Icc_subset_Icc ?_ ?_ <;>
    norm_num

lemma side_mul_armHeight {b : Bool} {h : ℝ} (hh : h ∈ armRange b) :
    side b * armHeight h ≤ 0 := by
  cases b <;> simp only [armRange, cond_true, cond_false, mem_Icc] at hh <;>
    simp [side, armHeight] <;> linarith

lemma continuous_armPoint (b : Bool) : Continuous (armPoint mid w b) := by
  have ha : Continuous armHeight := by unfold armHeight; fun_prop
  have h : Continuous halfWidth := by unfold halfWidth; fun_prop
  have hs := contDiff_boxSpan.continuous
  have hr := contDiff_boxRise.continuous
  have hl := Layout.contDiff_lift.continuous
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- The abscissa of an arm grows where it passes the legs. -/
lemma strictMonoOn_armPoint (hw : 0 < w) (b : Bool) :
    StrictMonoOn (fun h => armPoint mid w b h 0) (armRange b) := fun h hh h' hh' hlt => by
  have := strictMono_boxSpan (mul_lt_mul_of_pos_left
    (Skein.Encircled.arm_lt_arm true b (show armHeight h < armHeight h' by
      simp only [armHeight]; linarith) (abs_armHeight_le (armRange_subset b hh))
      (abs_armHeight_le (armRange_subset b hh')) (side_mul_armHeight hh) (side_mul_armHeight hh'))
    (by norm_num : (0 : ℝ) < 4 / 3))
  simp only [armPoint, tiltPlace, PiLp.toLp_apply, Matrix.cons_val]
  nlinarith

lemma seven_tenths_lt_boxSpan {c : ℝ} (hc : 3 / 5 ≤ c) : 7 / 10 < boxSpan c := by
  refine lt_of_lt_of_le ?_ (strictMono_boxSpan.monotone hc)
  rw [boxSpan, lt_div_iff₀ (by positivity)]
  have : √(5 / 16 + (3 / 5 : ℝ) ^ 2) < 6 / 7 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  linarith

/-- Where an arm does not pass the legs it is outside their reach. -/
lemma armPoint_outside (hw : 0 < w) {h : ℝ} (hh : h ∈ Icc (7 / 25 : ℝ) (8 / 25)) :
    (h ≤ 3 / 10 → armPoint mid w false h 0 < mid - 21 / 20 * w) ∧
      (3 / 10 ≤ h → mid + 21 / 20 * w < armPoint mid w true h 0) := by
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_armHeight_le hh)
  constructor <;> intro hh' <;> simp [armPoint, tiltPlace]
  · have hc := Skein.Encircled.arm_false_le true h1 (by simp [armHeight]; linarith)
    have := seven_tenths_lt_boxSpan (c := -(4 / 3 * arm true false (armHeight h) 0)) (by linarith)
    rw [boxSpan_neg] at this
    nlinarith
  · have hc := Skein.Encircled.le_arm_true true (by simp [armHeight]; linarith) h2
    have := seven_tenths_lt_boxSpan (c := 4 / 3 * arm true true (armHeight h) 0) (by linarith)
    nlinarith

/-- The arms stay in the box. -/
lemma armPoint_mem (hw : 0 < w) (b : Bool) (h : ℝ) :
    armPoint mid w b h 0 ∈ Ioo (mid - 3 / 2 * w) (mid + 3 / 2 * w) := by
  obtain ⟨s1, s2⟩ := boxSpan_mem (4 / 3 * arm true b (armHeight h) 0)
  simp [armPoint, tiltPlace]
  constructor <;> nlinarith

lemma armPoint_lt (hw : 0 < w) {h : ℝ} (hh : h ∈ Ioo (7 / 25 : ℝ) (8 / 25)) :
    armPoint mid w false h 0 < armPoint mid w true h 0 := by
  have hp : 0 < halfWidth (4 * armHeight h) := Skein.Encircled.halfWidth_pos (by
    rw [armHeight, abs_lt]; constructor <;> linarith [hh.1, hh.2])
  have := strictMono_boxSpan (show 4 / 3 * arm true false (armHeight h) 0 <
    4 / 3 * arm true true (armHeight h) 0 by simp [arm, side]; linarith)
  simp [armPoint, tiltPlace]
  nlinarith

lemma armPoint_meet {h : ℝ} (hh : h = 7 / 25 ∨ h = 8 / 25) :
    armPoint mid w false h = armPoint mid w true h := by
  simp only [armPoint]
  rw [Skein.Encircled.arm_quarter true (y := armHeight h) (by
    rcases hh with rfl | rfl <;> norm_num [armHeight])]

/-- Each arm passes each place within reach once, the left one in front and the other behind. -/
lemma exists_passing (hw : 0 < w) (b : Bool) {T : ℝ} (hT : |T - mid| ≤ 21 / 20 * w) :
    ∃ m ∈ armRange b, m ≠ 3 / 10 ∧ m ∈ Ioo (7 / 25 : ℝ) (8 / 25) ∧
      armPoint mid w b m 0 = T ∧
      bif b then armPoint mid w b m 2 < Layout.lift m
        else Layout.lift m < armPoint mid w b m 2 := by
  obtain ⟨t1, t2⟩ := abs_le.1 hT
  have hend : ∀ {c : ℝ}, 3 / 5 ≤ c → mid + 21 / 20 * w < mid + 3 / 2 * w * boxSpan c ∧
      mid + 3 / 2 * w * boxSpan (-c) < mid - 21 / 20 * w := fun hc => by
    have := seven_tenths_lt_boxSpan hc
    rw [boxSpan_neg]
    constructor <;> nlinarith
  have hc := (EuclideanSpace.proj (0 : Fin 3)).continuous.comp (continuous_armPoint (mid := mid)
    (w := w) b)
  have h45 : (4 / 3 : ℝ) * (3 / 4 * (4 / 5)) = 4 / 5 := by norm_num
  have hval : ∃ m ∈ armRange b, m ≠ 3 / 10 ∧ m ∈ Ioo (7 / 25 : ℝ) (8 / 25) ∧
      armPoint mid w b m 0 = T := by
    cases b
    · obtain ⟨m, hm, he⟩ := intermediate_value_Ioo (show (3 / 10 : ℝ) ≤ 8 / 25 by norm_num)
        hc.continuousOn (show T ∈ Ioo (armPoint mid w false (3 / 10) 0)
          (armPoint mid w false (8 / 25) 0) by
          obtain ⟨-, e1⟩ := hend (le_refl (3 / 5))
          obtain ⟨e2, -⟩ := hend (show 3 / 5 ≤ (4 / 5 : ℝ) by norm_num)
          norm_num [armPoint, tiltPlace, arm, side, armHeight, halfWidth]
          constructor <;> linarith)
      exact ⟨m, Ioo_subset_Icc_self hm, hm.1.ne', ⟨by linarith [hm.1], hm.2⟩, he⟩
    · obtain ⟨m, hm, he⟩ := intermediate_value_Ioo (show (7 / 25 : ℝ) ≤ 3 / 10 by norm_num)
        hc.continuousOn (show T ∈ Ioo (armPoint mid w true (7 / 25) 0)
          (armPoint mid w true (3 / 10) 0) by
          obtain ⟨e2, -⟩ := hend (le_refl (3 / 5))
          obtain ⟨-, e1⟩ := hend (show 3 / 5 ≤ (4 / 5 : ℝ) by norm_num)
          norm_num [armPoint, tiltPlace, arm, side, armHeight, halfWidth]
          constructor <;> linarith)
      exact ⟨m, Ioo_subset_Icc_self hm, hm.2.ne, ⟨hm.1, by linarith [hm.2]⟩, he⟩
  obtain ⟨m, hm, hne, hm', he⟩ := hval
  refine ⟨m, hm, hne, hm', he, ?_⟩
  set y := armHeight m with hy
  have hy0 : y ≠ 0 := by
    simp only [hy, armHeight]
    intro e
    exact hne (by linarith)
  have hn := Skein.Encircled.halfWidth_nonneg (4 * y)
  have hside := side_mul_armHeight hm
  rw [← hy] at hside
  have hp2 : bif b then arm true b y 2 < 0 else 0 < arm true b y 2 := by
    rcases lt_or_gt_of_ne hy0 with e | e <;> cases b <;> simp [side] at hside <;>
      simp [arm, side] <;> linarith
  have hpt : armPoint mid w b m 2 =
      Layout.lift (m + boxRise (4 / 3 * arm true b y 2)) := by
    simp [armPoint, tiltPlace, arm, hy, armHeight]
    congr 1
    ring
  have hmem : ∀ t : ℝ, m + boxRise t ∈ Icc (1 / 10 : ℝ) (1 / 2) := fun t =>
    ⟨by linarith [(boxRise_mem t).1, hm'.1], by linarith [(boxRise_mem t).2, hm'.2]⟩
  have hm0 : m ∈ Icc (1 / 10 : ℝ) (1 / 2) := ⟨by linarith [hm'.1], by linarith [hm'.2]⟩
  have h0 : boxRise 0 = 0 := by simp [boxRise]
  rw [hpt]
  cases b <;> simp only [cond_true, cond_false] at hp2 ⊢
  · refine (lift_lt_lift_iff hm0 (hmem _)).2 ?_
    linarith [strictMono_boxRise (show (0 : ℝ) < 4 / 3 * arm true false y 2 by linarith)]
  · refine (lift_lt_lift_iff (hmem _) hm0).2 ?_
    linarith [strictMono_boxRise (show (4 / 3 : ℝ) * arm true true y 2 < 0 by linarith)]

/-! ### Passing a place -/

variable (mid w) in
/-- The height at which an arm passes the place `T`, if it is within reach. -/
def passHeight (b : Bool) (T : ℝ) : ℝ :=
  invFunOn (fun h => armPoint mid w b h 0) (armRange b) T

lemma passHeight_spec (hw : 0 < w) (b : Bool) {T : ℝ} (hT : |T - mid| ≤ 21 / 20 * w) :
    passHeight mid w b T ∈ armRange b ∧ passHeight mid w b T ≠ 3 / 10 ∧
      passHeight mid w b T ∈ Ioo (7 / 25 : ℝ) (8 / 25) ∧
      armPoint mid w b (passHeight mid w b T) 0 = T ∧
      bif b then armPoint mid w b (passHeight mid w b T) 2 < Layout.lift (passHeight mid w b T)
        else Layout.lift (passHeight mid w b T) < armPoint mid w b (passHeight mid w b T) 2 := by
  obtain ⟨m, hm, hne, hm', he, hdepth⟩ := exists_passing hw b hT
  have hex : ∃ a ∈ armRange b, armPoint mid w b a 0 = T := ⟨m, hm, he⟩
  obtain rfl : passHeight mid w b T = m := (strictMonoOn_armPoint hw b).injOn
    (invFunOn_mem hex) hm ((invFunOn_eq hex).trans he.symm)
  exact ⟨hm, hne, hm', he, hdepth⟩

/-- An arm is on the left of a place up to the height at which it passes it, and then on the
right. -/
lemma armPoint_le_iff (hw : 0 < w) {b : Bool} {T h : ℝ} (hT : |T - mid| ≤ 21 / 20 * w)
    (hh : h ∈ armRange b) :
    (h ≤ passHeight mid w b T ↔ armPoint mid w b h 0 ≤ T) ∧
      (passHeight mid w b T ≤ h ↔ T ≤ armPoint mid w b h 0) := by
  obtain ⟨h1, -, -, h4, -⟩ := passHeight_spec hw b hT
  constructor
  · rw [← (strictMonoOn_armPoint (mid := mid) hw b).le_iff_le hh h1]
    simp only [h4]
  · rw [← (strictMonoOn_armPoint (mid := mid) hw b).le_iff_le h1 hh]
    simp only [h4]

lemma passHeight_lt_passHeight (hw : 0 < w) (b : Bool) {T T' : ℝ}
    (hT : |T - mid| ≤ 21 / 20 * w) (hT' : |T' - mid| ≤ 21 / 20 * w) (h : T < T') :
    passHeight mid w b T < passHeight mid w b T' := by
  obtain ⟨h1, -, -, h4, -⟩ := passHeight_spec hw b hT
  obtain ⟨k1, -, -, k4, -⟩ := passHeight_spec hw b hT'
  refine ((strictMonoOn_armPoint (mid := mid) hw b).lt_iff_lt h1 k1).1 ?_
  simp only [h4, k4]
  exact h

/-! ### The picture of the circle -/

variable {u : κ}

/-- The picture of the leaning circle with the colour `u`. -/
def circlePicture (hw : 0 < w) (u : κ) : SpacePicture κ Coupon :=
  RibbonPicture.ofGraph ((tiltedLink (mid := mid) hw).toFramedLink.toRibbonGraph fun _ => u).1

lemma coupons_circlePicture (hw : 0 < w) :
    (circlePicture (mid := mid) (Coupon := Coupon) hw u).coupons = ∅ := by
  refine eq_empty_iff_forall_notMem.2 ?_
  rintro _ ⟨c, rfl⟩
  exact c.elim0

/-- Each point of the leaning circle is on one of its arms. -/
lemma exists_armPoint_eq (t : ℝ) :
    ∃ b, armHeight (tiltedCircle mid w t 1) = circlePoint true t 1 ∧
      tiltedCircle mid w t 1 ∈ Icc (7 / 25 : ℝ) (8 / 25) ∧
      armPoint mid w b (tiltedCircle mid w t 1) = tiltedCircle mid w t ∧
      b = decide (0 ≤ 3 * cos (2 * π * t) + 4 * sin (2 * π * t)) := by
  obtain ⟨hy, he⟩ := Skein.Encircled.circlePoint_eq_arm true t
  have h1 : tiltedCircle mid w t 1 = 3 / 10 + 2 / 25 * circlePoint true t 1 := by
    rw [tiltedCircle_eq]
    simp [tiltPlace]
  have h2 : armHeight (tiltedCircle mid w t 1) = circlePoint true t 1 := by
    rw [h1, armHeight]; ring
  refine ⟨_, h2, ?_, ?_, rfl⟩
  · rw [h1]
    obtain ⟨a, b⟩ := abs_le.1 hy
    constructor <;> linarith
  · simp only [armPoint, h2]
    rw [← he, ← tiltedCircle_eq]

lemma exists_tiltedCircle_eq (b : Bool) {h : ℝ} (hh : h ∈ Icc (7 / 25 : ℝ) (8 / 25)) :
    ∃ t, tiltedCircle mid w t = armPoint mid w b h := by
  obtain ⟨t, -, ht⟩ := Skein.Encircled.exists_circlePoint_eq_arm true b (abs_armHeight_le hh)
  exact ⟨t, by rw [tiltedCircle_eq, ht]; rfl⟩

/-- The picture of the leaning circle is made of its arms. -/
theorem isBranched_circlePicture (hw : 0 < w) :
    IsBranched (circlePicture (mid := mid) (Coupon := Coupon) hw u) (armBranch mid w u) := by
  set L := (tiltedLink (mid := mid) hw).toFramedLink
  set T := (L.toRibbonGraph (Coupon := Coupon) fun _ => u).1
  have hvel : ∀ (i : Fin L.numComponents) t, T.velocity (.inl i) t = tiltVelocity mid w t :=
      fun i t => by
    show (mfderivWithin 𝓘(ℝ) (𝓡 3) (tiltedCircle mid w) univ t (1 : ℝ) : Space) = _
    rw [mfderivWithin_univ, mfderiv_eq_fderiv]
    show fderiv ℝ (tiltedCircle mid w) t 1 = _
    rw [fderiv_apply_one_eq_deriv]
    rfl
  refine ⟨2, finTwoEquiv, fun i => (continuous_armPoint _).continuousOn,
    fun i y _ => armPoint_one _ y, ?_, ?_⟩
  · ext z
    simp only [RibbonPicture.ribbonSet, mem_image, mem_iUnion]
    constructor
    · rintro ⟨_, ⟨e, t, -, q, hq, rfl⟩, rfl⟩
      rcases e with i | i
      · obtain ⟨b, -, hm, he, -⟩ := exists_armPoint_eq (mid := mid) (w := w) t
        refine ⟨finTwoEquiv.symm b, _, by simpa [armBranch] using hm, ?_⟩
        rw [Equiv.apply_symm_apply]
        exact he
      · exact i.elim0
    · rintro ⟨i, y, hy, rfl⟩
      obtain ⟨t, ht⟩ := exists_tiltedCircle_eq (mid := mid) (w := w) (finTwoEquiv i)
        (h := y) hy
      exact ⟨_, ⟨.inl ⟨0, Nat.one_pos⟩, t, mem_univ _, 1, one_pos, rfl⟩, ht⟩
  · rintro _ ⟨e, t, -, q, hq, rfl⟩
    rcases e with i | i
    swap; · exact i.elim0
    have hpl : 0 < tiltVelocity mid w t 0 ^ 2 + tiltVelocity mid w t 1 ^ 2 := by
      rcases velocity_planar_ne_zero (mid := mid) hw t with e | e <;> positivity
    refine ⟨⟨?_, ?_⟩, fun j y hy he => ?_⟩
    · show EuclideanSpace.proj (2 : Fin 3) (leftField (tiltVelocity mid w t)) = 0
      simp [leftField]
    · show 0 < EuclideanSpace.proj (0 : Fin 3) (q • T.velocity (.inl i) t) *
          EuclideanSpace.proj (1 : Fin 3) (leftField (tiltVelocity mid w t)) -
        EuclideanSpace.proj (1 : Fin 3) (q • T.velocity (.inl i) t) *
          EuclideanSpace.proj (0 : Fin 3) (leftField (tiltVelocity mid w t))
      rw [show T.velocity (.inl i) t = _ from hvel i t]
      simp [leftField]
      nlinarith [mul_pos hq hpl]
    obtain ⟨b, -, hm, hb, hbdef⟩ := exists_armPoint_eq (mid := mid) (w := w) t
    set b' := finTwoEquiv j
    have he' : tiltedCircle mid w t = armPoint mid w b' y := he
    have hy1 : y = tiltedCircle mid w t 1 := by rw [he', armPoint_one]
    have hlt := armPoint_lt (mid := mid) hw (h := y) hy
    obtain rfl : b' = b := by
      rw [← hy1, he'] at hb
      have h0 := congrArg (fun q : Space => q 0) hb
      clear_value b'
      cases b' <;> cases b <;> first | rfl | (exfalso; linarith)
    refine ⟨rfl, ?_⟩
    show bif !b' then 0 < EuclideanSpace.proj (1 : Fin 3) (q • T.velocity (.inl i) t)
      else EuclideanSpace.proj (1 : Fin 3) (q • T.velocity (.inl i) t) < 0
    rw [show T.velocity (.inl i) t = _ from hvel i t, hbdef, map_smul, smul_eq_mul]
    have hv1 : tiltVelocity mid w t 1 =
        2 * π * ((-4 * sin (2 * π * t) - 3 * cos (2 * π * t)) / 250) := by simp [tiltVelocity_eq]
    have hne : 3 * cos (2 * π * t) + 4 * sin (2 * π * t) ≠ 0 := fun e => by
      have hw0 : halfWidth (4 * armHeight y) = 0 := by
        obtain ⟨-, h2, -⟩ := exists_armPoint_eq (mid := mid) (w := w) t
        have : circlePoint true t 1 = armHeight y := by
          rw [hy1]; exact ((exists_armPoint_eq (mid := mid) (w := w) t).choose_spec.1).symm
        rw [halfWidth, ← this]
        simp [circlePoint]
        rw [Real.sqrt_eq_zero']
        nlinarith [sin_sq_add_cos_sq (2 * π * t)]
      have := Skein.Encircled.halfWidth_pos (w := 4 * armHeight y) (by
        rw [armHeight, abs_lt]
        have h1 : (7 / 25 : ℝ) < y := hy.1
        have h2 : y < 8 / 25 := hy.2
        constructor <;> linarith)
      linarith
    rcases lt_or_gt_of_ne hne with e | e
    · simp [not_le.2 e, hv1]
      nlinarith [mul_pos (mul_pos hq pi_pos) (neg_pos.2 e)]
    · simp [e.le, hv1]
      nlinarith [mul_pos (mul_pos hq pi_pos) e]

end Canon.JohnsonModel

end
