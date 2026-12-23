import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.AdjacentModel
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.LevelPlan

/-!
# Plans from models of adjacent vertices

A model of two adjacent vertices gives, for two heights of these near a common one, straight lines
for all segments there. In a short window they make a plan fit for the slab of either vertex, and
one in the position of a drawing when the model is flat.

## Main definitions

* `Canon.Skein.RibbonLevel.linePoint`: straight segments with linearly changing framings.
* `Canon.Skein.RibbonLevel.PairModel.IsTight`: a window so short that the lines keep apart.
* `Canon.Skein.RibbonLevel.Layout.IsPairPlan`: a plan that follows a model at one of its
  vertices.

## Main results

* `Canon.Skein.RibbonLevel.PairModel.IsGood.eventually_isTight`
* `Canon.Skein.RibbonLevel.Layout.IsPairPlan.isSlabPlan`
* `Canon.Skein.RibbonLevel.Layout.IsPairPlan.isDrawnPlan`
-/

noncomputable section

open Set Filter
open scoped Topology RealInnerProductSpace

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {S : Shape κ Coupon}

/-- A real farther than `|δ|` from both ends of a span is on one side of its triple. -/
theorem outside_of_far {X c δ l : ℝ} (hδ : δ ≠ 0) (h₁ : |δ| < |X - c|) (h₂ : |δ| < |X - (c + δ)|)
    (hl : l ∈ Icc (-1 : ℝ) 2) : (X < c ∧ X < c + δ * l) ∨ (c < X ∧ c + δ * l < X) := by
  rcases hδ.lt_or_gt with hd | hd
  · rw [abs_of_neg hd] at h₁ h₂
    rcases lt_abs.1 h₁ with h | h <;> rcases lt_abs.1 h₂ with h' | h' <;>
      first
      | exact .inl ⟨by linarith, by nlinarith [hl.1, hl.2]⟩
      | exact .inr ⟨by linarith, by nlinarith [hl.1, hl.2]⟩
  · rw [abs_of_pos hd] at h₁ h₂
    rcases lt_abs.1 h₁ with h | h <;> rcases lt_abs.1 h₂ with h' | h' <;>
      first
      | exact .inl ⟨by linarith, by nlinarith [hl.1, hl.2]⟩
      | exact .inr ⟨by linarith, by nlinarith [hl.1, hl.2]⟩

/-- The place at height `x` and framing at height `y` of the line of direction `d` through `c` at
the height `a`, its framing there `f` and changing at the rate `g`. -/
def linePoint (c : ℝ × ℝ) (a : ℝ) (d f g : Point) (x y : ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  (c + (x - a) • slope d, horizontalPart d (f + (y - a) • g))

theorem slope_neg (d : Point) : slope (-d) = slope d := by
  simp [slope, planeCoords, inv_neg]

theorem horizontalPart_neg (d f : Point) : horizontalPart (-d) f = horizontalPart d f := by
  rw [horizontalPart_eq_slope, horizontalPart_eq_slope, slope_neg]

theorem horizontalPart_add_smul (d f g : Point) (t : ℝ) :
    horizontalPart d (f + t • g) = horizontalPart d f + t • horizontalPart d g := by
  simp only [horizontalPart_eq_slope, planeCoords_add, planeCoords_smul, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  module

theorem slope_liftPoint (v : ℝ × ℝ) (y : ℝ) : slope (liftPoint v y) = y⁻¹ • v := by
  simp [slope]

theorem _root_.ContinuousAt.slope {X : Type*} [TopologicalSpace X] {d : X → Point} {x : X}
    (hd : ContinuousAt d x) (hne : d x 1 ≠ 0) :
    ContinuousAt (fun y => RibbonLevel.slope (d y)) x :=
  ((((PiLp.continuous_apply 2 _ 1).continuousAt.comp hd).inv₀ hne).smul
    (continuous_planeCoords.continuousAt.comp hd))

/-- A line with the vertical framing runs against its direction in the plane. -/
theorem linePoint_vertical (c v : ℝ × ℝ) (a z x y : ℝ) :
    linePoint c a (liftPoint v z) (liftPoint 0 1) 0 x y = (c + (x - a) • z⁻¹ • v, -(z⁻¹ • v)) := by
  simp [linePoint, slope_liftPoint, horizontalPart_eq_slope]

/-- The line of an arm through its node at the height `a`. -/
def Arm.line (A : Arm) (a : ℝ) : ℝ → ℝ → (ℝ × ℝ) × (ℝ × ℝ) :=
  linePoint A.centre a A.dir A.frame A.rate

/-- The middle segment between the nodes of two arms at the heights `a` and `b`. -/
def middleLine (A B : Arm) (a b : ℝ) : ℝ → ℝ → (ℝ × ℝ) × (ℝ × ℝ) :=
  linePoint A.centre a (liftPoint (B.centre - A.centre) (b - a)) A.frame
    ((b - a)⁻¹ • (B.frame - A.frame))

theorem middleLine_swap {A B : Arm} {a b : ℝ} (hab : a ≠ b) :
    middleLine A B a b = middleLine B A b a := by
  have hd : liftPoint (A.centre - B.centre) (a - b) =
      -liftPoint (B.centre - A.centre) (b - a) := by
    rw [← liftPoint_neg, neg_sub, neg_sub]
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have hg : (a - b)⁻¹ • (A.frame - B.frame) = (b - a)⁻¹ • (B.frame - A.frame) := by
    rw [← neg_sub b a, inv_neg, neg_smul, ← smul_neg, neg_sub]
  funext x y
  simp only [middleLine, linePoint, hd, hg, slope_neg, horizontalPart_neg, slope_liftPoint]
  have k : ∀ z, (z - a) * (b - a)⁻¹ = (z - b) * (b - a)⁻¹ + 1 := fun z => by
    field_simp
    ring
  refine congrArg₂ Prod.mk ?_ (congrArg _ ?_) <;>
  · simp only [smul_smul, k]
    module

/-- A segment given by a point at the height `h` and its change for one unit of height. -/
def otherLine (h : ℝ) (o : ((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) (x y : ℝ) :
    (ℝ × ℝ) × (ℝ × ℝ) :=
  (o.1.1 + (x - h) • o.2.1, o.1.2 + (y - h) • o.2.2)

namespace PairModel

variable {ι : Type w}

/-- With the arms at the heights `a` and `b` the lines of the model keep apart in the window of
half width `r` round `h`, and none of their framings becomes tangent. -/
structure IsTight (M : PairModel ι) (s t h a b r : ℝ) : Prop where
  sign_armA : 0 < s * M.armA.dir 1
  sign_armB : 0 < t * M.armB.dir 1
  isLevel_others : ∀ x ∈ Icc (h - r) (h + r), IsLevel fun i => otherLine h (M.others i) x x
  others_ne_arm : ∀ x ∈ Icc (h - r) (h + r), ∀ y ∈ Icc (h - r) (h + r), ∀ i,
    (otherLine h (M.others i) x x).1 ≠ (M.armA.line a y x).1 ∧
      (otherLine h (M.others i) x x).1 ≠ (M.armB.line b y x).1
  others_ne_middle : ∀ x ∈ Icc (h - r) (h + r), ∀ i, ∀ l ∈ Icc (0 : ℝ) 1,
    (otherLine h (M.others i) x x).1 ≠ M.armA.centre + l • M.gap
  arms_ne : ∀ x ∈ Icc (h - r) (h + r), ∀ y ∈ Icc (h - r) (h + r),
    (M.armA.line a y x).1 ≠ (M.armB.line b x x).1
  armA_ne_middle : ∀ x ∈ Icc (h - r) (h + r), ∀ l ∈ Icc (1 / 2 : ℝ) 1,
    (M.armA.line a x x).1 ≠ M.armA.centre + l • M.gap
  armB_ne_middle : ∀ x ∈ Icc (h - r) (h + r), ∀ l ∈ Icc (0 : ℝ) (1 / 2),
    (M.armB.line b x x).1 ≠ M.armA.centre + l • M.gap
  slope_armA_ne : (b - a) • slope M.armA.dir ≠ M.gap
  slope_armB_ne : (b - a) • slope M.armB.dir ≠ M.gap
  independent_arm : ∀ x ∈ Icc (h - r) (h + r),
    LinearIndependent ℝ ![M.armA.dir, M.armA.frame + (x - a) • M.armA.rate] ∧
      LinearIndependent ℝ ![M.armB.dir, M.armB.frame + (x - b) • M.armB.rate]
  independent_middle : ∀ l ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
    ![liftPoint M.gap (b - a), (1 - l) • M.armA.frame + l • M.armB.frame]
  turn_armA : ∀ α ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
    ![(1 - α) • M.armA.dir + α • liftPoint M.gap (b - a), M.armA.frame]
  turn_armB : ∀ α ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
    ![(1 - α) • M.armB.dir + α • -liftPoint M.gap (b - a), M.armB.frame]

/-- The same model seen from the second vertex. -/
def swap (M : PairModel ι) : PairModel ι := (M.armB, M.armA, M.2.2)

theorem IsTight.swap {M : PairModel ι} {s t h a b r : ℝ} (H : M.IsTight s t h a b r) :
    M.swap.IsTight t s h b a r := by
  have hg : M.swap.gap = -M.gap := by simp [PairModel.swap]
  have hl : ∀ {l : ℝ}, M.armA.centre + (1 - l) • M.gap = M.swap.armA.centre + l • M.swap.gap :=
    fun {l} => by simp only [PairModel.swap, gap, armA, armB]; module
  have hlift : liftPoint M.swap.gap (a - b) = -liftPoint M.gap (b - a) := by
    rw [hg, ← liftPoint_neg, neg_sub b a]
  refine ⟨H.sign_armB, H.sign_armA, H.isLevel_others,
    fun x hx y hy i => (H.others_ne_arm x hx y hy i).symm,
    fun x hx i l hl' => hl ▸ H.others_ne_middle x hx i _ ⟨by linarith [hl'.2], by linarith [hl'.1]⟩,
    fun x hx y hy e => H.arms_ne y hy x hx e.symm,
    fun x hx l hl' => hl ▸ H.armB_ne_middle x hx _ ⟨by linarith [hl'.2], by linarith [hl'.1]⟩,
    fun x hx l hl' => hl ▸ H.armA_ne_middle x hx _ ⟨by linarith [hl'.2], by linarith [hl'.1]⟩,
    ?_, ?_, fun x hx => (H.independent_arm x hx).symm, fun l hl' => ?_, ?_, ?_⟩
  · rw [hg, ← neg_sub b a, neg_smul]
    exact fun e => H.slope_armB_ne (neg_injective e)
  · rw [hg, ← neg_sub b a, neg_smul]
    exact fun e => H.slope_armA_ne (neg_injective e)
  · have h' := H.independent_middle (1 - l) ⟨by linarith [hl'.2], by linarith [hl'.1]⟩
    rw [hlift]
    refine LinearIndependent.pair_iff.2 fun x y e => ?_
    have := LinearIndependent.pair_iff.1 h' (-x) y (by
      rw [← e]; simp only [PairModel.swap, armA, armB]; module)
    exact ⟨neg_eq_zero.1 this.1, this.2⟩
  · intro α hα
    rw [hlift]
    exact H.turn_armB α hα
  · intro α hα
    rw [hlift, neg_neg]
    exact H.turn_armA α hα

/-- A good model is tight in a short window, also after a small move. -/
theorem IsGood.eventually_isTight [Fintype ι] {M : PairModel ι} {s t : ℝ} (H : M.IsGood s t)
    (h : ℝ) :
    ∀ᶠ z : (PairModel ι × ℝ × ℝ) × ℝ in 𝓝 ((M, h, h), 0),
      z.1.1.IsTight s t h z.1.2.1 z.1.2.2 z.2 := by
  have sA : M.armA.dir 1 ≠ 0 := right_ne_zero_of_mul H.isGood_armA.1.ne'
  have sB : M.armB.dir 1 ≠ 0 := right_ne_zero_of_mul H.isGood_armB.1.ne'
  -- a condition that holds near the middle of the window holds on a short one
  have key : ∀ {Φ : (PairModel ι × ℝ × ℝ) × ℝ × ℝ → Prop},
      (∀ᶠ y in 𝓝 ((M, h, h), h, h), Φ y) →
        ∀ᶠ z : (PairModel ι × ℝ × ℝ) × ℝ in 𝓝 ((M, h, h), 0),
          ∀ x ∈ Icc (h - z.2) (h + z.2), ∀ y ∈ Icc (h - z.2) (h + z.2), Φ (z.1, x, y) := by
    intro Φ hΦ
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hΦ
    refine Metric.eventually_nhds_iff.2 ⟨ε, hε, fun z hz x hx y hy => hball ?_⟩
    obtain ⟨h₁, h₂⟩ := max_lt_iff.1 (lt_of_eq_of_lt Prod.dist_eq.symm hz)
    rw [Real.dist_eq, sub_zero] at h₂
    simp only [Prod.dist_eq, max_lt_iff] at h₁ ⊢
    refine ⟨h₁, ?_, ?_⟩ <;> rw [Real.dist_eq, abs_lt] <;>
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2, le_abs_self z.2]
  have segment : ∀ {K : Set ℝ}, IsCompact K → ∀ {X : Type w} [TopologicalSpace X] {x₀ : X}
      {f : X × ℝ → ℝ × ℝ}, (∀ l ∈ K, ContinuousAt f (x₀, l)) → (∀ l ∈ K, f (x₀, l) ≠ 0) →
      ∀ᶠ x in 𝓝 x₀, ∀ l ∈ K, f (x, l) ≠ 0 := fun {K} hK {X} _ {x₀ f} hc hne =>
    IsCompact.eventually_forall_of_forall_eventually hK fun l hl =>
      (hc l hl).eventually_ne (hne l hl)
  have cM : Continuous fun y : (PairModel ι × ℝ × ℝ) × ℝ × ℝ => y.1.1 := by fun_prop
  have lineA : ContinuousAt (fun y : (PairModel ι × ℝ × ℝ) × ℝ × ℝ =>
      (y.1.1.armA.line y.1.2.1 y.2.2 y.2.1).1) ((M, h, h), h, h) :=
    (by fun_prop : Continuous fun y : (PairModel ι × ℝ × ℝ) × ℝ × ℝ =>
      y.1.1.armA.centre).continuousAt.add ((by fun_prop : Continuous fun y : (PairModel ι × ℝ × ℝ) ×
      ℝ × ℝ => y.2.2 - y.1.2.1).continuousAt.smul ((by fun_prop : Continuous fun y :
      (PairModel ι × ℝ × ℝ) × ℝ × ℝ => y.1.1.armA.dir).continuousAt.slope sA))
  have lineB : ∀ (π : (PairModel ι × ℝ × ℝ) × ℝ × ℝ → ℝ), Continuous π →
      ContinuousAt (fun y : (PairModel ι × ℝ × ℝ) × ℝ × ℝ =>
        (y.1.1.armB.line y.1.2.2 (π y) y.2.1).1) ((M, h, h), h, h) := fun π hπ =>
    (by fun_prop : Continuous fun y : (PairModel ι × ℝ × ℝ) × ℝ × ℝ =>
      y.1.1.armB.centre).continuousAt.add ((by fun_prop : Continuous fun y : (PairModel ι × ℝ × ℝ) ×
      ℝ × ℝ => π y - y.1.2.2).continuousAt.smul ((by fun_prop : Continuous fun y :
      (PairModel ι × ℝ × ℝ) × ℝ × ℝ => y.1.1.armB.dir).continuousAt.slope sB))
  have other : ∀ i, Continuous fun y : (PairModel ι × ℝ × ℝ) × ℝ × ℝ =>
      otherLine h (y.1.1.others i) y.2.1 y.2.1 := fun i => by
    unfold otherLine
    fun_prop
  have at0 : ∀ i, otherLine h (M.others i) h h = (M.others i).1 := fun i => by
    simp [otherLine]
  have e₁ : ∀ᶠ y in 𝓝 ((M, h, h), h, h),
      IsLevel fun i => otherLine h (y.1.1.others i) y.2.1 y.2.1 := by
    have hi : ∀ᶠ y in 𝓝 ((M, h, h), h, h), ∀ i, (otherLine h (y.1.1.others i) y.2.1 y.2.1).2 ≠ 0 ∧
        ∀ j, i ≠ j → (otherLine h (y.1.1.others i) y.2.1 y.2.1).1 ≠
          (otherLine h (y.1.1.others j) y.2.1 y.2.1).1 :=
      eventually_all.2 fun i => ((other i).snd.continuousAt.eventually_ne
        (by simpa [at0] using H.isLevel_others.2 i)).and <| eventually_all.2 fun j => by
          by_cases hij : i = j
          · exact .of_forall fun _ hne => absurd hij hne
          · filter_upwards [((other i).fst.sub (other j).fst).continuousAt.eventually_ne
              (show _ ≠ (0 : ℝ × ℝ) by
                simpa [at0, sub_eq_zero] using H.isLevel_others.1.ne hij)] with y hy _
            exact sub_ne_zero.1 hy
    filter_upwards [hi] with y hy
    exact ⟨fun i j e => by_contra fun hne => (hy i).2 j hne e, fun i => (hy i).1⟩
  have e₂ : ∀ᶠ y in 𝓝 ((M, h, h), h, h), ∀ i,
      (otherLine h (y.1.1.others i) y.2.1 y.2.1).1 ≠ (y.1.1.armA.line y.1.2.1 y.2.2 y.2.1).1 ∧
      (otherLine h (y.1.1.others i) y.2.1 y.2.1).1 ≠ (y.1.1.armB.line y.1.2.2 y.2.2 y.2.1).1 := by
    refine eventually_all.2 fun i => ?_
    have hu := H.apart i 0 (left_mem_Icc.2 zero_le_one)
    have hv := H.apart i 1 (right_mem_Icc.2 zero_le_one)
    filter_upwards [((other i).fst.continuousAt.sub lineA).eventually_ne (show _ ≠ (0 : ℝ × ℝ) by
      simpa [at0, sub_eq_zero, Arm.line, linePoint] using hu),
      ((other i).fst.continuousAt.sub (lineB (fun y => y.2.2) (by fun_prop))).eventually_ne
        (show _ ≠ (0 : ℝ × ℝ) by simpa [at0, sub_eq_zero, Arm.line, linePoint] using hv)]
      with y h₁ h₂
    exact ⟨sub_ne_zero.1 h₁, sub_ne_zero.1 h₂⟩
  have e₃ : ∀ᶠ y in 𝓝 ((M, h, h), h, h), ∀ i, ∀ l ∈ Icc (0 : ℝ) 1,
      (otherLine h (y.1.1.others i) y.2.1 y.2.1).1 - (y.1.1.armA.centre + l • y.1.1.gap) ≠ 0 :=
    eventually_all.2 fun i => segment isCompact_Icc
      (fun l _ => (((other i).fst.comp continuous_fst).sub
        (by fun_prop : Continuous fun x : ((PairModel ι × ℝ × ℝ) × ℝ × ℝ) × ℝ =>
          x.1.1.1.armA.centre + x.2 • x.1.1.1.gap)).continuousAt)
      fun l hl => by simpa [at0, sub_eq_zero] using H.apart i l hl
  have e₄ : ∀ᶠ y in 𝓝 ((M, h, h), h, h),
      (y.1.1.armA.line y.1.2.1 y.2.2 y.2.1).1 - (y.1.1.armB.line y.1.2.2 y.2.1 y.2.1).1 ≠ 0 :=
    (lineA.sub (lineB (fun y => y.2.1) (by fun_prop))).eventually_ne (show _ ≠ (0 : ℝ × ℝ) by
      simpa [Arm.line, linePoint, sub_eq_zero] using (sub_ne_zero.1 H.gap_ne).symm)
  have e₅ : ∀ᶠ y in 𝓝 ((M, h, h), h, h), ∀ l ∈ Icc (1 / 2 : ℝ) 1,
      (y.1.1.armA.line y.1.2.1 y.2.2 y.2.1).1 - (y.1.1.armA.centre + l • y.1.1.gap) ≠ 0 :=
    segment isCompact_Icc (fun l _ => (ContinuousAt.comp (f := Prod.fst)
      (x := (((M, h, h), h, h), l)) lineA continuousAt_fst).sub
      (by fun_prop : Continuous fun x : ((PairModel ι × ℝ × ℝ) × ℝ × ℝ) × ℝ =>
        x.1.1.1.armA.centre + x.2 • x.1.1.1.gap).continuousAt) fun l hl => by
      have hl0 : l ≠ 0 := by linarith [hl.1]
      simpa [Arm.line, linePoint, hl0] using H.gap_ne
  have e₆ : ∀ᶠ y in 𝓝 ((M, h, h), h, h), ∀ l ∈ Icc (0 : ℝ) (1 / 2),
      (y.1.1.armB.line y.1.2.2 y.2.1 y.2.1).1 - (y.1.1.armA.centre + l • y.1.1.gap) ≠ 0 :=
    segment isCompact_Icc (fun l _ => (ContinuousAt.comp (f := Prod.fst)
      (x := (((M, h, h), h, h), l)) (lineB (fun y => y.2.1) (by fun_prop)) continuousAt_fst).sub
      (by fun_prop : Continuous fun x : ((PairModel ι × ℝ × ℝ) × ℝ × ℝ) × ℝ =>
        x.1.1.1.armA.centre + x.2 • x.1.1.1.gap).continuousAt) fun l hl => by
      have hl1 : 1 - l ≠ 0 := by linarith [hl.2]
      have e : (M.armB.line h h h).1 - (M.armA.centre + l • M.gap) = (1 - l) • M.gap := by
        simp only [Arm.line, linePoint, gap, sub_self, zero_smul, add_zero]
        module
      show (M.armB.line h h h).1 - (M.armA.centre + l • M.gap) ≠ 0
      rw [e]
      exact smul_ne_zero hl1 H.gap_ne
  have indep : ∀ {X : Type w} [TopologicalSpace X] {x₀ : X} {d f : X → Point},
      ContinuousAt d x₀ → ContinuousAt f x₀ → LinearIndependent ℝ ![d x₀, f x₀] →
      ∀ᶠ x in 𝓝 x₀, LinearIndependent ℝ ![d x, f x] := fun {X} _ {x₀ d f} hd hf h₀ =>
    (continuousAt_pi.2 (fun i => by fin_cases i <;> simpa) : ContinuousAt
      (fun x => ![d x, f x]) x₀).eventually (isOpen_setOfPred_linearIndependent.mem_nhds h₀)
  have e₇ : ∀ᶠ y in 𝓝 ((M, h, h), h, h),
      LinearIndependent ℝ
          ![y.1.1.armA.dir, y.1.1.armA.frame + (y.2.1 - y.1.2.1) • y.1.1.armA.rate] ∧
        LinearIndependent ℝ
          ![y.1.1.armB.dir, y.1.1.armB.frame + (y.2.1 - y.1.2.2) • y.1.1.armB.rate] :=
    (indep (by fun_prop) (by fun_prop) (by
      simpa using H.isGood_armA.2 0 (left_mem_Icc.2 zero_le_one))).and
    (indep (by fun_prop) (by fun_prop) (by
      simpa using H.isGood_armB.2 0 (left_mem_Icc.2 zero_le_one)))
  have e₈ : ∀ᶠ z : (PairModel ι × ℝ × ℝ) × ℝ in 𝓝 ((M, h, h), 0), ∀ l ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![liftPoint z.1.1.gap (z.1.2.2 - z.1.2.1),
          (1 - l) • z.1.1.armA.frame + l • z.1.1.armB.frame] ∧
        LinearIndependent ℝ ![(1 - l) • z.1.1.armA.dir +
            l • liftPoint z.1.1.gap (z.1.2.2 - z.1.2.1), z.1.1.armA.frame] ∧
        LinearIndependent ℝ ![(1 - l) • z.1.1.armB.dir +
            l • -liftPoint z.1.1.gap (z.1.2.2 - z.1.2.1), z.1.1.armB.frame] :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun l hl =>
      (indep (by fun_prop) (by fun_prop) (by simpa using H.middle l hl)).and
      ((indep (by fun_prop) (by fun_prop) (by simpa using H.isGood_armA.2 l hl)).and
      (indep (by fun_prop) (by fun_prop) (by
        simpa [← liftPoint_neg] using H.isGood_armB.2 l hl)))
  have sign : ∀ᶠ z : (PairModel ι × ℝ × ℝ) × ℝ in 𝓝 ((M, h, h), 0),
      0 < s * z.1.1.armA.dir 1 ∧ 0 < t * z.1.1.armB.dir 1 :=
    ((by fun_prop : Continuous fun z : (PairModel ι × ℝ × ℝ) × ℝ => s * z.1.1.armA.dir 1).tendsto
      _ |>.eventually_const_lt H.isGood_armA.1).and
    ((by fun_prop : Continuous fun z : (PairModel ι × ℝ × ℝ) × ℝ => t * z.1.1.armB.dir 1).tendsto
      _ |>.eventually_const_lt H.isGood_armB.1)
  have slopes : ∀ᶠ z : (PairModel ι × ℝ × ℝ) × ℝ in 𝓝 ((M, h, h), 0),
      (z.1.2.2 - z.1.2.1) • RibbonLevel.slope z.1.1.armA.dir - z.1.1.gap ≠ 0 ∧
        (z.1.2.2 - z.1.2.1) • RibbonLevel.slope z.1.1.armB.dir - z.1.1.gap ≠ 0 := by
    have hd : Continuous fun z : (PairModel ι × ℝ × ℝ) × ℝ => z.1.2.2 - z.1.2.1 := by fun_prop
    have hg : Continuous fun z : (PairModel ι × ℝ × ℝ) × ℝ => z.1.1.gap := by fun_prop
    exact (((hd.continuousAt.smul ((by fun_prop : Continuous fun z : (PairModel ι × ℝ × ℝ) × ℝ =>
      z.1.1.armA.dir).continuousAt.slope sA)).sub hg.continuousAt).eventually_ne
        (by simpa using neg_ne_zero.2 H.gap_ne)).and
      (((hd.continuousAt.smul ((by fun_prop : Continuous fun z : (PairModel ι × ℝ × ℝ) × ℝ =>
      z.1.1.armB.dir).continuousAt.slope sB)).sub hg.continuousAt).eventually_ne
        (by simpa using neg_ne_zero.2 H.gap_ne))
  filter_upwards [key (e₁.and (e₂.and (e₃.and (e₄.and (e₅.and (e₆.and e₇)))))), e₈, sign, slopes]
    with z hz h₈ hsg hsl
  exact ⟨hsg.1, hsg.2, fun x hx => (hz x hx x hx).1, fun x hx y hy => (hz x hx y hy).2.1,
    fun x hx i l hl => sub_ne_zero.1 ((hz x hx x hx).2.2.1 i l hl),
    fun x hx y hy => sub_ne_zero.1 (hz x hx y hy).2.2.2.1,
    fun x hx l hl => sub_ne_zero.1 ((hz x hx x hx).2.2.2.2.1 l hl),
    fun x hx l hl => sub_ne_zero.1 ((hz x hx x hx).2.2.2.2.2.1 l hl),
    sub_ne_zero.1 hsl.1, sub_ne_zero.1 hsl.2, fun x hx => (hz x hx x hx).2.2.2.2.2.2,
    fun l hl => (h₈ l hl).1, fun l hl => (h₈ l hl).2.1, fun l hl => (h₈ l hl).2.2⟩

end PairModel

namespace Layout

variable {L : Layout S}

/-- A framing against the strand's course in `x` is one of a drawing. -/
theorem left_of_course {k : Fin S.numSegments} {z δ : ℝ} (hz : 0 < L.dir k 1 * z) (hδ : 0 < δ) :
    bif (L.segmentEnd k).2 then -(δ / z) < 0 else 0 < -(δ / z) := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hz with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · simp [segmentEnd, h₁, div_pos hδ h₂]
  · simp [segmentEnd, h₁.not_gt, div_neg_of_pos_of_neg hδ h₂]

/-- The parameter of a middle segment from the height `a` to `b` at a height on its side of `a`
within the slab is at most one half. -/
theorem param_mem_half {p p' a b : ℝ} (hab : a < b → p' ≤ (a + b) / 2)
    (hba : b < a → (a + b) / 2 ≤ p) :
    (b < a → ∀ x ∈ Icc p a, (x - a) / (b - a) ∈ Icc (0 : ℝ) (1 / 2)) ∧
      (a < b → ∀ x ∈ Icc a p', (x - a) / (b - a) ∈ Icc (0 : ℝ) (1 / 2)) := by
  constructor <;> intro hlt x hx
  · rw [mem_Icc, le_div_iff_of_neg (sub_neg.2 hlt), div_le_iff_of_neg (sub_neg.2 hlt)]
    constructor <;> linarith [hba hlt, hx.1, hx.2]
  · rw [mem_Icc, le_div_iff₀ (sub_pos.2 hlt), div_le_iff₀ (sub_pos.2 hlt)]
    constructor <;> linarith [hab hlt, hx.1, hx.2]

/-- The plan `P` follows the model `M` at the vertex `v`, its outer segment `kA`, the middle one
`km` and the outer one `kB` of the other vertex; with `o` the middle one leaves `v`. -/
structure IsPairPlan {q : Fin S.numSegments → Prop} (L : Layout S) (v : Fin S.numVertices)
    (o : Bool) (kA km kB : Fin S.numSegments) (h : ℝ) (M : PairModel (Subtype q)) (a b : ℝ)
    (P : LevelPlan S) : Prop where
  height_eq : L.height (.inl v) = a
  ne : a ≠ b
  segmentAt_eq : ∀ e, S.segmentAt v e = bif (e == o) then kA else km
  crossing : ∀ m : L.Crossing a, m.1 = kB ∨ q m.1
  sign_arm : 0 < L.dir kA 1 * (bif o then M.armA.dir 1 else -M.armA.dir 1)
  sign_middle : 0 < L.dir km 1 * (bif o then b - a else a - b)
  sign_other : 0 < L.dir kB 1 * (bif o then -M.armB.dir 1 else M.armB.dir 1)
  plan_arm : P kA = M.armA.line a
  plan_middle : P km = middleLine M.armA M.armB a b
  plan_other : P kB = M.armB.line b
  plan_rest : ∀ i : Subtype q, P i.1 = otherLine h (M.others i)

namespace IsPairPlan

variable {q : Fin S.numSegments → Prop} {v : Fin S.numVertices} {o : Bool}
  {kA km kB : Fin S.numSegments} {h a b r : ℝ} {M : PairModel (Subtype q)} {P : LevelPlan S}
  (H : L.IsPairPlan v o kA km kB h M a b P) (hL : L.IsAdmissible) {x y : ℝ}
include H

/-- A segment at the vertex is the outer or the middle one. -/
theorem segmentAt_cases (e : Bool) : S.segmentAt v e = kA ∨ S.segmentAt v e = km := by
  rw [H.segmentAt_eq]
  cases e == o <;> simp

theorem isSloped : L.IsSloped (.inl v) := by
  intro k e hk
  rw [Shape.eventNode, Sum.elim_inl, S.node_eq_inl_iff] at hk
  subst hk
  rcases H.segmentAt_cases e with h' | h' <;> rw [h']
  exacts [left_ne_zero_of_mul H.sign_arm.ne', left_ne_zero_of_mul H.sign_middle.ne']

include hL

/-- The middle segment is below the vertex exactly when the other vertex is lower. -/
theorem middle_cases :
    (∀ j, (L.eventAt (.inl v)).below j = km → b < a) ∧
      ∀ j, (L.eventAt (.inl v)).above j = km → a < b := by
  have hk : S.node km (!o) = .inl v :=
    S.node_eq_inl_iff.2 (by rw [H.segmentAt_eq]; cases o <;> rfl)
  have hm := left_ne_zero_of_mul H.sign_middle.ne'
  constructor <;> intro j hj <;>
    [have e := (hL.mem_below_iff H.isSloped km).1 ⟨j, hj⟩;
     have e := (hL.mem_above_iff H.isSloped km).1 ⟨j, hj⟩] <;>
    first
    | (rw [L.highNode_eq_iff hm] at e
       have hs := H.sign_middle
       rcases e with ⟨hd, hn⟩ | ⟨hd, hn⟩ <;>
         have := hL.end_unique (hn.trans hk.symm) <;>
         cases o <;> simp at this <;> simp only [cond_true, cond_false] at hs <;> nlinarith)
    | (rw [L.lowNode_eq_iff hm] at e
       have hs := H.sign_middle
       rcases e with ⟨hd, hn⟩ | ⟨hd, hn⟩ <;>
         have := hL.end_unique (hn.trans hk.symm) <;>
         cases o <;> simp at this <;> simp only [cond_true, cond_false] at hs <;> nlinarith)

variable {p p' s t : ℝ} (T : M.IsTight s t h a b r) (hS : L.IsSlab (.inl v) p p')
  (hp : h - r ≤ p) (hp' : p' ≤ h + r) (hab : a < b → p' ≤ (a + b) / 2)
  (hba : b < a → (a + b) / 2 ≤ p)
include hS hab hba

include T hp hp'

/-- In a tight window the plan is fit for the slab of the vertex. -/
theorem isSlabPlan : L.IsSlabPlan (.inl v) P M.armA.centre p p' := by
  have ha := H.height_eq
  have hpa : p < a := ha ▸ hS.lt_height
  have hap : a < p' := ha ▸ hS.height_lt
  have hW : ∀ {x}, x ∈ Icc p p' → x ∈ Icc (h - r) (h + r) := fun hx =>
    ⟨hp.trans hx.1, hx.2.trans hp'⟩
  have hWb : ∀ {x}, x ∈ Icc p a → x ∈ Icc (h - r) (h + r) := fun hx =>
    hW ⟨hx.1, hx.2.trans hap.le⟩
  have hWa : ∀ {x}, x ∈ Icc a p' → x ∈ Icc (h - r) (h + r) := fun hx =>
    hW ⟨hpa.le.trans hx.1, hx.2⟩
  have hd : liftPoint M.gap (b - a) 1 ≠ 0 := by simpa using sub_ne_zero.2 H.ne.symm
  -- the lines
  have mid_fst : ∀ x y, (P km x y).1 = M.armA.centre + ((x - a) / (b - a)) • M.gap := fun x y => by
    rw [H.plan_middle, middleLine, linePoint, slope_liftPoint, smul_smul, ← div_eq_mul_inv]
  have mid_ne : ∀ x y, (y - a) / (b - a) ∈ Icc (0 : ℝ) 1 → (P km x y).2 ≠ 0 := fun x y hy => by
    rw [H.plan_middle]
    refine horizontalPart_ne_zero ?_ hd
    convert T.independent_middle _ hy using 3
    rw [smul_smul, ← div_eq_mul_inv]
    module
  have arm_ne : ∀ x, ∀ y ∈ Icc (h - r) (h + r), (P kA x y).2 ≠ 0 := fun x y hy => by
    rw [H.plan_arm]
    exact horizontalPart_ne_zero (T.independent_arm y hy).1 (right_ne_zero_of_mul T.sign_armA.ne')
  have other_ne : ∀ x, ∀ y ∈ Icc (h - r) (h + r), (P kB x y).2 ≠ 0 := fun x y hy => by
    rw [H.plan_other]
    exact horizontalPart_ne_zero (T.independent_arm y hy).2 (right_ne_zero_of_mul T.sign_armB.ne')
  have half : ∀ {z : ℝ}, z ∈ Icc (0 : ℝ) (1 / 2) → z ∈ Icc (0 : ℝ) 1 := fun hz =>
    ⟨hz.1, hz.2.trans (by norm_num)⟩
  -- which lines are legs and which pass
  obtain ⟨mb, ma⟩ := H.middle_cases hL
  obtain ⟨parB, parA⟩ := param_mem_half hab hba
  have legs : ∀ m, (∃ e, S.node m e = Shape.eventNode (.inl v)) → m = kA ∨ m = km := by
    rintro m ⟨e, he⟩
    rw [Shape.eventNode, Sum.elim_inl, S.node_eq_inl_iff] at he
    exact he ▸ H.segmentAt_cases e
  have rest : ∀ m : L.Crossing (L.height (.inl v)), m.1 = kB ∨ q m.1 := fun m =>
    H.crossing ⟨m.1, ha ▸ m.2⟩
  have centre : ∀ m, (∃ e, S.node m e = Shape.eventNode (.inl v)) →
      (P m a a).1 = M.armA.centre := fun m hm => by
    rcases legs m hm with rfl | rfl
    · rw [H.plan_arm]; simp [Arm.line, linePoint]
    · rw [mid_fst]; simp
  -- a passing line and a leg
  have apart : ∀ (k : L.Crossing (L.height (.inl v))) m x y, x ∈ Icc (h - r) (h + r) →
      y ∈ Icc (h - r) (h + r) → (m = kA ∨ m = km) →
      (m = km → (y - a) / (b - a) ∈ Icc (0 : ℝ) (1 / 2)) →
      (P k.1 x x).1 ≠ (P m y x).1 := by
    intro k m x y hx hy hm hpar
    rcases rest k with hk | hk <;> rcases hm with rfl | rfl
    · rw [hk, H.plan_other, H.plan_arm]
      exact fun e => T.arms_ne x hx y hy e.symm
    · rw [hk, H.plan_other, mid_fst]
      exact T.armB_ne_middle x hx _ (hpar rfl)
    · rw [H.plan_rest ⟨_, hk⟩, H.plan_arm]
      exact (T.others_ne_arm x hx y hy ⟨_, hk⟩).1
    · rw [H.plan_rest ⟨_, hk⟩, mid_fst]
      exact T.others_ne_middle x hx ⟨_, hk⟩ _ (half (hpar rfl))
  -- two legs
  have two : ∀ {m m'} y x, m ≠ m' → (m = kA ∨ m = km) → (m' = kA ∨ m' = km) → y ≠ a →
      (P m y x).1 ≠ (P m' y x).1 := by
    intro m m' y x hne hm hm' hy e
    suffices (P kA y x).1 = (P km y x).1 by
      rw [H.plan_arm, mid_fst] at this
      simp only [Arm.line, linePoint, add_right_inj, div_eq_mul_inv, ← smul_smul] at this
      exact T.slope_armA_ne (by
        rw [smul_right_injective (ℝ × ℝ) (sub_ne_zero.2 hy) this,
          smul_inv_smul₀ (sub_ne_zero.2 H.ne.symm)])
    rcases hm with rfl | rfl <;> rcases hm' with rfl | rfl
    exacts [absurd rfl hne, e, e.symm, absurd rfl hne]
  exact
    { isLevel_others := fun x hx => by
        refine ⟨fun k k' e => ?_, fun k => ?_⟩
        · rcases rest k with hk | hk <;> rcases rest k' with hk' | hk'
          · exact Subtype.ext (hk.trans hk'.symm)
          · simp only [hk, H.plan_other, H.plan_rest ⟨_, hk'⟩] at e
            exact absurd e.symm (T.others_ne_arm x (hW hx) x (hW hx) ⟨_, hk'⟩).2
          · simp only [hk', H.plan_other, H.plan_rest ⟨_, hk⟩] at e
            exact absurd e (T.others_ne_arm x (hW hx) x (hW hx) ⟨_, hk⟩).2
          · simp only [H.plan_rest ⟨_, hk⟩, H.plan_rest ⟨_, hk'⟩] at e
            exact Subtype.ext (Subtype.mk.inj ((T.isLevel_others x (hW hx)).1
              (a₁ := ⟨_, hk⟩) (a₂ := ⟨_, hk'⟩) e))
        · rcases rest k with hk | hk
          · simp only [hk]
            exact other_ne x x (hW hx)
          · simp only [H.plan_rest ⟨_, hk⟩]
            exact (T.isLevel_others x (hW hx)).2 ⟨_, hk⟩
      ne_centre := fun k => by
        have ha' := hW (x := a) ⟨hpa.le, hap.le⟩
        have := apart k kA a a ha' ha' (.inl rfl) fun _ => by simp
        rw [show P k.1 (L.height (.inl v)) (L.height (.inl v)) = P k.1 a a from
          congrArg (fun z => P k.1 z z) ha]
        rwa [H.plan_arm, show (M.armA.line a a a).1 = M.armA.centre by
          simp [Arm.line, linePoint]] at this
      below_centre := fun j => by rw [ha]; exact centre _ (L.exists_end_below _ j)
      above_centre := fun j => by rw [ha]; exact centre _ (L.exists_end_above _ j)
      below_ne := fun k j x hx y hy => by
        rw [ha] at hx hy
        exact apart k _ x y (hWb hx) (hWb hy) (legs _ (L.exists_end_below _ j))
          fun e => parB (mb j e) y hy
      above_ne := fun k j x hx y hy => by
        rw [ha] at hx hy
        exact apart k _ x y (hWa hx) (hWa hy) (legs _ (L.exists_end_above _ j))
          fun e => parA (ma j e) y hy
      isLevel_below := fun y hy x hx => by
        rw [ha] at hx hy
        refine ⟨fun i j e => by_contra fun hne => two y x ((hL.below_injective _).ne hne)
          (legs _ (L.exists_end_below _ i)) (legs _ (L.exists_end_below _ j)) hy.2.ne e,
          fun j => ?_⟩
        rcases legs _ (L.exists_end_below _ j) with e | e
        · simp only [e]; exact arm_ne y x (hWb hx)
        · simp only [e]; exact mid_ne y x (half (parB (mb j e) x hx))
      isLevel_above := fun y hy x hx => by
        rw [ha] at hx hy
        refine ⟨fun i j e => by_contra fun hne => two y x ((hL.above_injective _).ne hne)
          (legs _ (L.exists_end_above _ i)) (legs _ (L.exists_end_above _ j)) hy.1.ne' e,
          fun j => ?_⟩
        rcases legs _ (L.exists_end_above _ j) with e | e
        · simp only [e]; exact arm_ne y x (hWa hx)
        · simp only [e]; exact mid_ne y x (half (parA (ma j e) x hx))
      shaped := fun δ hδ _ _ => by
        have hne : kA ≠ km := by
          intro e
          have h₁ := H.segmentAt_eq o
          have h₂ := H.segmentAt_eq (!o)
          simp only [beq_self_eq_true, cond_true] at h₁
          rw [show ((!o) == o) = false by cases o <;> rfl, cond_false, ← e, ← h₁] at h₂
          have n₁ := S.node_segmentAt v o
          have n₂ := S.node_segmentAt v (!o)
          rw [h₂] at n₂
          have := hL.end_unique (n₁.trans n₂.symm)
          simp at this
        let D : Fin S.numSegments → Point := fun k =>
          if k = kA then bif o then M.armA.dir else -M.armA.dir
          else bif o then liftPoint M.gap (b - a) else -liftPoint M.gap (b - a)
        have DA : D kA = (bif o then M.armA.dir else -M.armA.dir) := by simp [D]
        have Dm : D km = (bif o then liftPoint M.gap (b - a) else -liftPoint M.gap (b - a)) := by
          simp [D, hne.symm]
        refine isShaped_of_directions (D := D) (f := M.armA.frame) hδ (fun α hα => ?_) (fun e => ?_)
          (fun j => ?_) fun j => ?_
        · rw [H.segmentAt_eq, H.segmentAt_eq]
          cases o
          · rw [show ((true == false) = false) from rfl, show ((false == false) = true) from rfl]
            simp only [cond_false, cond_true, DA, Dm]
            have h' := LinearIndependent.pair_iff.1
              (T.turn_armA (1 - α) ⟨by linarith [hα.2], by linarith [hα.1]⟩)
            refine LinearIndependent.pair_iff.2 fun x y e => ?_
            obtain ⟨hx, hy⟩ := h' (-x) y (by rw [← e]; module)
            exact ⟨neg_eq_zero.1 hx, hy⟩
          · rw [show ((true == true) = true) from rfl, show ((false == true) = false) from rfl]
            simp only [cond_false, cond_true, DA, Dm]
            exact T.turn_armA α hα
        · have hs := H.sign_middle
          have hs' := H.sign_arm
          rw [H.segmentAt_eq]
          cases e == o <;> simp only [cond_false, cond_true, DA, Dm] <;> cases o <;>
            simp only [cond_false, cond_true, PiLp.neg_apply, liftPoint_apply_one] at hs hs' ⊢ <;>
            linarith
        · rcases legs _ (L.exists_end_below _ j) with e | e <;>
            (simp only [planCluster, Cluster.below, ha, e, DA, Dm, H.plan_arm, H.plan_middle,
                middleLine, Arm.line, linePoint]
             cases o <;> simp [slope_neg, horizontalPart_neg])
        · rcases legs _ (L.exists_end_above _ j) with e | e <;>
            (simp only [planCluster, Cluster.above, ha, e, DA, Dm, H.plan_arm, H.plan_middle,
                middleLine, Arm.line, linePoint]
             cases o <;> simp [slope_neg, horizontalPart_neg]) }

omit hba hab hp hp' hS T hL in
/-- At a flat model the three segments run in `x` along the strand and are framed as in a
drawing. -/
theorem flat_line {c δ σ ρ : ℝ} {o' : Level (Subtype q)}
    (hM : M = flatModel (c, 0) (δ, 0) σ ρ o') (e : Bool) :
    ∃ z, 0 < L.dir (S.segmentAt v e) 1 * z ∧ ∀ y x,
      (P (S.segmentAt v e) y x).1.1 = c + (y - a) * ((bif o then δ else -δ) / z) ∧
      (P (S.segmentAt v e) y x).2.1 = -((bif o then δ else -δ) / z) := by
  subst hM
  have hs := H.sign_arm
  have hm := H.sign_middle
  rw [H.segmentAt_eq]
  cases e == o
  · refine ⟨_, hm, fun y x => ?_⟩
    simp only [cond_false, H.plan_middle]
    cases o <;> simp [middleLine, flatModel, linePoint_vertical, inv_mul_eq_div,
      neg_div, ← div_neg]
  · refine ⟨_, hs, fun y x => ?_⟩
    simp only [cond_true, H.plan_arm]
    cases o <;> simp [Arm.line, flatModel, linePoint_vertical, inv_mul_eq_div, neg_div, ← div_neg]

omit hba hab hp hp' hS T hL in
/-- At a flat model a leg is on its side of the vertex in the course of the strand. -/
theorem flat_mono {c δ σ ρ : ℝ} {o' : Level (Subtype q)}
    (hM : M = flatModel (c, 0) (δ, 0) σ ρ o') (hδ : 0 < bif o then δ else -δ) (e : Bool) (y x : ℝ) :
      ((y - a) * L.dir (S.segmentAt v e) 1 < 0 → (P (S.segmentAt v e) y x).1.1 < c) ∧
      (0 < (y - a) * L.dir (S.segmentAt v e) 1 → c < (P (S.segmentAt v e) y x).1.1) := by
  obtain ⟨z, hz, hP⟩ := H.flat_line hM e
  rw [(hP y x).1]
  have hd : 0 < (bif o then δ else -δ) / z / L.dir (S.segmentAt v e) 1 := by
    rw [div_div, mul_comm z]
    exact div_pos hδ hz
  have key : (y - a) * ((bif o then δ else -δ) / z) = (y - a) * L.dir (S.segmentAt v e) 1 *
      ((bif o then δ else -δ) / z / L.dir (S.segmentAt v e) 1) := by
    have : L.dir (S.segmentAt v e) 1 ≠ 0 := left_ne_zero_of_mul hz.ne'
    field_simp
  rw [key]
  exact ⟨fun hy => by linarith [mul_neg_of_neg_of_pos hy hd],
    fun hy => by linarith [mul_pos hy hd]⟩

omit hba hab hp hp' hS T hL in
/-- At a flat model the legs below are in order. -/
theorem below_strictMono {c δ σ ρ : ℝ} {o' : Level (Subtype q)}
    (hM : M = flatModel (c, 0) (δ, 0) σ ρ o') (hδ : 0 < bif o then δ else -δ) {y : ℝ} (hy : y < a)
    (x : ℝ) : StrictMono fun j => (P ((L.eventAt (.inl v)).below j) y x).1.1 := by
  by_cases p₀ : 0 < L.dir (S.segmentAt v true) 1 <;>
    by_cases p₁ : 0 < L.dir (S.segmentAt v false) 1 <;>
    (first
      | rw [L.eventAt_pass_up p₀ p₁] | rw [L.eventAt_maximum p₀ p₁]
      | rw [L.eventAt_minimum p₀ p₁] | rw [L.eventAt_pass_down p₀ p₁]) <;>
    rintro ⟨_ | _ | _, hi⟩ ⟨_ | _ | _, hj⟩ hij <;>
    first
    | (simp only [Fin.lt_def] at hij; omega)
    | (simp only [Event.src, List.length] at hi hj; omega)
    | (have n₁ : L.dir (S.segmentAt v false) 1 < 0 :=
        (H.isSloped _ false (S.node_segmentAt v false)).lt_of_le (not_lt.1 p₁)
       simpa using ((H.flat_mono hM hδ true y x).1 (mul_neg_of_neg_of_pos (sub_neg.2 hy) p₀)).trans
        ((H.flat_mono hM hδ false y x).2 (mul_pos_of_neg_of_neg (sub_neg.2 hy) n₁)))

omit hba hab hp hp' hS T hL in
/-- At a flat model the legs above are in order. -/
theorem above_strictMono {c δ σ ρ : ℝ} {o' : Level (Subtype q)}
    (hM : M = flatModel (c, 0) (δ, 0) σ ρ o') (hδ : 0 < bif o then δ else -δ) {y : ℝ} (hy : a < y)
    (x : ℝ) : StrictMono fun j => (P ((L.eventAt (.inl v)).above j) y x).1.1 := by
  by_cases p₀ : 0 < L.dir (S.segmentAt v true) 1 <;>
    by_cases p₁ : 0 < L.dir (S.segmentAt v false) 1 <;>
    (first
      | rw [L.eventAt_pass_up p₀ p₁] | rw [L.eventAt_maximum p₀ p₁]
      | rw [L.eventAt_minimum p₀ p₁] | rw [L.eventAt_pass_down p₀ p₁]) <;>
    rintro ⟨_ | _ | _, hi⟩ ⟨_ | _ | _, hj⟩ hij <;>
    first
    | (simp only [Fin.lt_def] at hij; omega)
    | (simp only [Event.tgt, List.length] at hi hj; omega)
    | (have n₀ : L.dir (S.segmentAt v true) 1 < 0 :=
        (H.isSloped _ true (S.node_segmentAt v true)).lt_of_le (not_lt.1 p₀)
       simpa using ((H.flat_mono hM hδ true y x).1 (mul_neg_of_pos_of_neg (sub_pos.2 hy) n₀)).trans
        ((H.flat_mono hM hδ false y x).2 (mul_pos (sub_pos.2 hy) p₁)))

omit hba hab hp hp' hS T hL in
/-- At a flat model the outer segment of the other vertex is framed as in a drawing. -/
theorem other_left {c δ σ ρ : ℝ} {o' : Level (Subtype q)}
    (hM : M = flatModel (c, 0) (δ, 0) σ ρ o') (hδ : 0 < bif o then δ else -δ) (y x : ℝ) :
    bif (L.segmentEnd kB).2 then (P kB y x).2.1 < 0 else 0 < (P kB y x).2.1 := by
  have hs := H.sign_other
  rw [hM] at hs
  have := left_of_course hs hδ
  have e : (P kB y x).2.1 = -((bif o then δ else -δ) /
      (bif o then -(flatModel (c, 0) (δ, 0) σ ρ o').armB.dir 1
        else (flatModel (c, 0) (δ, 0) σ ρ o').armB.dir 1)) := by
    rw [H.plan_other, hM]
    cases o <;>
      simp [Arm.line, flatModel, linePoint_vertical, inv_mul_eq_div, neg_div, div_neg]
  rw [e]
  exact this

/-- At a flat model the plan is in the position of a drawing. -/
theorem isDrawnPlan {c δ σ ρ : ℝ} {o' : Level (Subtype q)}
    (hM : M = flatModel (c, 0) (δ, 0) σ ρ o') (hδ : 0 < bif o then δ else -δ)
    (hσ : 4 * r < |σ|) (hρ : 4 * r < |ρ|) (hb : b ∈ Icc (h - r) (h + r))
    (hinj : Function.Injective fun i => (o' i).1.1)
    (hfar : ∀ i, |δ| < |(o' i).1.1 - c| ∧ |δ| < |(o' i).1.1 - (c + δ)|)
    (hleft : ∀ i : Subtype q, (o' i).2 = drawnFrame (L.segmentEnd i.1)) :
    L.IsDrawnPlan (.inl v) P (c, 0) p p' := by
  have ha := H.height_eq
  have hSP := H.isSlabPlan hL T hS hp hp' hab hba
  rw [show M.armA.centre = (c, 0) by rw [hM]; rfl] at hSP
  have hpa : p < a := ha ▸ hS.lt_height
  have hap : a < p' := ha ▸ hS.height_lt
  have hW : ∀ {x}, x ∈ Icc p p' → x ∈ Icc (h - r) (h + r) := fun hx =>
    ⟨hp.trans hx.1, hx.2.trans hp'⟩
  have haW := hW (x := a) ⟨hpa.le, hap.le⟩
  have hδ0 : δ ≠ 0 := fun e => by cases o <;> simp [e] at hδ
  have ratio : ∀ {x z : ℝ}, x ∈ Icc (h - r) (h + r) → ∀ {y : ℝ}, y ∈ Icc (h - r) (h + r) →
      4 * r < |z| → |(y - x) / z| < 1 / 2 := fun {x z} hx {y} hy hz => by
    have h0 : |y - x| ≤ 2 * r := abs_le.2 ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩
    rw [abs_div, div_lt_iff₀ (by linarith [hx.1, hx.2])]
    linarith
  -- the places in `x`
  have rest_x : ∀ (i : Subtype q) y x, (P i.1 y x).1.1 = (o' i).1.1 ∧ (P i.1 y x).2 = (o' i).2 :=
    fun i y x => by rw [H.plan_rest i, hM]; simp [flatModel, otherLine]
  have other_x : ∀ y ∈ Icc (h - r) (h + r), ∀ x, ∃ l ∈ Ioo (1 / 2 : ℝ) (3 / 2),
      (P kB y x).1.1 = c + δ * l := fun y hy x => by
    have := abs_lt.1 (ratio hb hy hρ)
    refine ⟨1 - (y - b) / ρ, ⟨by linarith, by linarith⟩, ?_⟩
    rw [H.plan_other, hM]
    simp [Arm.line, flatModel, linePoint_vertical]
    ring
  obtain ⟨parB, parA⟩ := param_mem_half hab hba
  obtain ⟨mb, ma⟩ := H.middle_cases hL
  have legs : ∀ m, (∃ e, S.node m e = Shape.eventNode (.inl v)) → ∃ e, S.segmentAt v e = m := by
    rintro m ⟨e, he⟩
    rw [Shape.eventNode, Sum.elim_inl, S.node_eq_inl_iff] at he
    exact ⟨e, he⟩
  have leg_x : ∀ m, (∃ e, S.node m e = Shape.eventNode (.inl v)) → ∀ y ∈ Icc (h - r) (h + r),
      (m = km → (y - a) / (b - a) ∈ Icc (0 : ℝ) (1 / 2)) → ∀ x, ∃ l ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
        (P m y x).1.1 = c + δ * l := fun m hm y hy hpar x => by
    obtain ⟨e, rfl⟩ := legs m hm
    rcases H.segmentAt_cases e with em | em <;> rw [em] at hpar ⊢
    · have := abs_lt.1 (ratio haW hy hσ)
      refine ⟨(y - a) / σ, ⟨by linarith, by linarith⟩, ?_⟩
      rw [H.plan_arm, hM]
      simp [Arm.line, flatModel, linePoint_vertical]
      ring
    · refine ⟨(y - a) / (b - a), ⟨by linarith [(hpar rfl).1], (hpar rfl).2⟩, ?_⟩
      rw [H.plan_middle, hM]
      simp [middleLine, flatModel, linePoint_vertical]
      ring
  -- the others are outside
  have side : ∀ i, ∀ l ∈ Icc (-1 : ℝ) 2, ((o' i).1.1 < c ∧ (o' i).1.1 < c + δ * l) ∨
      (c < (o' i).1.1 ∧ c + δ * l < (o' i).1.1) := fun i l hl =>
    outside_of_far hδ0 (hfar i).1 (hfar i).2 hl
  have Icc_l : ∀ {l : ℝ}, l ∈ Icc (-(1 / 2) : ℝ) (1 / 2) ∨ l ∈ Ioo (1 / 2 : ℝ) (3 / 2) →
      l ∈ Icc (-1 : ℝ) 2 := by
    rintro l (hl | hl) <;> constructor <;> linarith [hl.1, hl.2]
  have rest : ∀ m : L.Crossing (L.height (.inl v)), m.1 = kB ∨ q m.1 := fun m =>
    H.crossing ⟨m.1, ha ▸ m.2⟩
  have atv : ∀ k, P k (L.height (.inl v)) (L.height (.inl v)) = P k a a := fun k =>
    congrArg (fun z => P k z z) ha
  -- a passing line and a leg
  have cross : ∀ (k : L.Crossing (L.height (.inl v))) m y x, x ∈ Icc (h - r) (h + r) →
      y ∈ Icc (h - r) (h + r) → (∃ e, S.node m e = Shape.eventNode (.inl v)) →
      (m = km → (y - a) / (b - a) ∈ Icc (0 : ℝ) (1 / 2)) →
      ((P k.1 a a).1.1 < c ∧ (P k.1 x x).1.1 < (P m y x).1.1) ∨
        (c < (P k.1 a a).1.1 ∧ (P m y x).1.1 < (P k.1 x x).1.1) := by
    intro k m y x hx hy hm hpar
    obtain ⟨l, hl, el⟩ := leg_x m hm y hy hpar x
    rcases rest k with hk | hk
    · obtain ⟨l₀, hl₀, e₀⟩ := other_x a haW a
      obtain ⟨l₁, hl₁, e₁⟩ := other_x x hx x
      rw [el, hk, e₀, e₁]
      rcases hδ0.lt_or_gt with hd | hd
      · exact .inl ⟨by nlinarith [hl₀.1], by nlinarith [hl.2, hl₁.1]⟩
      · exact .inr ⟨by nlinarith [hl₀.1], by nlinarith [hl.2, hl₁.1]⟩
    · rw [el, (rest_x ⟨_, hk⟩ a a).1, (rest_x ⟨_, hk⟩ x x).1]
      exact side ⟨_, hk⟩ l (Icc_l (.inl hl))
  -- two passing lines
  have order : ∀ k k' : L.Crossing (L.height (.inl v)), k ≠ k' → ∀ x ∈ Icc (h - r) (h + r),
      ((P k.1 a a).1.1 < (P k'.1 a a).1.1 ∧ (P k.1 x x).1.1 < (P k'.1 x x).1.1) ∨
        ((P k'.1 a a).1.1 < (P k.1 a a).1.1 ∧ (P k'.1 x x).1.1 < (P k.1 x x).1.1) := by
    intro k k' hne x hx
    obtain ⟨l, hl, el⟩ := other_x a haW a
    obtain ⟨l', hl', el'⟩ := other_x x hx x
    rcases rest k with hk | hk <;> rcases rest k' with hk' | hk'
    · exact absurd (Subtype.ext (hk.trans hk'.symm)) hne
    · rw [hk, el, el', (rest_x ⟨_, hk'⟩ a a).1, (rest_x ⟨_, hk'⟩ x x).1]
      rcases side ⟨_, hk'⟩ l (Icc_l (.inr hl)) with h' | h' <;>
        rcases side ⟨_, hk'⟩ l' (Icc_l (.inr hl')) with h'' | h''
      exacts [.inr ⟨h'.2, h''.2⟩, absurd h'.1 h''.1.not_gt, absurd h'.1 h''.1.not_gt,
        .inl ⟨h'.2, h''.2⟩]
    · rw [hk', el, el', (rest_x ⟨_, hk⟩ a a).1, (rest_x ⟨_, hk⟩ x x).1]
      rcases side ⟨_, hk⟩ l (Icc_l (.inr hl)) with h' | h' <;>
        rcases side ⟨_, hk⟩ l' (Icc_l (.inr hl')) with h'' | h''
      exacts [.inl ⟨h'.2, h''.2⟩, absurd h'.1 h''.1.not_gt, absurd h'.1 h''.1.not_gt,
        .inr ⟨h'.2, h''.2⟩]
    · rw [(rest_x ⟨_, hk⟩ a a).1, (rest_x ⟨_, hk'⟩ a a).1, (rest_x ⟨_, hk⟩ x x).1,
        (rest_x ⟨_, hk'⟩ x x).1, and_self_iff, and_self_iff]
      exact lt_or_gt_of_ne fun e =>
        hne (Subtype.ext (Subtype.mk.inj (hinj (a₁ := ⟨_, hk⟩) (a₂ := ⟨_, hk'⟩) e)))
  -- the framings
  have framed : ∀ m, (∃ e, S.node m e = Shape.eventNode (.inl v)) → ∀ y x,
      bif (L.segmentEnd m).2 then (P m y x).2.1 < 0 else 0 < (P m y x).2.1 := fun m hm y x => by
    obtain ⟨e, rfl⟩ := legs m hm
    obtain ⟨z, hz, hP⟩ := H.flat_line hM e
    rw [(hP y x).2]
    exact left_of_course hz hδ
  exact
    { toIsSlabPlan := hSP
      others_x := fun k k' e => by
        by_contra hne
        simp only [atv] at e
        rcases order k k' hne a haW with h' | h'
        exacts [h'.1.ne e, h'.1.ne' e]
      others_lt := fun k k' hlt x hx => by
        simp only [atv] at hlt
        rcases order k k' (fun e => by simp [e] at hlt) x (hW hx) with h' | h'
        exacts [h'.2, absurd h'.1 hlt.not_gt]
      centre_x := fun k => by
        simp only [atv]
        rcases rest k with hk | hk
        · obtain ⟨l, hl, el⟩ := other_x a haW a
          rw [hk, el]
          simp [hδ0, (by linarith [hl.1] : l ≠ 0)]
        · rw [(rest_x ⟨_, hk⟩ a a).1]
          rcases side ⟨_, hk⟩ 0 ⟨by norm_num, by norm_num⟩ with h' | h'
          exacts [h'.1.ne, h'.1.ne']
      below_side := fun k j x hx y hy => by
        simp only [ha] at hx hy ⊢
        rcases cross k _ y x (hW ⟨hx.1, hx.2.trans hap.le⟩) (hW ⟨hy.1, hy.2.trans hap.le⟩)
          (L.exists_end_below _ j) (fun e => parB (mb j e) y hy) with h' | h'
        exacts [⟨fun _ => h'.2, fun h'' => absurd h'' h'.1.not_gt⟩,
          ⟨fun h'' => absurd h'' h'.1.not_gt, fun _ => h'.2⟩]
      above_side := fun k j x hx y hy => by
        simp only [ha] at hx hy ⊢
        rcases cross k _ y x (hW ⟨hpa.le.trans hx.1, hx.2⟩) (hW ⟨hpa.le.trans hy.1, hy.2⟩)
          (L.exists_end_above _ j) (fun e => parA (ma j e) y hy) with h' | h'
        exacts [⟨fun _ => h'.2, fun h'' => absurd h'' h'.1.not_gt⟩,
          ⟨fun h'' => absurd h'' h'.1.not_gt, fun _ => h'.2⟩]
      below_mono := fun y hy x _ => H.below_strictMono hM hδ (ha ▸ hy.2) x
      above_mono := fun y hy x _ => H.above_strictMono hM hδ (ha ▸ hy.1) x
      others_left := fun x hx k => by
        show bif (L.segmentEnd k.1).2 then (P k.1 x x).2.1 < 0 else 0 < (P k.1 x x).2.1
        rcases rest k with hk | hk
        · rw [hk]
          exact H.other_left hM hδ x x
        · rw [(rest_x ⟨_, hk⟩ x x).2, hleft ⟨_, hk⟩]
          cases hb' : (L.segmentEnd k.1).2 <;> simp [drawnFrame, hb']
      below_left := fun y _ x _ j => by
        rw [← hL.segmentEnd_below _ j]
        exact framed _ (L.exists_end_below _ j) y x
      above_left := fun y _ x _ j => by
        rw [← hL.segmentEnd_above _ j]
        exact framed _ (L.exists_end_above _ j) y x }

end IsPairPlan

end Layout

end Canon.Skein.RibbonLevel

end
