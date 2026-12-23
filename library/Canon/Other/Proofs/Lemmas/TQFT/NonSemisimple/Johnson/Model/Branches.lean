import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.BranchSlices
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Graph
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The model graph as branches over the height

Cut at their highest and lowest points, the pieces of the model graph are functions of the height:
the legs of the holes, the two sides of each arc through a point and the two arms of each circle.

## Main definitions

* `Canon.JohnsonModel.Strand`, `Canon.JohnsonModel.branch`: the branches.

## Main results

* `Canon.JohnsonModel.isBranched`: the picture of the graph is made of them.
-/

noncomputable section

open Real Set
open scoped Manifold ContDiff

namespace Canon.JohnsonModel

universe u v

open StandardSurface (holeAbscissa)
open Skein (RibbonPicture IsBranched Branch)

/-! ### The two sides of an arch -/

/-- The parameter of an arch at a height, before the top for `false` and after it for `true`. -/
def sideParam (H : ℝ) (s : Bool) (y : ℝ) : ℝ := bif s then √(H - y) else -√(H - y)

/-- A side of the arch over two legs, by the height. -/
def archSide (f f' : ℝ → EuclideanSpace ℝ (Fin 3)) (w H : ℝ) (s : Bool) (y : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 - changeover w (sideParam H s y)) • f y + changeover w (sideParam H s y) • f' y

lemma sideParam_sq {H y : ℝ} (hy : y ≤ H) (s : Bool) : sideParam H s y ^ 2 = H - y := by
  cases s <;> simp [sideParam, Real.sq_sqrt (sub_nonneg.2 hy)]

lemma continuous_sideParam (H : ℝ) (s : Bool) : Continuous (sideParam H s) := by
  cases s <;> unfold sideParam <;> simp <;> fun_prop

lemma continuous_changeover_sideParam (w H : ℝ) (s : Bool) :
    Continuous fun y => changeover w (sideParam H s y) :=
  smoothTransition.continuous.comp
    (continuous_const.add ((continuous_sideParam H s).div_const _))

variable {f f' : ℝ → EuclideanSpace ℝ (Fin 3)} {w H a b t y : ℝ} {s : Bool}

lemma archSide_apply_one (h1 : ∀ h, f h 1 = h) (h1' : ∀ h, f' h 1 = h) :
    archSide f f' w H s y 1 = y := by
  simp [archSide, h1, h1']
  ring

lemma deriv_arch_apply_one (hf : ContDiff ℝ ∞ f) (hf' : ContDiff ℝ ∞ f') (h1 : ∀ h, f h 1 = h)
    (h1' : ∀ h, f' h 1 = h) :
    deriv (arch f f' w H a b) t 1 =
      -2 * archParam H a b t * (√(H - a) + √(H - b)) := by
  have hp : HasDerivAt (archParam H a b) (√(H - a) + √(H - b)) t := by
    refine ((((hasDerivAt_id t).sub_const 1).mul_const (√(H - a))).add
      ((hasDerivAt_id t).mul_const (√(H - b)))).congr_deriv ?_
    ring
  have hh : HasDerivAt (archHeight H a b) (-2 * archParam H a b t * (√(H - a) + √(H - b))) t := by
    refine ((hp.pow 2).const_sub H).congr_deriv ?_
    ring
  have h := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
    (((contDiff_arch (w := w) (H := H) (a := a) (b := b) hf hf').differentiable (by simp)
      t).hasDerivAt)
  exact h.unique (hh.congr_of_eventuallyEq (.of_forall fun u => arch_apply_one h1 h1'))

/-- Every height of a side is passed once, with the parameter of that side. -/
lemma exists_arch_eq_archSide (hb : b < H)
    (hy : y ∈ Icc (bif s then b else a) H) :
    ∃ t ∈ Icc (0 : ℝ) 1, archParam H a b t = sideParam H s y ∧
      arch f f' w H a b t = archSide f f' w H s y := by
  have hB : 0 < √(H - b) := Real.sqrt_pos.2 (sub_pos.2 hb)
  have hA := Real.sqrt_nonneg (H - a)
  have hS : -√(H - a) ≤ sideParam H s y ∧ sideParam H s y ≤ √(H - b) := by
    cases s
    · exact ⟨neg_le_neg (Real.sqrt_le_sqrt (by linarith [(show a ≤ y from hy.1)])),
        (neg_nonpos.2 (Real.sqrt_nonneg _)).trans hB.le⟩
    · exact ⟨(neg_nonpos.2 hA).trans (Real.sqrt_nonneg _),
        Real.sqrt_le_sqrt (by linarith [(show b ≤ y from hy.1)])⟩
  set t := (sideParam H s y + √(H - a)) / (√(H - a) + √(H - b))
  have hp : archParam H a b t = sideParam H s y := by
    simp only [archParam, t]
    field_simp
    ring
  refine ⟨t, ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩,
    hp, ?_⟩
  simp only [arch, archSide, archHeight, hp, sideParam_sq hy.2, sub_sub_cancel]

/-- An arch is on one of its sides all the time. -/
lemma exists_archSide_eq_arch (ha : a ≤ H) (hb : b < H) (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ s y, y ∈ Icc (bif s then b else a) H ∧ archSide f f' w H s y = arch f f' w H a b t := by
  have h0 := (strictMono_archParam (a := a) hb).monotone ht.1
  have h1 := (strictMono_archParam (a := a) hb).monotone ht.2
  rw [archParam_zero] at h0
  rw [archParam_one] at h1
  set p := archParam H a b t with hp
  obtain ⟨s, hs, hlo⟩ : ∃ s, sideParam H s (H - p ^ 2) = p ∧ (bif s then b else a) ≤ H - p ^ 2 := by
    rcases le_total 0 p with h | h
    · refine ⟨true, by simp [sideParam, Real.sqrt_sq h], ?_⟩
      have := (Real.le_sqrt h (sub_nonneg.2 hb.le)).1 h1
      simp only [cond_true]
      linarith
    · refine ⟨false, by simp [sideParam, Real.sqrt_sq_eq_abs, abs_of_nonpos h], ?_⟩
      have := (Real.le_sqrt (neg_nonneg.2 h) (sub_nonneg.2 ha)).1 (by linarith)
      simp only [cond_false]
      nlinarith
  refine ⟨s, H - p ^ 2, ⟨hlo, by nlinarith⟩, ?_⟩
  simp only [arch, archSide, archHeight, ← hp, hs]

/-! ### The branches -/

/-- The branches of the model graph: legs of holes, sides of the arcs through the points, and arms
of the circles. -/
inductive Strand (l : Layout)
  /-- The leg on the side `s` of hole `i`, in the spine or its mirror. -/
  | leg (i : Fin l.genus) (s m : Bool)
  /-- The rising or the falling side of the arc through point `j`. -/
  | point (j : Fin l.points) (m : Bool)
  /-- The left or the right arm of the circle of hole `i`. -/
  | arm (i : Fin l.genus) (b : Bool)
  deriving DecidableEq, Fintype

namespace Layout

variable (l : Layout)

/-- The height at which the branch along a leg ends. -/
def endHeight (i : ℕ) (m : Bool) : ℝ := if i = l.pair then l.upperBottom m else loopTop i m

/-- The abscissa of the branch along a leg, in the coordinates of the spine. -/
def legAbscissa (i : ℕ) (s m : Bool) (y : ℝ) : ℝ :=
  if i = l.pair then l.leg i s y
  else (1 - changeover (1 / 10) (sideParam (loopTop i m) s y)) * l.leg i false y +
    changeover (1 / 10) (sideParam (loopTop i m) s y) * l.leg i true y

/-- The point at a height of a side of the arc through a point. -/
def pointSide (j : ℕ) (m : Bool) : ℝ → EuclideanSpace ℝ (Fin 3) :=
  archSide (fun h => !₂[l.pointLeg j h, h, lift h])
    (fun h => !₂[2 * l.centre - l.pointLeg j h, h, depth])
    (1 / (4 * ((l.points : ℝ) + 1))) (l.pointTop j) m

/-- Twenty times the height over the middle of a circle. -/
def armLevel (i : ℕ) (y : ℝ) : ℝ := 20 * (y - holeAbscissa i - 3 / 4)

/-- The cosine on an arm of a circle at a level. -/
def armCos (b : Bool) (σ : ℝ) : ℝ := (σ + (bif b then 1 else -1) * √(2 - σ ^ 2)) / 2

/-- The point at a height of an arm of a circle. -/
def armPoint (i : ℕ) (b : Bool) (y : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(l.centre - 1 / 2) * (1 + spread l (armCos b (armLevel i y))), y,
    1 + 4 * (armLevel i y - armCos b (armLevel i y))]

end Layout

variable {l : Layout} {κ : Type u}

/-- Off the pair the arcs of a hole start at the height of its branches. -/
lemma arcStart_eq {i : ℕ} (hne : i ≠ l.pair) (m : Bool) :
    (if i < l.pair then Layout.lowerTop m else l.upperTop m) = l.startHeight i m := by
  rcases lt_or_gt_of_ne hne with h | h <;>
    simp [Layout.startHeight, h, h.le, h.not_gt, h.not_ge]

lemma startHeight_lt_loopTop (i : ℕ) (m : Bool) : l.startHeight i m < Layout.loopTop i m := by
  unfold Layout.startHeight
  split_ifs with h
  · linarith [(Layout.lowerTop_mem m).2, (Layout.loopTop_mem i m).1,
      Layout.three_le_holeAbscissa i]
  · linarith [(l.upperTop_mem m).2, (Layout.loopTop_mem i m).1,
      Layout.holeAbscissa_add_three_le (not_le.1 h)]

/-- The branch along a strand. -/
def branch (C : Colouring l κ) : Strand l → Branch κ
  | .leg i s m => ⟨bif m then (C.legEnd i s).flip else C.legEnd i s, l.startHeight i m,
      l.endHeight i m, fun y => place l m (l.legAbscissa i s m y) y⟩
  | .point j m => ⟨bif m then (C.point j).flip else C.point j, Layout.lowerTop m, l.pointTop j,
      l.pointSide j m⟩
  | .arm i b => ⟨(C.circle i, !b), holeAbscissa i + 3 / 4 - √2 / 20,
      holeAbscissa i + 3 / 4 + √2 / 20, l.armPoint i b⟩

lemma branch_point_one (C : Colouring l κ) (x : Strand l) (y : ℝ) :
    (branch C x).point y 1 = y := by
  cases x with
  | leg => exact place_one l _ _ _
  | point j m =>
    exact archSide_apply_one (f := fun h => !₂[l.pointLeg j h, h, Layout.lift h])
      (f' := fun h => !₂[2 * l.centre - l.pointLeg j h, h, Layout.depth]) (fun _ => by simp)
      fun _ => by simp
  | arm => simp [branch, Layout.armPoint]

lemma continuous_place {X : ℝ → ℝ} (hX : Continuous X) (m : Bool) :
    Continuous fun y => place l m (X y) y := by
  cases m <;> simp only [place, cond_true, cond_false] <;> fun_prop

lemma continuous_branch (C : Colouring l κ) (x : Strand l) : Continuous (branch C x).point := by
  cases x with
  | leg i s m =>
    refine continuous_place ?_ m
    have h := fun u => (l.contDiff_leg i.2 u).continuous
    have hS := continuous_changeover_sideParam (1 / 10) (Layout.loopTop i m) s
    unfold Layout.legAbscissa
    split_ifs
    · exact h s
    · exact ((continuous_const.sub hS).mul (h false)).add (hS.mul (h true))
  | point j m =>
    have hS := continuous_changeover_sideParam (1 / (4 * ((l.points : ℝ) + 1))) (l.pointTop j) m
    exact ((continuous_const.sub hS).smul
      (RibbonGraphExamples.contDiff_vec (l.contDiff_pointLeg j) contDiff_id
        Layout.contDiff_lift).continuous).add
      (hS.smul (RibbonGraphExamples.contDiff_vec
        (contDiff_const.sub (l.contDiff_pointLeg j)) contDiff_id contDiff_const).continuous)
  | arm i b =>
    have h := (contDiff_spread l).continuous
    show Continuous (l.armPoint i b)
    unfold Layout.armPoint Layout.armLevel Layout.armCos
    fun_prop

variable {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {C : Colouring l κ}
  {B : Boxes C Coupon} (hP : (pieces C B).IsValid)

/-- The velocity of a circle or an arc of the graph. -/
lemma velocity_toGraph (e : hP.toGraph.Strand) {t : ℝ} (ht : t ∈ hP.toGraph.domain e) :
    hP.toGraph.velocity e t = deriv (hP.toGraph.curve e) t ∧
      (hP.toGraph.band e t).2 = leftField (deriv (hP.toGraph.curve e) t) := by
  rcases e with i | k
  · refine ⟨?_, rfl⟩
    show mfderivWithin 𝓘(ℝ) (𝓡 3) (fun u => (leftBand (ring l i) u).proj) univ t (1 : ℝ) = _
    rw [mfderivWithin_univ, mfderiv_eq_fderiv]
    rfl
  · exact ⟨velocityWithin_leftBand (contDiff_arcCore C _) ht, rfl⟩

/-- A point of an arc at the parameter of its run. -/
lemma exists_core_eq (x : Arc l) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ t' ∈ Icc (0 : ℝ) 1, hP.toGraph.curve (.inr (Fintype.equivFin (Arc l) x)) t' = arcPath l x t ∧
      deriv (hP.toGraph.curve (.inr (Fintype.equivFin (Arc l) x))) t' =
        (bif (arcEnd C x).2 then (1 : ℝ) else -1) • deriv (arcPath l x) t := by
  have e : hP.toGraph.curve (.inr (Fintype.equivFin (Arc l) x)) = arcCore C x := by
    show (fun t => arcCore C ((Fintype.equivFin (Arc l)).symm _) t) = _
    rw [Equiv.symm_apply_apply]
  rw [e]
  unfold arcCore
  cases (arcEnd C x).2
  · refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp, ?_⟩
    simp [deriv_comp_const_sub]
  · exact ⟨t, ht, rfl, by simp⟩

/-- A branch has at each height a parameter of a piece with the colour and, inside, the direction
of the branch. -/
def IsTraced (β : Branch κ) : Prop :=
  ∀ y ∈ Icc β.lo β.hi, ∃ e, ∃ t ∈ hP.toGraph.domain e, hP.toGraph.curve e t = β.point y ∧
    (y ∈ Ioo β.lo β.hi → hP.toGraph.strandColour e = β.tip.1 ∧
      bif β.tip.2 then 0 < deriv (hP.toGraph.curve e) t 1
        else deriv (hP.toGraph.curve e) t 1 < 0)

lemma isTraced_of_arc {β : Branch κ} (x : Arc l) (s : Bool)
    (htip : β.tip = bif s then (arcEnd C x).flip else arcEnd C x)
    (h : ∀ y ∈ Icc β.lo β.hi, ∃ t ∈ Icc (0 : ℝ) 1, arcPath l x t = β.point y ∧
      (y ∈ Ioo β.lo β.hi →
        bif s then deriv (arcPath l x) t 1 < 0 else 0 < deriv (arcPath l x) t 1)) :
    IsTraced hP β := by
  intro y hy
  obtain ⟨t, ht, hpt, hs⟩ := h y hy
  obtain ⟨t', ht', hc, hd⟩ := exists_core_eq hP x ht
  refine ⟨.inr (Fintype.equivFin (Arc l) x), t', ht', hc.trans hpt, fun hy' => ⟨?_, ?_⟩⟩
  · show (arcEnd C ((Fintype.equivFin (Arc l)).symm _)).1 = _
    rw [Equiv.symm_apply_apply, htip]
    cases s <;> rfl
  · have := hs hy'
    rw [hd, htip]
    cases s <;> cases hv : (arcEnd C x).2 <;> simp_all [TangleEnd.flip]

lemma isTraced_leg (i : Fin l.genus) (s m : Bool) : IsTraced hP (branch C (.leg i s m)) := by
  by_cases hne : i.1 = l.pair
  · obtain rfl : i = ⟨l.pair, l.pair_lt⟩ := Fin.ext hne
    refine isTraced_of_arc hP (.inr (.inl (s, m))) false (by simp [branch, arcEnd]) fun y hy => ?_
    simp only [branch, Layout.startHeight, Layout.endHeight, le_refl, if_pos] at hy ⊢
    set d := l.upperBottom m - Layout.lowerTop m with hd
    have hd0 : 0 < d := by
      linarith [(Layout.lowerTop_mem m).2, (l.upperBottom_mem m).1,
        Layout.three_le_holeAbscissa l.pair]
    have ht : Layout.lowerTop m + d * ((y - Layout.lowerTop m) / d) = y := by
      field_simp
      ring
    refine ⟨(y - Layout.lowerTop m) / d, ⟨div_nonneg (by linarith [hy.1]) hd0.le,
      (div_le_one hd0).2 (by linarith [hy.2])⟩, ?_, fun _ => ?_⟩
    · simp only [arcPath, ← hd, ht, Layout.legAbscissa, if_pos]
    · set g := fun t => place l m (l.leg l.pair s (Layout.lowerTop m + d * t))
        (Layout.lowerTop m + d * t)
      have hg : ContDiff ℝ ∞ g := (contDiff_leg_place l.pair_lt s m).comp
        (contDiff_const.add (contDiff_const.mul contDiff_id))
      have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt
        ((y - Layout.lowerTop m) / d) ((hg.differentiable (by simp) _).hasDerivAt)
      have h2 := ((hasDerivAt_id ((y - Layout.lowerTop m) / d)).const_mul d).const_add
        (Layout.lowerTop m)
      have := h1.unique (h2.congr_of_eventuallyEq (.of_forall fun u => place_one l m _ _))
      show 0 < deriv g ((y - Layout.lowerTop m) / d) 1
      have hv : deriv g ((y - Layout.lowerTop m) / d) 1 = d * 1 := this
      linarith
  · have ha := arcStart_eq hne m
    have hH := startHeight_lt_loopTop (l := l) i m
    have hflip : C.legEnd i true = (C.legEnd i false).flip := by simp [Colouring.legEnd, hne]
    refine isTraced_of_arc hP (.inl (⟨i, hne⟩, m)) s (by
      cases s <;> cases m <;> simp [branch, arcEnd, hflip]) fun y hy => ?_
    simp only [branch, Layout.endHeight, if_neg hne] at hy ⊢
    obtain ⟨t, ht, hp, he⟩ := exists_arch_eq_archSide
      (f := fun h => place l m (l.leg i false h) h) (f' := fun h => place l m (l.leg i true h) h)
      (w := 1 / 10) (s := s) (a := l.startHeight i m) hH (y := y) (by simpa using hy)
    refine ⟨t, ht, ?_, fun hy' => ?_⟩
    · simp only [arcPath, ha, he, archSide, Layout.legAbscissa, if_neg hne]
      exact place_affine l m _ _ _ y
    · simp only [arcPath, ha]
      rw [deriv_arch_apply_one (contDiff_leg_place i.2 false m) (contDiff_leg_place i.2 true m)
        (fun _ => place_one l m _ _) (fun _ => place_one l m _ _), hp]
      have := Real.sqrt_pos.2 (sub_pos.2 hy'.2)
      have := Real.sqrt_pos.2 (sub_pos.2 hH)
      cases s <;> simp [sideParam] <;> positivity

lemma isTraced_point (j : Fin l.points) (m : Bool) : IsTraced hP (branch C (.point j m)) := by
  refine isTraced_of_arc hP (.inr (.inr j)) m (by cases m <;> rfl) fun y hy => ?_
  have hH : ∀ b, Layout.lowerTop b < l.pointTop j := fun b => by
    linarith [(Layout.lowerTop_mem b).2, (Layout.pointTop_mem (l := l) j.2).1]
  obtain ⟨t, ht, hp, he⟩ := exists_arch_eq_archSide
    (f := fun h => !₂[l.pointLeg j h, h, Layout.lift h])
    (f' := fun h => !₂[2 * l.centre - l.pointLeg j h, h, Layout.depth])
    (w := 1 / (4 * ((l.points : ℝ) + 1))) (s := m) (a := Layout.lowerTop false) (hH true) (y := y)
    (by cases m <;> exact hy)
  refine ⟨t, ht, he, fun hy' => ?_⟩
  simp only [arcPath]
  rw [deriv_arch_apply_one (f := fun h => !₂[l.pointLeg j h, h, Layout.lift h])
      (f' := fun h => !₂[2 * l.centre - l.pointLeg j h, h, Layout.depth])
      (RibbonGraphExamples.contDiff_vec (l.contDiff_pointLeg j) contDiff_id Layout.contDiff_lift)
      (RibbonGraphExamples.contDiff_vec (contDiff_const.sub (l.contDiff_pointLeg j)) contDiff_id
        contDiff_const) (fun _ => by simp) (fun _ => by simp), hp]
  have := Real.sqrt_pos.2 (sub_pos.2 (show y < l.pointTop j from hy'.2))
  have := Real.sqrt_pos.2 (sub_pos.2 (hH true))
  cases m <;> simp [sideParam] <;> positivity

lemma armCos_sq {σ : ℝ} (hσ : σ ^ 2 ≤ 2) (b : Bool) :
    Layout.armCos b σ ^ 2 + (σ - Layout.armCos b σ) ^ 2 = 1 := by
  have := Real.sq_sqrt (sub_nonneg.2 hσ)
  cases b <;> simp only [Layout.armCos, cond_true, cond_false] <;> nlinarith

lemma deriv_ring_apply_one (i : ℕ) (t : ℝ) :
    deriv (ring l i) t 1 = -(2 * π) * (cos (-(2 * π * t)) - sin (-(2 * π * t))) / 20 := by
  have hd : HasDerivAt (fun t : ℝ => -(2 * π * t)) (-(2 * π)) t := by
    exact (((hasDerivAt_id t).const_mul (2 * π)).neg).congr_deriv (by simp)
  have h1 := (((hd.sin).add hd.cos).div_const 20).const_add (holeAbscissa i + 3 / 4)
  have h := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
    ((contDiff_ring l i).differentiable (by simp) t).hasDerivAt
  exact (h.unique (h1.congr_of_eventuallyEq (.of_forall fun u => by simp [ring]))).trans (by ring)

lemma isTraced_arm (i : Fin l.genus) (b : Bool) : IsTraced hP (branch C (.arm i b)) := by
  intro y hy
  simp only [branch] at hy
  set σ := Layout.armLevel i y with hσ
  set u := Layout.armCos b σ with hu
  have hσ2 : σ ^ 2 ≤ 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    rw [← this, sq_le_sq, abs_of_nonneg (Real.sqrt_nonneg 2), abs_le]
    simp only [hσ, Layout.armLevel]
    constructor <;> linarith [hy.1, hy.2]
  obtain ⟨θ, hc, hs⟩ : ∃ θ, cos θ = u ∧ sin θ = σ - u := by
    have hn : ‖(⟨u, σ - u⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, armCos_sq hσ2 b, Real.sqrt_one]
    refine ⟨Complex.arg ⟨u, σ - u⟩, ?_, ?_⟩
    · rw [Complex.cos_arg (norm_pos_iff.1 (by rw [hn]; exact one_pos)), hn, div_one]
    · rw [Complex.sin_arg, hn, div_one]
  have hθ : -(2 * π * (-θ / (2 * π))) = θ := by field_simp
  refine ⟨.inl i, -θ / (2 * π), mem_univ _, ?_, fun hy' => ⟨rfl, ?_⟩⟩
  · show ring l i (-θ / (2 * π)) = l.armPoint i b y
    rw [Layout.armPoint, ← hσ, ← hu, ring, hθ, hc, hs]
    ext k
    fin_cases k <;> simp [hσ, Layout.armLevel]
  · show bif !b then 0 < deriv (ring l i) (-θ / (2 * π)) 1 else deriv (ring l i) _ 1 < 0
    rw [deriv_ring_apply_one, hθ, hc, hs]
    have hlt : σ ^ 2 < 2 := by
      have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      rw [← this, sq_lt_sq, abs_of_nonneg (Real.sqrt_nonneg 2), abs_lt]
      simp only [hσ, Layout.armLevel]
      have h1 : holeAbscissa i + 3 / 4 - √2 / 20 < y := hy'.1
      have h2 : y < holeAbscissa i + 3 / 4 + √2 / 20 := hy'.2
      constructor <;> linarith
    have hr := Real.sqrt_pos.2 (sub_pos.2 hlt)
    have := pi_pos
    cases b <;> simp only [hu, Layout.armCos, Bool.not_true, Bool.not_false, cond_true,
      cond_false] <;> nlinarith [mul_pos this hr]

lemma isTraced (x : Strand l) : IsTraced hP (branch C x) := by
  cases x with
  | leg i s m => exact isTraced_leg hP i s m
  | point j m => exact isTraced_point hP j m
  | arm i b => exact isTraced_arm hP i b

/-- Every point of a piece is on a branch. -/
lemma exists_branch_eq (e : hP.toGraph.Strand) {t : ℝ} (ht : t ∈ hP.toGraph.domain e) :
    ∃ x, ∃ y ∈ Icc (branch C x).lo (branch C x).hi,
      (branch C x).point y = hP.toGraph.curve e t := by
  rcases e with i | k
  · show ∃ x, ∃ y ∈ _, _ = ring l i t
    set θ := -(2 * π * t) with hθ
    have h1 := sin_sq_add_cos_sq θ
    set σ := sin θ + cos θ with hσ
    have hσ2 : σ ^ 2 ≤ 2 := by nlinarith [sq_nonneg (sin θ - cos θ)]
    have hb : |σ| ≤ √2 := (Real.le_sqrt (abs_nonneg _) (by norm_num)).2 (by rwa [sq_abs])
    obtain ⟨b, hu⟩ : ∃ b, Layout.armCos b σ = cos θ := by
      refine ⟨decide (sin θ ≤ cos θ), ?_⟩
      rw [Layout.armCos, show 2 - σ ^ 2 = (cos θ - sin θ) ^ 2 by nlinarith, Real.sqrt_sq_eq_abs]
      rcases le_or_gt (sin θ) (cos θ) with h | h
      · simp [h, abs_of_nonneg (sub_nonneg.2 h), hσ]
        ring
      · simp [h.not_ge, abs_of_neg (sub_neg.2 h), hσ]
        ring
    refine ⟨.arm i b, holeAbscissa i + 3 / 4 + σ / 20, ⟨?_, ?_⟩, ?_⟩
    · simp only [branch]
      linarith [(abs_le.1 hb).1]
    · simp only [branch]
      linarith [(abs_le.1 hb).2]
    · have hl : Layout.armLevel i (holeAbscissa i + 3 / 4 + σ / 20) = σ := by
        rw [Layout.armLevel]; ring
      simp only [branch, Layout.armPoint, hl, hu, ring, ← hθ]
      simp [hσ]
  · obtain ⟨x, rfl⟩ := (Fintype.equivFin (Arc l)).surjective k
    obtain ⟨t', ht', hc⟩ : ∃ t' ∈ Icc (0 : ℝ) 1,
        hP.toGraph.curve (.inr (Fintype.equivFin (Arc l) x)) t = arcPath l x t' := by
      refine ⟨bif (arcEnd C x).2 then t else 1 - t, ?_, ?_⟩
      · have h : t ∈ Icc (0 : ℝ) 1 := ht
        cases (arcEnd C x).2
        · exact ⟨show 0 ≤ 1 - t by linarith [h.2], show 1 - t ≤ 1 by linarith [h.1]⟩
        · exact h
      · show arcCore C ((Fintype.equivFin (Arc l)).symm _) t = _
        rw [Equiv.symm_apply_apply]
        rfl
    rw [hc]
    rcases x with ⟨⟨i, hne⟩, m⟩ | ⟨s, m⟩ | j
    · set a := if i.1 < l.pair then Layout.lowerTop m else l.upperTop m with ha
      have ha' : a = l.startHeight i m := arcStart_eq hne m
      have hH : a < Layout.loopTop i m := ha' ▸ startHeight_lt_loopTop i.1 m
      obtain ⟨s, y, hy, he⟩ := exists_archSide_eq_arch
        (f := fun h => place l m (l.leg i false h) h) (f' := fun h => place l m (l.leg i true h) h)
        (w := 1 / 10) hH.le hH ht'
      refine ⟨.leg i s m, y, ?_, ?_⟩
      · simp only [branch, Layout.endHeight, if_neg hne, ← ha']
        cases s <;> exact hy
      · simp only [branch, Layout.legAbscissa, if_neg hne, arcPath]
        exact (place_affine l m _ _ _ y).symm.trans he
    · have hd0 : Layout.lowerTop m ≤ l.upperBottom m := by
        linarith [(Layout.lowerTop_mem m).2, (l.upperBottom_mem m).1,
          Layout.three_le_holeAbscissa l.pair]
      refine ⟨.leg ⟨l.pair, l.pair_lt⟩ s m,
        Layout.lowerTop m + (l.upperBottom m - Layout.lowerTop m) * t', ?_, ?_⟩
      · simp only [branch, Layout.startHeight, Layout.endHeight, le_refl, if_pos]
        constructor <;> nlinarith [ht'.1, ht'.2]
      · simp [branch, Layout.legAbscissa, arcPath]
    · have hH : ∀ b, Layout.lowerTop b < l.pointTop j := fun b => by
        linarith [(Layout.lowerTop_mem b).2, (Layout.pointTop_mem (l := l) j.2).1]
      obtain ⟨m, y, hy, he⟩ := exists_archSide_eq_arch
        (f := fun h => !₂[l.pointLeg j h, h, Layout.lift h])
        (f' := fun h => !₂[2 * l.centre - l.pointLeg j h, h, Layout.depth])
        (w := 1 / (4 * ((l.points : ℝ) + 1))) (hH false).le (hH true) ht'
      exact ⟨.point j m, y, by cases m <;> exact hy, he⟩

/-- A point of the graph has one velocity and one colour. -/
lemma eq_of_curve_eq {e e' : hP.toGraph.Strand} {t t' : ℝ} (ht : t ∈ hP.toGraph.domain e)
    (ht' : t' ∈ hP.toGraph.domain e') (h : hP.toGraph.curve e t = hP.toGraph.curve e' t') :
    e = e' ∧ deriv (hP.toGraph.curve e) t = deriv (hP.toGraph.curve e') t' := by
  rcases e with i | k <;> rcases e' with i' | k'
  · obtain ⟨rfl, z, rfl⟩ := hP.isFramedLinkBand.injective i i' t t' h
    refine ⟨rfl, ?_⟩
    have hp : Function.Periodic (ring l i) (z : ℝ) := by
      have hp1 : Function.Periodic (ring l i) 1 := fun u => by
        have e : -(2 * π * (u + 1)) = -(2 * π * u) - 2 * π := by ring
        simp only [ring, e, cos_sub_two_pi, sin_sub_two_pi]
      simpa using hp1.int_mul z
    show deriv (ring l i) t = deriv (ring l i) (t + z)
    rw [← deriv_comp_add_const]
    exact (congrArg (fun f => deriv f t) (funext hp)).symm
  · exact absurd h (hP.loop_ne_edge i k' t t' ht')
  · exact absurd h.symm (hP.loop_ne_edge i' k t' t ht)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hP.injOn_edge (x₁ := (k, t)) (x₂ := (k', t')) ht ht' h)
    exact ⟨rfl, rfl⟩

/-- The picture of the graph is made of the branches. -/
theorem isBranched : IsBranched (RibbonPicture.ofGraph hP.toGraph) (branch C) := by
  refine ⟨_, (Fintype.equivFin (Strand l)).symm,
    fun i => (continuous_branch C _).continuousOn, fun i y _ => branch_point_one C _ y, ?_, ?_⟩
  · ext z
    simp only [RibbonPicture.ribbonSet, mem_image, mem_iUnion]
    constructor
    · rintro ⟨_, ⟨e, t, ht, r, hr, rfl⟩, rfl⟩
      obtain ⟨x, y, hy, he⟩ := exists_branch_eq hP e ht
      exact ⟨Fintype.equivFin _ x, y, by simpa using hy, by
        simp only [Equiv.symm_apply_apply]; exact he⟩
    · rintro ⟨i, y, hy, rfl⟩
      obtain ⟨e, t, ht, he, -⟩ := isTraced hP _ y hy
      exact ⟨_, ⟨e, t, ht, 1, one_pos, rfl⟩, he⟩
  · rintro _ ⟨e, t, ht, r, hr, rfl⟩
    obtain ⟨hv, hband⟩ := velocity_toGraph hP e ht
    set v : EuclideanSpace ℝ (Fin 3) := deriv (hP.toGraph.curve e) t with hvd
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      rcases e with i | k
      · exact deriv_ring_planar l i t
      · have hli := hP.independent_edge k t ht
        rw [show ((pieces C B).edge k t).2 = leftField v from hband] at hli
        by_contra hc
        push Not at hc
        have h0 : leftField v = 0 := by ext q; fin_cases q <;> simp [leftField, hc]
        exact hli.ne_zero 1 h0
    refine ⟨⟨?_, ?_⟩, fun i y hy he => ?_⟩
    · show EuclideanSpace.proj (2 : Fin 3) (hP.toGraph.band e t).2 = 0
      rw [hband]
      simp [leftField]
    · show 0 < EuclideanSpace.proj (0 : Fin 3) (r • hP.toGraph.velocity e t) *
          EuclideanSpace.proj (1 : Fin 3) (hP.toGraph.band e t).2 -
        EuclideanSpace.proj (1 : Fin 3) (r • hP.toGraph.velocity e t) *
          EuclideanSpace.proj (0 : Fin 3) (hP.toGraph.band e t).2
      rw [hband, hv]
      have : 0 < r * (v 0 ^ 2 + v 1 ^ 2) := mul_pos hr (by rcases hne with h | h <;> positivity)
      simp [leftField]
      nlinarith
    · obtain ⟨e', t', ht', he', hdir⟩ := isTraced hP _ y (Ioo_subset_Icc_self hy)
      obtain ⟨rfl, hd⟩ := eq_of_curve_eq hP ht ht' (he.trans he'.symm)
      obtain ⟨hcol, hsgn⟩ := hdir hy
      rw [← hd, ← hvd] at hsgn
      refine ⟨hcol, ?_⟩
      show bif _ then 0 < EuclideanSpace.proj (1 : Fin 3) (r • hP.toGraph.velocity e t)
        else EuclideanSpace.proj (1 : Fin 3) (r • hP.toGraph.velocity e t) < 0
      rw [hv]
      revert hsgn
      cases (branch C ((Fintype.equivFin (Strand l)).symm i)).tip.2 <;>
        simp only [cond_true, cond_false] <;> intro hsgn <;>
        simp only [map_smul, smul_eq_mul, PiLp.proj_apply]
      · exact mul_neg_of_pos_of_neg hr hsgn
      · exact mul_pos hr hsgn

end Canon.JohnsonModel

end
