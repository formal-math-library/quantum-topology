/-
A coupon between two ribbons one of which turns, in the plane of the centres.
-/
import Canon.Lemmas.RibbonGraph.Witness
import Canon.RibbonGraph.Diagram
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Bent coupons

A diagram has one coupon and two ribbons in the plane of the centres: one ribbon turns once in
height between its free end and the coupon, beside which the coupon stands, the other leaves the
coupon on the far base and rises to the same face.  The square may be skew, but with the signs of
slopes with which it stays injective, and clear of the ribbons, while it is flattened.

## Main definitions

* `BordismPresentation.ModularFunctor.IsBentCoupon`: the conditions on such a diagram.

## Main results

* `BordismPresentation.ModularFunctor.IsBentCoupon.eq_base_of_flatHeight`: a square flattened so
  far that it is clear of the turn meets the ribbons only at its bases.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff

universe v u

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- One coupon `c` and two ribbons in the plane of the centres, framed to the side of the viewer,
both with the free end at `level top` and directed along the parameter.  The ribbon `r₀` is on the
base `!top` and turns once, at `μ`, having the coupon to the right of its turn and its free end
to the left; `r₁` is on the base `top` and rises; neither comes back over its end at the coupon.
The square runs to the right, with the signs of slopes that keep it injective when flattened. -/
structure IsBentCoupon (D : Diagram A B) (top : Bool) (c : Fin D.graph.coupons)
    (r₀ r₁ : Fin D.graph.ribbons) (μ : ℝ) : Prop where
  coupon_eq : ∀ c', c' = c
  ribbon_eq : ∀ r, r = r₀ ∨ r = r₁
  dir : ∀ r, D.graph.dir r = true
  legs₀ : D.graph.legs c (!top) = [(r₀, !top)]
  legs₁ : D.graph.legs c top = [(r₁, !top)]
  attached₀ : D.strand r₀ (level (!top)) = D.plaque c (1 / 2, level (!top))
  attached₁ : D.strand r₁ (level (!top)) = D.plaque c (1 / 2, level top)
  strand_centred : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).1 = 1 / 2
  plaque_centred : ∀ q ∈ unitSquare, (D.plaque c q).1 = 1 / 2
  framed : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, 0 < (D.framing r s).1
  turn_mem : μ ∈ Ioo (0 : ℝ) 1
  turns : ∀ s ∈ Icc (0 : ℝ) 1, s ≠ μ → 0 < outward top * (s - μ) * (deriv (D.strand r₀) s).2.2
  across_turn : outward top * (deriv (D.strand r₀) μ).2.1 < 0
  beside : ∀ s ∈ Icc (0 : ℝ) 1, s ≠ μ →
    0 < outward top * (s - μ) * ((D.strand r₀ μ).2.1 - (D.strand r₀ s).2.1)
  before₀ : ∀ s ∈ Icc (0 : ℝ) 1, outward top * (s - μ) ≤ 0 →
    (D.strand r₀ s).2.1 ≤ (D.strand r₀ (level (!top))).2.1
  rises₁ : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (deriv (D.strand r₁) s).2.2
  after₁ : ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r₁ (level (!top))).2.1 ≤ (D.strand r₁ s).2.1
  square : ∀ q ∈ unitSquare, 0 < (fderiv ℝ (D.plaque c) q (1, 0)).2.1 ∧
    0 ≤ outward top * (fderiv ℝ (D.plaque c) q (0, 1)).2.1 ∧
    outward top * (fderiv ℝ (D.plaque c) q (1, 0)).2.2 ≤ 0

/-- The derivatives of the last two coordinates of a path. -/
theorem hasDerivAt_coords {γ : ℝ → ℝ × ℝ × ℝ} {γ' : ℝ × ℝ × ℝ} {t : ℝ} (h : HasDerivAt γ γ' t) :
    HasDerivAt (fun t => (γ t).2.1) γ'.2.1 t ∧ HasDerivAt (fun t => (γ t).2.2) γ'.2.2 t :=
  ⟨((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t h,
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t h⟩

/-- A monotone function, weighted by `outward top`, increases from `level (!top)` to
`level top`. -/
theorem outward_between {top : Bool} {f : ℝ → ℝ} (hf : MonotoneOn f (Icc 0 1)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ outward top * (f t - f (level (!top))) ∧
      0 ≤ outward top * (f (level top) - f t) := by
  have h0 := hf (left_mem_Icc.2 zero_le_one) ht ht.1
  have h1 := hf ht (right_mem_Icc.2 zero_le_one) ht.2
  cases top <;> simp only [outward, level, Bool.not_true, Bool.not_false, if_true, if_false,
    Bool.false_eq_true] <;> constructor <;> linarith

/-- The height of a point of a square flattened by `v` towards level bases. -/
def flatHeight (κ : ℝ × ℝ → ℝ × ℝ × ℝ) (v : ℝ) (q : ℝ × ℝ) : ℝ :=
  (1 - v) * (κ q).2.2 +
    v * ((κ (1 / 2, 0)).2.2 + ((κ (1 / 2, 1)).2.2 - (κ (1 / 2, 0)).2.2) * q.2)

theorem flatHeight_base (κ : ℝ × ℝ → ℝ × ℝ × ℝ) (v : ℝ) (e : Bool) :
    flatHeight κ v (1 / 2, level e) = (κ (1 / 2, level e)).2.2 := by
  cases e <;> simp [flatHeight, level] <;> ring

theorem middle_mem_unitSquare {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((1 / 2 : ℝ), t) ∈ unitSquare :=
  ⟨⟨by norm_num, by norm_num⟩, ht⟩

/-- A flattened square rises strictly up its columns. -/
theorem flatHeight_lt (D : Diagram A B) {c : Fin D.graph.coupons} {v a b b' : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hb' : b' ∈ Icc (0 : ℝ) 1) (hlt : b < b') :
    flatHeight (D.plaque c) v (a, b) < flatHeight (D.plaque c) v (a, b') := by
  have hT : ∀ a, a ∈ Icc (0 : ℝ) 1 →
      StrictMonoOn (fun b => (D.plaque c (a, b)).2.2) (Icc 0 1) := fun a ha => by
    have hd : ∀ b, HasDerivAt (fun b => (D.plaque c (a, b)).2.2)
        (fderiv ℝ (D.plaque c) (a, b) (0, 1)).2.2 b := fun b =>
      (hasDerivAt_coords (HasFDerivAt.comp_hasDerivAt (f := fun b => (a, b)) b
        ((D.plaque_contDiff c).differentiable (by simp) _).hasFDerivAt
        ((hasDerivAt_const b a).prodMk (hasDerivAt_id' b)))).2
    exact strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1)
      (fun b _ => (hd b).continuousAt.continuousWithinAt) (fun b _ => (hd b).hasDerivWithinAt)
      fun b hi => D.plaque_upward c (a, b) ⟨ha, interior_subset hi⟩
  have h1 := sub_pos.2 (hT a ha hb hb' hlt)
  have h2 := mul_pos (sub_pos.2 (hT (1 / 2) ⟨by norm_num, by norm_num⟩
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one)) (sub_pos.2 hlt)
  simp only [flatHeight]
  rcases hv.1.eq_or_lt with h0 | h0
  · subst h0
    linarith
  · nlinarith [mul_nonneg (sub_nonneg.2 hv.2) h1.le, mul_pos h0 h2]

namespace IsBentCoupon

variable {D : Diagram A B} {top : Bool} {c : Fin D.graph.coupons}
  {r₀ r₁ : Fin D.graph.ribbons} {μ : ℝ} (h : IsBentCoupon D top c r₀ r₁ μ)

include h

theorem annular (r : Fin D.graph.ribbons) : D.graph.annular r = false := by
  refine Bool.eq_false_iff.2 fun hr => ?_
  rcases h.ribbon_eq r with rfl | rfl
  · exact D.graph.annular_not_leg r _ c _ hr (h.legs₀.symm ▸ List.mem_singleton_self _)
  · exact D.graph.annular_not_leg r _ c _ hr (h.legs₁.symm ▸ List.mem_singleton_self _)

theorem turn_ne (e : Bool) : level e ≠ μ := by
  obtain ⟨h0, h1⟩ := h.turn_mem
  cases e <;> simp only [level, if_true, if_false, Bool.false_eq_true]
  exacts [h0.ne, h1.ne']

/-- The square runs to the right along its level lines. -/
theorem across_lt {a a' b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (ha' : a' ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hlt : a < a') :
    (D.plaque c (a, b)).2.1 < (D.plaque c (a', b)).2.1 := by
  have hX : ∀ a, HasDerivAt (fun a => (D.plaque c (a, b)).2.1)
      (fderiv ℝ (D.plaque c) (a, b) (1, 0)).2.1 a := fun a =>
    (hasDerivAt_coords (HasFDerivAt.comp_hasDerivAt (f := fun a => (a, b)) a
      ((D.plaque_contDiff c).differentiable (by simp) _).hasFDerivAt
      ((hasDerivAt_id' a).prodMk (hasDerivAt_const a b)))).1
  exact strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1)
    (fun a _ => (hX a).continuousAt.continuousWithinAt) (fun a _ => (hX a).hasDerivWithinAt)
    (fun a hi => (h.square (a, b) ⟨interior_subset hi, hb⟩).1) ha ha' hlt

/-- Up a column the square runs away from the turn. -/
theorem across_monotone {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    MonotoneOn (fun b => outward top * (D.plaque c (a, b)).2.1) (Icc 0 1) := by
  have hT : ∀ b, HasDerivAt (fun b => outward top * (D.plaque c (a, b)).2.1)
      (outward top * (fderiv ℝ (D.plaque c) (a, b) (0, 1)).2.1) b := fun b =>
    (hasDerivAt_coords (HasFDerivAt.comp_hasDerivAt (f := fun b => (a, b)) b
      ((D.plaque_contDiff c).differentiable (by simp) _).hasFDerivAt
      ((hasDerivAt_const b a).prodMk (hasDerivAt_id' b)))).1.const_mul _
  exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
    (fun b _ => (hT b).continuousAt.continuousWithinAt) (fun b _ => (hT b).hasDerivWithinAt)
    fun b hi => (h.square (a, b) ⟨ha, interior_subset hi⟩).2.1

/-- A point of the square is to the right of the point below it on the base on `r₀`, to the left
of the point on the base on `r₁`. -/
theorem across_between {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    (D.plaque c (a, level (!top))).2.1 ≤ (D.plaque c (a, b)).2.1 ∧
      (D.plaque c (a, b)).2.1 ≤ (D.plaque c (a, level top)).2.1 := by
  have hm := h.across_monotone ha
  have h0 := hm (left_mem_Icc.2 zero_le_one) hb hb.1
  have h1 := hm hb (right_mem_Icc.2 zero_le_one) hb.2
  cases top <;> simp only [outward, level, Bool.not_true, Bool.not_false, if_true, if_false,
    Bool.false_eq_true] at h0 h1 ⊢ <;> constructor <;> linarith

/-- The turn is left of the middle column. -/
theorem turn_lt_column {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (D.strand r₀ μ).2.1 < (D.plaque c (1 / 2, t)).2.1 := by
  have hb := h.beside _ (level_mem_Icc (!top)) (h.turn_ne _)
  rw [h.attached₀] at hb
  have := (h.across_between (a := 1 / 2) ⟨by norm_num, by norm_num⟩ ht).1
  obtain ⟨h0, h1⟩ := h.turn_mem
  cases top <;> simp only [outward, level, Bool.not_true, Bool.not_false, if_true, if_false,
    Bool.false_eq_true] at hb this ⊢ <;> nlinarith

/-- A flattened square slopes down, seen from the face, to the right. -/
theorem flatHeight_across {v a a' b : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1)
    (ha' : a' ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hle : a ≤ a') :
    outward top * flatHeight (D.plaque c) v (a', b) ≤
      outward top * flatHeight (D.plaque c) v (a, b) := by
  have hd : ∀ a, HasDerivAt (fun a => outward top * (D.plaque c (a, b)).2.2)
      (outward top * (fderiv ℝ (D.plaque c) (a, b) (1, 0)).2.2) a := fun a =>
    (hasDerivAt_coords (HasFDerivAt.comp_hasDerivAt (f := fun a => (a, b)) a
      ((D.plaque_contDiff c).differentiable (by simp) _).hasFDerivAt
      ((hasDerivAt_id' a).prodMk (hasDerivAt_const a b)))).2.const_mul _
  have := mul_le_mul_of_nonneg_left (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
    (fun a _ => (hd a).continuousAt.continuousWithinAt) (fun a _ => (hd a).hasDerivWithinAt)
    (fun a hi => (h.square (a, b) ⟨interior_subset hi, hb⟩).2.2) ha ha' hle) (sub_nonneg.2 hv.2)
  simp only [flatHeight, mul_add, mul_left_comm (outward top)]
  linarith

/-- A flattened square does not meet itself. -/
theorem flat_injOn {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    InjOn (fun p => ((D.plaque c p).2.1, flatHeight (D.plaque c) v p)) unitSquare := by
  suffices key : ∀ p ∈ unitSquare, ∀ p' ∈ unitSquare,
      (D.plaque c p).2.1 = (D.plaque c p').2.1 →
      flatHeight (D.plaque c) v p = flatHeight (D.plaque c) v p' → p'.1 ≤ p.1 by
    rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    obtain rfl : a = a' := le_antisymm (key _ hp' _ hp e1.symm e2.symm) (key _ hp _ hp' e1 e2)
    rcases lt_trichotomy b b' with hlt | heq | hlt
    · exact absurd e2 (flatHeight_lt D hv hp.1 hp.2 hp'.2 hlt).ne
    · rw [heq]
    · exact absurd e2 (flatHeight_lt D hv hp.1 hp'.2 hp.2 hlt).ne'
  rintro ⟨a, b⟩ ⟨ha, hb⟩ ⟨a', b'⟩ ⟨ha', hb'⟩ e1 e2
  by_contra hlt
  have h1 := h.flatHeight_across hv ha ha' hb' (le_of_not_ge hlt)
  have h2 := h.across_lt ha ha' hb' (not_le.1 hlt)
  have hm := h.across_monotone ha
  rw [← e2] at h1
  rw [← e1] at h2
  cases top <;> simp only [outward, if_true, if_false, Bool.false_eq_true] at h1 hm
  · have hbb : b' ≤ b := not_lt.1 fun hc => by linarith [flatHeight_lt D (c := c) hv ha hb hb' hc]
    linarith [hm hb' hb hbb]
  · have hbb : b ≤ b' := not_lt.1 fun hc => by linarith [flatHeight_lt D (c := c) hv ha hb' hb hc]
    linarith [hm hb hb' hbb]

/-- Between the turn and the coupon `r₀` stays beyond the base it is attached to. -/
theorem height₀ {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hside : outward top * (s - μ) ≤ 0)
    (hne : s ≠ level (!top)) :
    outward top * ((D.strand r₀ s).2.2 - (D.strand r₀ (level (!top))).2.2) < 0 := by
  have hd := fun t => (hasDerivAt_coords
    ((D.strand_contDiff r₀).differentiable (by simp) t).hasDerivAt).2
  have ht := h.turns
  obtain ⟨h0, h1⟩ := h.turn_mem
  cases top <;> simp only [outward, level, Bool.not_true, Bool.not_false, if_true, if_false,
    Bool.false_eq_true, one_mul] at hside hne ht ⊢
  · have := strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc μ 1)
      (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).hasDerivWithinAt)
      (fun t hi => by
        rw [interior_Icc] at hi
        have := ht t ⟨by linarith [hi.1], hi.2.le⟩ hi.1.ne'
        exact neg_of_mul_pos_right this (by linarith [hi.1]))
      ⟨by linarith, hs.2⟩ (right_mem_Icc.2 h1.le) (lt_of_le_of_ne hs.2 hne)
    dsimp only at this
    linarith
  · have := strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 μ)
      (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).hasDerivWithinAt)
      (fun t hi => by
        rw [interior_Icc] at hi
        have := ht t ⟨hi.1.le, by linarith [hi.2]⟩ hi.2.ne
        exact neg_of_mul_pos_right this (by linarith [hi.2]))
      (left_mem_Icc.2 h0.le) ⟨hs.1, by linarith⟩ (lt_of_le_of_ne hs.1 (Ne.symm hne))
    dsimp only at this
    linarith

/-- The ribbon `r₁` stays beyond the base it is attached to. -/
theorem height₁ {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hne : s ≠ level (!top)) :
    0 < outward top * ((D.strand r₁ s).2.2 - (D.strand r₁ (level (!top))).2.2) := by
  have hd := fun t => (hasDerivAt_coords
    ((D.strand_contDiff r₁).differentiable (by simp) t).hasDerivAt).2
  have hm := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1)
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).hasDerivWithinAt)
    fun t ht => h.rises₁ t (interior_subset ht)
  cases top <;> simp only [outward, level, Bool.not_true, Bool.not_false, if_true, if_false,
    Bool.false_eq_true] at hne ⊢
  · linarith [hm hs (right_mem_Icc.2 zero_le_one) (lt_of_le_of_ne hs.2 hne)]
  · linarith [hm (left_mem_Icc.2 zero_le_one) hs (lt_of_le_of_ne hs.1 (Ne.symm hne))]

/-- **A flattened square meets the ribbons only at its bases**, if the part of it in question is
to the right of the turn. -/
theorem eq_base_of_flatHeight {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) {r : Fin D.graph.ribbons}
    {s : ℝ} {p : ℝ × ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hp : p ∈ unitSquare)
    (hclear : (D.strand r₀ μ).2.1 < (D.plaque c p).2.1)
    (hY : (D.strand r s).2.1 = (D.plaque c p).2.1)
    (hT : (D.strand r s).2.2 = flatHeight (D.plaque c) v p) :
    ∃ e top', (r, e) ∈ D.graph.legs c top' ∧ s = level e ∧ p.2 = level top' := by
  obtain ⟨a, b⟩ := p
  obtain ⟨ha, hb⟩ := hp
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hG : MonotoneOn (fun b => flatHeight (D.plaque c) v (1 / 2, b)) (Icc 0 1) :=
    (show StrictMonoOn _ _ from fun b hb b' hb' hlt => flatHeight_lt D hv hm hb hb' hlt).monotoneOn
  obtain ⟨hG₀, hG₁⟩ := outward_between (top := top) hG hb
  have hinj : ∀ e, flatHeight (D.plaque c) v (1 / 2, b) = (D.plaque c (1 / 2, level e)).2.2 →
      b = level e := fun e he => by
    by_contra hne
    rw [← flatHeight_base (D.plaque c) v e] at he
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (flatHeight_lt D hv hm hb (level_mem_Icc e) hlt).ne he
    · exact (flatHeight_lt D hv hm (level_mem_Icc e) hb hlt).ne' he
  have hzero : ∀ {x : ℝ}, 0 ≤ outward top * x → outward top * x ≤ 0 → x = 0 := fun h1 h2 => by
    cases top <;> simp only [outward, if_true, if_false, Bool.false_eq_true] at h1 h2 <;> linarith
  rcases h.ribbon_eq r with rfl | rfl
  · refine ⟨!top, !top, h.legs₀.symm ▸ List.mem_singleton_self _, ?_⟩
    have hside : outward top * (s - μ) ≤ 0 := not_lt.1 fun hlt => by
      have hne : s ≠ μ := fun e => by simp [e] at hlt
      linarith [(pos_iff_pos_of_mul_pos (h.beside s hs hne)).1 hlt]
    have hy := h.before₀ s hs hside
    rw [h.attached₀, hY] at hy
    have ha2 : a ≤ 1 / 2 := not_lt.1 fun hlt => by
      linarith [h.across_lt hm ha hb hlt, (h.across_between hm hb).1]
    have hup := h.flatHeight_across hv ha hm hb ha2
    rw [flatHeight_base] at hG₀
    have hlev : s = level (!top) := by_contra fun hne => by
      have := h.height₀ hs hside hne
      rw [h.attached₀, hT] at this
      linarith
    refine ⟨hlev, hinj _ (sub_eq_zero.1 (hzero hG₀ ?_))⟩
    rw [hlev, h.attached₀] at hT
    rw [← hT] at hup
    linarith
  · refine ⟨!top, top, h.legs₁.symm ▸ List.mem_singleton_self _, ?_⟩
    have hy := h.after₁ s hs
    rw [h.attached₁, hY] at hy
    have ha2 : 1 / 2 ≤ a := not_lt.1 fun hlt => by
      linarith [h.across_lt ha hm hb hlt, (h.across_between hm hb).2]
    have hdown := h.flatHeight_across hv hm ha hb ha2
    rw [flatHeight_base] at hG₁
    have hlev : s = level (!top) := by_contra fun hne => by
      have := h.height₁ hs hne
      rw [h.attached₁, hT] at this
      linarith
    refine ⟨hlev, hinj _ (sub_eq_zero.1 (hzero ?_ ?_))⟩
    · rw [hlev, h.attached₁] at hT
      rw [← hT] at hdown
      linarith
    · linarith

end IsBentCoupon

end BordismPresentation.ModularFunctor

end
