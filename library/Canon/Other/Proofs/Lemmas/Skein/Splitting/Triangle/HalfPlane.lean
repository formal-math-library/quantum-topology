import Canon.Other.Proofs.Lemmas.Analysis.SmoothExtension
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.HalfPlaneSystem
import Canon.Other.Proofs.Lemmas.Skein.StripModel.Band
import Canon.Other.Proofs.Skein.Stated.Simple

/-!
# The model triangle as a half plane without two points

The exponential carries the strip of the model triangle onto the closed upper half plane without
`0` and `-1`, so that the three edges are the intervals left of `-1`, between `-1` and `0`, and
right of `0`. An embedded diagram without loops is given there by a system of arcs with heights,
and families of such systems give isotopies.

## Main declarations

* `Canon.Skein.StripModel.toHalfPlane`, `Canon.Skein.StripModel.fromHalfPlane`
* `Canon.Skein.StripModel.halfPlaneSide`: the edge of a boundary point.
* `Canon.Skein.StripModel.halfPlaneBand`: the curves of a system of arcs with heights.
* `Canon.Skein.StripModel.exists_halfPlaneBand`: embedded diagrams come from such data.
* `Canon.Skein.StripModel.isIsotopic_of_reflTransGen`: families of systems give isotopies.
-/

noncomputable section

open Complex Set Filter
open scoped Manifold ContDiff Topology Real

namespace Canon.Skein.StripModel

open Bigon (Spot dom uniqueDiffOn_dom)
open PlaneCurves

variable {n m : ℕ}

/-- The point of the half plane with given level and place. -/
def toHalfPlane (p : Spot) : ℂ := Complex.exp (π * (p.2.1 + p.1 * I))

/-- The level and the place of a point of the half plane, with a given height. -/
def fromHalfPlane (z : ℂ) (h : ℝ) : Spot :=
  (arg (-I * z) / π + 1 / 2, Real.log ‖z‖ / π, h)

/-- The domain of the model triangle in the half plane. -/
def halfPlaneSet : Set ℂ := {z | 0 ≤ z.im ∧ z ≠ 0 ∧ z ≠ -1}

/-- The edge of a boundary point of the half plane without `-1` and `0`, in their order along
the line. -/
def halfPlaneSide (r : ℝ) : Fin 3 := if r < -1 then 0 else if r < 0 then 1 else 2

lemma monotone_halfPlaneSide : Monotone halfPlaneSide := fun a b hab => by
  unfold halfPlaneSide
  split_ifs <;> first | exact le_rfl | decide | linarith

/-- A side contains every point between two of its points. -/
lemma halfPlaneSide_eq_of_mem_uIcc {a b x : ℝ} (hi : halfPlaneSide a = halfPlaneSide b)
    (hx : x ∈ uIcc a b) : halfPlaneSide x = halfPlaneSide a := by
  rcases mem_uIcc.1 hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact le_antisymm (hi ▸ monotone_halfPlaneSide h2) (monotone_halfPlaneSide h1)
  · exact le_antisymm (monotone_halfPlaneSide h2) (hi ▸ monotone_halfPlaneSide h1)

/-- Between two points of one side other than `-1` and `0` there is neither. -/
lemma halfPlaneSide_between {a b x : ℝ} (hi : halfPlaneSide a = halfPlaneSide b)
    (ha : a ≠ 0 ∧ a ≠ -1) (hb : b ≠ 0 ∧ b ≠ -1) (hx : x ∈ uIcc a b) : x ≠ 0 ∧ x ≠ -1 := by
  wlog hab : a ≤ b generalizing a b
  · exact this hi.symm hb ha (uIcc_comm a b ▸ hx) (le_of_not_ge hab)
  have h1 := halfPlaneSide_eq_of_mem_uIcc hi hx
  rw [uIcc_of_le hab] at hx
  refine ⟨fun e => ?_, fun e => ?_⟩
  · subst e
    have h : a < 0 := hx.1.lt_of_ne ha.1
    unfold halfPlaneSide at h1
    rw [if_neg (by norm_num), if_neg (lt_irrefl _), if_pos h] at h1
    revert h1; split_ifs <;> decide
  · subst e
    have h : a < -1 := hx.1.lt_of_ne ha.2
    unfold halfPlaneSide at h1
    rw [if_neg (lt_irrefl _), if_pos h, if_pos (by norm_num)] at h1
    exact absurd h1 (by decide)

lemma toHalfPlane_re (p : Spot) :
    (toHalfPlane p).re = Real.exp (π * p.2.1) * Real.cos (π * p.1) := by
  simp [toHalfPlane, exp_re]

lemma toHalfPlane_im (p : Spot) :
    (toHalfPlane p).im = Real.exp (π * p.2.1) * Real.sin (π * p.1) := by
  simp [toHalfPlane, exp_im]

lemma toHalfPlane_mem {p : Spot} (hp : p ∈ stripSet false) : toHalfPlane p ∈ halfPlaneSet := by
  have hx : p.1 ∈ Icc (0 : ℝ) 1 := hp.1
  refine ⟨?_, exp_ne_zero _, fun e => ?_⟩
  · rw [toHalfPlane_im]
    exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.pi_pos.le hx.1) (mul_le_of_le_one_right Real.pi_pos.le hx.2))
  have he := congrArg (fun z : ℂ => ‖z‖) e
  simp only [toHalfPlane, Complex.norm_exp, norm_neg, norm_one, Real.exp_eq_one_iff] at he
  simp at he
  have hy : p.2.1 = 0 := he
  have hre := congrArg Complex.re e
  rw [toHalfPlane_re, hy, mul_zero, Real.exp_zero, one_mul, neg_re, one_re] at hre
  refine hp.2.1 ?_ hy
  by_contra hx1
  have := Real.strictAntiOn_cos (a := π * p.1) ⟨mul_nonneg Real.pi_pos.le hx.1,
    mul_le_of_le_one_right Real.pi_pos.le hx.2⟩ (b := π) ⟨Real.pi_pos.le, le_rfl⟩
    (mul_lt_of_lt_one_right Real.pi_pos (hx.2.lt_of_ne hx1))
  rw [Real.cos_pi, hre] at this
  exact lt_irrefl _ this

lemma neg_I_mul_mem_slitPlane {z : ℂ} (hz : z ∈ halfPlaneSet) : -I * z ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  rcases hz.1.eq_or_lt with h | h
  · refine .inr ?_
    simp only [mul_im, neg_im, I_re, I_im, zero_mul, zero_add, neg_mul, one_mul,
      neg_ne_zero]
    exact fun e => hz.2.1 (Complex.ext e h.symm)
  · exact .inl (by simpa using h)

/-- The coordinates of a point of the half plane are those of the model, and give it back. -/
lemma fromHalfPlane_spec {z : ℂ} (hz : z ∈ halfPlaneSet) (h : ℝ) :
    fromHalfPlane z h ∈ stripSet false ∧ toHalfPlane (fromHalfPlane z h) = z := by
  have hne := hz.2.1
  have harg := abs_le.1 ((abs_arg_le_pi_div_two_iff (z := -I * z)).2 (by simpa using hz.1))
  have hx : π * (fromHalfPlane z h).1 = arg (-I * z) + π / 2 := by
    simp only [fromHalfPlane]; field_simp
  have hto : toHalfPlane (fromHalfPlane z h) = z := by
    have hy : π * (fromHalfPlane z h).2.1 = Real.log ‖z‖ := by
      simp only [fromHalfPlane]; field_simp
    apply Complex.ext
    · rw [toHalfPlane_re, hx, hy, Real.exp_log (norm_pos_iff.2 hne), Real.cos_add_pi_div_two]
      have := norm_mul_sin_arg (-I * z)
      simp only [norm_mul, norm_neg, norm_I, one_mul] at this
      simp at this
      rw [neg_mul]
      linarith
    · rw [toHalfPlane_im, hx, hy, Real.exp_log (norm_pos_iff.2 hne), Real.sin_add_pi_div_two]
      have := norm_mul_cos_arg (-I * z)
      simp only [norm_mul, norm_neg, norm_I, one_mul] at this
      simp at this
      rw [neg_mul]
      linarith
  refine ⟨⟨⟨?_, ?_⟩, fun h1 h2 => hz.2.2 ?_, fun hb => absurd hb Bool.false_ne_true⟩, hto⟩
  · refine (mul_nonneg_iff_of_pos_left Real.pi_pos).1 ?_
    rw [hx]; linarith
  · refine le_of_mul_le_mul_left (le_of_le_of_eq ?_ (mul_one π).symm) Real.pi_pos
    rw [hx]; linarith
  · rw [← hto, toHalfPlane, h1, h2]
    simp [Complex.exp_pi_mul_I]

lemma fromHalfPlane_toHalfPlane {p : Spot} (hp : p ∈ stripSet false) :
    fromHalfPlane (toHalfPlane p) p.2.2 = p := by
  have hx : p.1 ∈ Icc (0 : ℝ) 1 := hp.1
  have e : -I * toHalfPlane p = ((Real.exp (π * p.2.1) : ℝ) : ℂ) *
      (cos ((π * p.1 - π / 2 : ℝ) : ℂ) + sin ((π * p.1 - π / 2 : ℝ) : ℂ) * I) := by
    rw [← ofReal_cos, ← ofReal_sin, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
    apply Complex.ext <;>
      simp [toHalfPlane_re, toHalfPlane_im, -ofReal_cos, -ofReal_sin, -ofReal_exp]
  have h0 := mul_nonneg Real.pi_pos.le hx.1
  have h1 := mul_le_of_le_one_right Real.pi_pos.le hx.2
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · simp only [fromHalfPlane]
    rw [e, arg_mul_cos_add_sin_mul_I (Real.exp_pos _)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]
    field_simp
    ring
  · simp only [fromHalfPlane, toHalfPlane, Complex.norm_exp, Real.log_exp]
    simp

/-- The coordinates of the half plane are smooth in the point and the height. -/
lemma contDiffOn_fromHalfPlane :
    ContDiffOn ℝ ∞ (fun q : ℂ × ℝ => fromHalfPlane q.1 q.2) (halfPlaneSet ×ˢ univ) := by
  rintro ⟨z, h⟩ ⟨hz, -⟩
  have harg : ContDiffAt ℝ ∞ arg (-I * z) :=
    (imCLM.contDiff.contDiffAt.comp _
      ((contDiffAt_log (neg_I_mul_mem_slitPlane hz)).restrict_scalars ℝ)).congr_of_eventuallyEq
      (.of_forall fun w => (log_im w).symm)
  have h1 : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => arg (-I * q.1)) (z, h) :=
    harg.comp (f := fun q : ℂ × ℝ => -I * q.1) (z, h) (contDiffAt_const.mul contDiffAt_fst)
  have h2 : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => Real.log ‖q.1‖) (z, h) :=
    ((contDiffAt_norm ℝ hz.2.1).log (norm_ne_zero_iff.2 hz.2.1)).comp _ contDiffAt_fst
  exact ((((h1.div_const π).add contDiffAt_const)).prodMk
    ((h2.div_const π).prodMk contDiffAt_snd)).contDiffWithinAt

lemma contDiff_toHalfPlane : ContDiff ℝ ∞ toHalfPlane := by
  have h : toHalfPlane = fun p : Spot => Complex.exp ((π : ℂ) * ((p.2.1 : ℂ) + (p.1 : ℂ) * I)) := rfl
  rw [h]
  exact (contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ |>.comp (contDiff_const.mul
    ((ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)).add
      ((ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)))

/-- The two boundary levels are the two halves of the line. -/
lemma im_eq_zero_iff_level {p : Spot} (hp : p ∈ stripSet false) :
    (toHalfPlane p).im = 0 ↔ p.1 = 0 ∨ p.1 = 1 := by
  have hx : p.1 ∈ Icc (0 : ℝ) 1 := hp.1
  rw [toHalfPlane_im, mul_eq_zero, or_iff_right (Real.exp_pos _).ne']
  refine ⟨fun h => ?_, by rintro (h | h) <;> simp [h]⟩
  by_contra hc
  push Not at hc
  exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (hx.1.lt_of_ne' hc.1))
    (mul_lt_of_lt_one_right Real.pi_pos (hx.2.lt_of_ne hc.2))).ne' h

/-- Boundary points lie on one edge exactly when their images lie on one side. -/
lemma sameEdge_iff {p p' : Spot} (hp : p ∈ stripSet false) (hp' : p' ∈ stripSet false)
    (hb : p.1 = 0 ∨ p.1 = 1) (hb' : p'.1 = 0 ∨ p'.1 = 1) :
    SameEdge false p p' ↔
      halfPlaneSide (toHalfPlane p).re = halfPlaneSide (toHalfPlane p').re := by
  have key : ∀ p : Spot, p ∈ stripSet false → (p.1 = 0 → halfPlaneSide (toHalfPlane p).re = 2) ∧
      (p.1 = 1 → halfPlaneSide (toHalfPlane p).re = if 0 < p.2.1 then 0 else 1) := fun p hp => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [toHalfPlane_re, h, mul_zero, Real.cos_zero, mul_one, halfPlaneSide,
        if_neg (by linarith [Real.exp_pos (π * p.2.1)]), if_neg (Real.exp_pos _).le.not_gt]
    · rw [toHalfPlane_re, h, mul_one, Real.cos_pi, mul_neg_one, halfPlaneSide,
        if_pos (neg_lt_zero.2 (Real.exp_pos _))]
      by_cases hy : 0 < p.2.1
      · rw [if_pos hy, if_pos (neg_lt_neg (Real.one_lt_exp_iff.2 (mul_pos Real.pi_pos hy)))]
      · rw [if_neg hy, if_neg]
        exact not_lt.2 (neg_le_neg (Real.exp_le_one_iff.2
          (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le (not_lt.1 hy))))
  simp only [SameEdge, IsPuncturedLevel, Bool.false_eq_true, false_and, or_false]
  rcases hb with h | h <;> rcases hb' with h' | h'
  · simp [h, h', (key p hp).1 h, (key p' hp').1 h']
  · rw [(key p hp).1 h, (key p' hp').2 h']
    simp [h, h']
    split_ifs <;> decide
  · rw [(key p hp).2 h, (key p' hp').1 h']
    simp [h, h']
    split_ifs <;> decide
  · rw [(key p hp).2 h, (key p' hp').2 h']
    have hy := hp.2.1 h
    have hy' := hp'.2.1 h'
    simp only [h, h', true_and, true_implies]
    rcases lt_or_gt_of_ne hy with a | a <;> rcases lt_or_gt_of_ne hy' with c | c
    · simp [mul_pos_of_neg_of_neg a c, a.not_gt, c.not_gt]
    · simp [(mul_neg_of_neg_of_pos a c).not_gt, a.not_gt, c]
    · simp [(mul_neg_of_pos_of_neg a c).not_gt, a, c.not_gt]
    · simp [mul_pos a c, a, c]

/-- Coordinates with the same image in the half plane are those of points over one point. -/
lemma fst_eq_of_toHalfPlane_eq {q q' : (surface false).punctured × ℝ}
    (h : toHalfPlane (coordAt false q) = toHalfPlane (coordAt false q')) : q.1 = q'.1 := by
  have h3 : ∀ q : (surface false).punctured × ℝ,
      fromHalfPlane (toHalfPlane (coordAt false q)) 0 = coordAt false (q.1, (0 : ℝ)) := fun q =>
    fromHalfPlane_toHalfPlane (coordAt_mem (q.1, (0 : ℝ)))
  have e := h3 q
  rw [h, h3 q'] at e
  exact (congrArg Prod.fst (coordAt_injective false e)).symm

/-- The image in the half plane depends only on the point of the surface. -/
lemma toHalfPlane_congr {q q' : (surface false).punctured × ℝ} (h : q.1 = q'.1) :
    toHalfPlane (coordAt false q) = toHalfPlane (coordAt false q') := by
  obtain ⟨x, a⟩ := q
  obtain ⟨y, c⟩ := q'
  obtain rfl := h
  rfl

/-- The velocity of a curve in the half plane, in terms of that of its coordinates. -/
lemma hasDerivWithinAt_toHalfPlane {P : ℝ → Spot} {v : Spot} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt P v s t) : HasDerivWithinAt (fun r => toHalfPlane (P r))
      (toHalfPlane (P t) * (π * (v.2.1 + v.1 * I))) s t := by
  have h1 : HasDerivWithinAt (fun r => ((P r).2.1 : ℂ)) (v.2.1 : ℂ) s t :=
    ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t ((h.snd).fst)
  have h2 : HasDerivWithinAt (fun r => ((P r).1 : ℂ)) (v.1 : ℂ) s t :=
    ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t h.fst
  exact ((h1.add (h2.mul_const I)).const_mul (π : ℂ)).cexp

/-- The coordinates of a vertical vector are vertical. -/
lemma coordDeriv_vertical {b : Bool} (q : (surface b).punctured × ℝ) (a : ℝ) :
    coordDeriv b q ((0 : EuclideanSpace ℝ (Fin 2)), a) = (0, 0, a) := by
  rw [← coordDeriv_pointDeriv (coordAt_mem q) (0, 0, a), pointDeriv_vertical (coordAt_mem _),
    pointAt_coordAt]

/-- A velocity independent of a vertical vector is seen in the half plane. -/
lemma velocity_ne_zero {p v w : Spot} (hw : w.1 = 0 ∧ w.2.1 = 0) (hw0 : w.2.2 ≠ 0)
    (h : LinearIndependent ℝ ![v, w]) : toHalfPlane p * (π * (v.2.1 + v.1 * I)) ≠ 0 := by
  refine mul_ne_zero (exp_ne_zero _) (mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) fun e => ?_)
  simp only [Complex.ext_iff, add_re, add_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im,
    zero_re, zero_im] at e
  simp at e
  refine one_ne_zero (LinearIndependent.pair_iff.1 h 1 (-(v.2.2 / w.2.2)) ?_).1
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [e.1, e.2, hw.1, hw.2, div_mul_cancel₀ _ hw0]

/-- The point of the model triangle over a point of the half plane. -/
def surfacePoint (z : ℂ) : (surface false).punctured := (pointAt false (fromHalfPlane z 0)).1

lemma toHalfPlane_surfacePoint {z : ℂ} (hz : z ∈ halfPlaneSet) (a : ℝ) :
    toHalfPlane (coordAt false (surfacePoint z, a)) = z := by
  obtain ⟨h1, h2⟩ := fromHalfPlane_spec hz 0
  refine (toHalfPlane_congr (q := (surfacePoint z, a)) (q' := pointAt false (fromHalfPlane z 0))
    rfl).trans ?_
  rw [coordAt_pointAt h1, h2]

lemma surfacePoint_eq {z : ℂ} (hz : z ∈ halfPlaneSet) {q : (surface false).punctured × ℝ}
    (h : z = toHalfPlane (coordAt false q)) : surfacePoint z = q.1 :=
  fst_eq_of_toHalfPlane_eq (q := (surfacePoint z, 0)) ((toHalfPlane_surfacePoint hz 0).trans h)

lemma continuousOn_surfacePoint : ContinuousOn surfacePoint halfPlaneSet := by
  have h0 : ContinuousOn (fun q : ℂ × ℝ => fromHalfPlane q.1 q.2) (halfPlaneSet ×ˢ univ) :=
    contDiffOn_fromHalfPlane.continuousOn
  have h00 : ContinuousOn (fun z : ℂ => (z, (0 : ℝ))) halfPlaneSet := by fun_prop
  have h1 : ContinuousOn ((fun q : ℂ × ℝ => fromHalfPlane q.1 q.2) ∘ fun z => (z, (0 : ℝ)))
      halfPlaneSet := h0.comp h00 fun z hz => ⟨hz, mem_univ _⟩
  have h2 : ContinuousOn (pointAt false) (stripSet false) :=
    (contMDiffOn_pointAt false).continuousOn
  have h3 : ContinuousOn
      (pointAt false ∘ (fun q : ℂ × ℝ => fromHalfPlane q.1 q.2) ∘ fun z => (z, (0 : ℝ)))
      halfPlaneSet :=
    h2.comp h1 fun z hz => (fromHalfPlane_spec hz 0).1
  exact continuous_fst.comp_continuousOn h3

lemma isBoundaryPoint_surfacePoint {z : ℂ} (hz : z ∈ halfPlaneSet) (h : z.im = 0) :
    (𝓡∂ 2).IsBoundaryPoint (surfacePoint z) :=
  (isBoundaryPoint_iff (q := (surfacePoint z, (0 : ℝ)))).2
    ((im_eq_zero_iff_level (coordAt_mem _)).1 (by rwa [toHalfPlane_surfacePoint hz]))

/-! ### Bands given by systems of arcs -/

/-- The curves in the strip of arcs in the half plane with heights and lengths of vertical
vectors. -/
def halfPlaneBand (u : Fin m → ℝ → ℂ) (h k : Fin m → ℝ → ℝ) :
    Fin 0 ⊕ Fin m → ℝ → Spot × Spot :=
  Sum.elim (fun i => i.elim0) fun i t => (fromHalfPlane (u i t) (h i t), (0, 0, k i t))

/-- The conditions on a system of arcs with heights to give a tangle of the model triangle. -/
structure IsHalfPlaneData (u : Fin m → ℝ → ℂ) (h : Fin m → ℝ → ℝ) : Prop where
  system : IsArcSystem u
  end_ne : ∀ (i : Fin m) (e : Bool), (u i (endTime e)).re ≠ 0 ∧ (u i (endTime e)).re ≠ -1
  smooth : ∀ i, ContDiffOn ℝ ∞ (h i) (Icc 0 1)
  mem : ∀ i, MapsTo (h i) (Icc 0 1) (Ioo 0 1)
  height_ne : ∀ p q : Fin m × Bool, p ≠ q →
    halfPlaneSide (u p.1 (endTime p.2)).re = halfPlaneSide (u q.1 (endTime q.2)).re →
    h p.1 (endTime p.2) ≠ h q.1 (endTime q.2)

namespace IsHalfPlaneData

variable {u : Fin m → ℝ → ℂ} {h : Fin m → ℝ → ℝ}

lemma im_end (hd : IsHalfPlaneData u h) (i : Fin m) (e : Bool) : (u i (endTime e)).im = 0 := by
  cases e
  exacts [(hd.system.arc i).im_zero, (hd.system.arc i).im_one]

lemma mem_halfPlaneSet (hd : IsHalfPlaneData u h) (i : Fin m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    u i t ∈ halfPlaneSet := by
  have hend : ∀ e : Bool, u i (endTime e) ∈ halfPlaneSet := fun e => by
    refine ⟨(hd.im_end i e).ge, fun h0 => ?_, fun h0 => ?_⟩ <;>
      have := congrArg Complex.re h0
    · exact (hd.end_ne i e).1 (by simpa using this)
    · exact (hd.end_ne i e).2 (by simpa using this)
  rcases ht.1.eq_or_lt with r | r
  · simpa [endTime, ← r] using hend false
  rcases ht.2.eq_or_lt with r' | r'
  · simpa [endTime, r'] using hend true
  have hp := (hd.system.arc i).im_pos t ⟨r, r'⟩
  exact ⟨hp.le, fun h0 => by simp [h0] at hp, fun h0 => by simp [h0] at hp⟩

/-- Arcs in the half plane with heights and positive vertical lengths form a band. -/
theorem isBand (hd : IsHalfPlaneData u h) {k : Fin m → ℝ → ℝ}
    (hk : ∀ i, ContDiffOn ℝ ∞ (k i) (Icc 0 1)) (hk0 : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, 0 < k i t) :
    IsBand false (halfPlaneBand u h k) := by
  have hus : ∀ i, ContDiffOn ℝ ∞ (u i) (Icc 0 1) := fun i =>
    fun t ht => ((hd.system.arc i).contDiffAt ht).contDiffWithinAt
  have hpos : ∀ i, ContDiffOn ℝ ∞ (fun t => fromHalfPlane (u i t) (h i t)) (Icc 0 1) := fun i =>
    contDiffOn_fromHalfPlane.comp ((hus i).prodMk (hd.smooth i))
      fun t ht => ⟨hd.mem_halfPlaneSet i ht, mem_univ _⟩
  have hto : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, toHalfPlane (fromHalfPlane (u i t) (h i t)) = u i t :=
    fun i t ht => (fromHalfPlane_spec (hd.mem_halfPlaneSet i ht) _).2
  have hmem : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, fromHalfPlane (u i t) (h i t) ∈ stripSet false :=
    fun i t ht => (fromHalfPlane_spec (hd.mem_halfPlaneSet i ht) _).1
  -- the velocity in the half plane
  have hvel : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      deriv (u i) t = u i t * (π * ((derivWithin (fun s => fromHalfPlane (u i s) (h i s))
        (Icc 0 1) t).2.1 + (derivWithin (fun s => fromHalfPlane (u i s) (h i s))
        (Icc 0 1) t).1 * I)) := fun i t ht => by
    have hd' := ((hpos i t ht).differentiableWithinAt (by simp)).hasDerivWithinAt
    refine (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _
      ((hd.system.arc i).hasDerivAt ht).hasDerivWithinAt ?_
    have h4 := hasDerivWithinAt_toHalfPlane hd'
    rw [hto i t ht] at h4
    exact h4.congr (fun s hs => (hto i s hs).symm) (hto i t ht).symm
  have hends : ∀ i (e : Bool), (fromHalfPlane (u i (endTime e)) (h i (endTime e))).1 = 0 ∨
      (fromHalfPlane (u i (endTime e)) (h i (endTime e))).1 = 1 := fun i e =>
    (im_eq_zero_iff_level (hmem i _ (endTime_mem e))).1 (by
      rw [hto i _ (endTime_mem e)]; exact hd.im_end i e)
  exact
    { smooth := fun l => by
        rcases l with i | i
        · exact i.elim0
        · exact (hpos i).prodMk (contDiffOn_const.prodMk (contDiffOn_const.prodMk (hk i)))
      periodic := fun i => i.elim0
      mem := fun l t ht => by
        rcases l with i | i
        · exact i.elim0
        · exact hmem i t ht
      height := fun l t ht => by
        rcases l with i | i
        · exact i.elim0
        · exact hd.mem i ht
      loop_interior := fun i => i.elim0
      arc_interior := fun i t ht => by
        show (fromHalfPlane (u i t) (h i t)).1 ∈ _
        have ht' := Ioo_subset_Icc_self ht
        have hne : ¬((fromHalfPlane (u i t) (h i t)).1 = 0 ∨ (fromHalfPlane (u i t) (h i t)).1 = 1) := by
          rw [← im_eq_zero_iff_level (hmem i t ht'), hto i t ht']
          exact ((hd.system.arc i).im_pos t ht).ne'
        push Not at hne
        exact ⟨(hmem i t ht').1.1.lt_of_ne' hne.1, (hmem i t ht').1.2.lt_of_ne hne.2⟩
      ends := hends
      injective := fun a b s hs t ht e => by
        rcases a with i | i
        · exact i.elim0
        rcases b with j | j
        · exact j.elim0
        have e' : u i s = u j t := by
          rw [← hto i s hs, ← hto j t ht]
          exact congrArg toHalfPlane e
        rcases eq_or_ne i j with rfl | hij
        · exact ⟨rfl, .inl ((hd.system.arc i).injOn hs ht e')⟩
        · exact absurd (mem_image_of_mem _ ht) (e' ▸ disjoint_left.1 (hd.system.disjoint hij)
            (mem_image_of_mem _ hs))
      independent := fun l t ht => by
        rcases l with i | i
        · exact i.elim0
        refine LinearIndependent.pair_iff.2 fun r s e => ?_
        simp only [halfPlaneBand, Sum.elim_inr, dom, Prod.smul_def, smul_eq_mul, mul_zero,
          Prod.mk_eq_zero, Prod.mk_add_mk, add_zero] at e
        have hv := hvel i t ht
        have hr : r = 0 := by
          by_contra hr
          have e1 := (mul_eq_zero.1 e.1).resolve_left hr
          have e2 := (mul_eq_zero.1 e.2.1).resolve_left hr
          rw [e1, e2] at hv
          exact (hd.system.arc i).deriv_ne t ht (hv.trans (by simp))
        refine ⟨hr, ?_⟩
        have e3 := e.2.2
        rw [hr, zero_mul, zero_add] at e3
        exact (mul_eq_zero.1 e3).resolve_right (hk0 i t ht).ne'
      transverse := fun i e hx => by
        have hv := hvel i (endTime e) (endTime_mem e)
        simp only [halfPlaneBand, Sum.elim_inr] at hx
        rw [hx] at hv
        have hi : (deriv (u i) (endTime e)).im = 0 := by
          rw [hv, mul_im, hd.im_end i e]
          simp
        cases e
        exacts [(hd.system.arc i).transverse_zero hi, (hd.system.arc i).transverse_one hi]
      vertical := fun i e => ⟨k i (endTime e), hk0 i _ (endTime_mem e), rfl⟩
      ends_ne := fun p q hpq hs => by
        refine hd.height_ne p q hpq ?_
        have := (sameEdge_iff (hmem p.1 _ (endTime_mem p.2)) (hmem q.1 _ (endTime_mem q.2))
          (hends p.1 p.2) (hends q.1 q.2)).1 hs
        rwa [hto p.1 _ (endTime_mem p.2), hto q.1 _ (endTime_mem q.2)] at this }

/-- The tangle of arcs in the half plane with heights, with unit vertical vectors. -/
def tangle (hd : IsHalfPlaneData u h) : Tangle (surface false).punctured :=
  (hd.isBand (k := fun _ _ => 1) (fun _ => contDiffOn_const) fun _ _ _ => one_pos).tangle

end IsHalfPlaneData

/-- Up to numbering and direction of the arcs, a smooth family of bands between two stated
tangles without loops is an isotopy when the signs travel with the ends. -/
theorem isIsotopic_of_bandFamily {α β : StatedTangle (surface false).punctured}
    (hα : α.numLoops = 0) (hβ : β.numLoops = 0) (σ : Fin α.numArcs ≃ Fin β.numArcs)
    (r : Fin α.numArcs → Bool) (F : ℝ → Fin 0 ⊕ Fin α.numArcs → ℝ → Spot × Spot)
    (hF : ∀ i, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => F q.1 (.inr i) q.2) (univ ×ˢ Icc 0 1))
    (hB : ∀ s, IsBand false (F s))
    (h0 : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, F 0 (.inr i) t = frameCoord false (α.arc i t))
    (h1 : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      F 1 (.inr i) t = frameCoord false (β.arc (σ i) (if r i then 1 - t else t)))
    (hs : ∀ i b, β.state (σ i, xor (r i) b) = α.state (i, b)) : α.IsIsotopic β := by
  obtain ⟨⟨nl, na, l, a, hb⟩, st⟩ := α
  obtain ⟨⟨nl', na', l', a', hb'⟩, st'⟩ := β
  dsimp only at hα hβ
  subst hα hβ
  exact .rel _ _ ⟨σ, r, ⟨Equiv.refl _, fun _ => false,
    fun i q => frameOf false (F q.1 (.inl i) q.2), fun i q => frameOf false (F q.1 (.inr i) q.2),
    fun i => i.elim0,
    fun i => contMDiffOn_frameOf_comp (hF i) fun q hq => (hB q.1).mem (.inr i) q.2 hq.2,
    fun s => (hB s).isTangleBand, fun i => i.elim0,
    fun i t ht => (congrArg (frameOf false) (h0 i t ht)).trans (frameOf_frameCoord _),
    fun i => i.elim0,
    fun i t ht => (congrArg (frameOf false) (h1 i t ht)).trans (frameOf_frameCoord _)⟩, hs⟩

/-- The coordinates of the arcs of the tangle of arcs with heights. -/
lemma IsHalfPlaneData.frameCoord_arc {u : Fin m → ℝ → ℂ} {h : Fin m → ℝ → ℝ}
    (hd : IsHalfPlaneData u h) (i : Fin m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    frameCoord false (hd.tangle.arc i t) = halfPlaneBand u h (fun _ _ => 1) (.inr i) t :=
  frameCoord_frameOf (fromHalfPlane_spec (hd.mem_halfPlaneSet i ht) _).1

/-- A smooth family of arcs with heights gives an isotopy. -/
theorem isIsotopic_of_halfPlaneFamily {u u' : Fin m → ℝ → ℂ} {h h' : Fin m → ℝ → ℝ}
    (hd : IsHalfPlaneData u h) (hd' : IsHalfPlaneData u' h') (U : ℝ → Fin m → ℝ → ℂ)
    (H : ℝ → Fin m → ℝ → ℝ)
    (hU : ∀ i, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => U q.1 i q.2) (univ ×ˢ Icc 0 1))
    (hH : ∀ i, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => H q.1 i q.2) (univ ×ˢ Icc 0 1))
    (hs : ∀ s, IsHalfPlaneData (U s) (H s))
    (hU0 : ∀ i, EqOn (U 0 i) (u i) (Icc 0 1)) (hU1 : ∀ i, EqOn (U 1 i) (u' i) (Icc 0 1))
    (hH0 : ∀ i, EqOn (H 0 i) (h i) (Icc 0 1)) (hH1 : ∀ i, EqOn (H 1 i) (h' i) (Icc 0 1))
    (σ : Fin m × Bool → ℤˣ) :
    StatedTangle.IsIsotopic (⟨hd.tangle, σ⟩ : StatedTangle (surface false).punctured)
      ⟨hd'.tangle, σ⟩ := by
  refine isIsotopic_of_bandFamily (α := ⟨hd.tangle, σ⟩) (β := ⟨hd'.tangle, σ⟩) rfl rfl
    (Equiv.refl _) (fun _ => false) (fun s => halfPlaneBand (U s) (H s) fun _ _ => 1) (fun i => ?_)
    (fun s => (hs s).isBand (fun _ => contDiffOn_const) fun _ _ _ => one_pos) (fun i t ht => ?_)
    (fun i t ht => ?_) fun i b => ?_
  · exact (contDiffOn_fromHalfPlane.comp ((hU i).prodMk (hH i))
      fun q hq => ⟨(hs q.1).mem_halfPlaneSet i hq.2, mem_univ _⟩).prodMk contDiffOn_const
  · refine Eq.trans ?_ (hd.frameCoord_arc i ht).symm
    simp [halfPlaneBand, hU0 i ht, hH0 i ht]
    rfl
  · refine Eq.trans ?_ (hd'.frameCoord_arc i ht).symm
    simp [halfPlaneBand, hU1 i ht, hH1 i ht]
    rfl
  · cases b <;> rfl

/-- Deforming the arcs with fixed ends gives an isotopy. -/
theorem isIsotopic_of_reflTransGen {u v : Fin m → ℝ → ℂ} {h : Fin m → ℝ → ℝ}
    (hd : IsHalfPlaneData u h) (huv : Relation.ReflTransGen ArcFamily u v) :
    ∃ hv : IsHalfPlaneData v h, ∀ σ : Fin m × Bool → ℤˣ,
      StatedTangle.IsIsotopic (⟨hd.tangle, σ⟩ : StatedTangle (surface false).punctured)
        ⟨hv.tangle, σ⟩ := by
  induction huv with
  | refl => exact ⟨hd, fun _ => Relation.EqvGen.refl _⟩
  | @tail w v _ hwv ih =>
    obtain ⟨hw, hiso⟩ := ih
    obtain ⟨F, hF, hsys, hends, h0, h1⟩ := hwv
    have hdata : ∀ s, IsHalfPlaneData (F s) h := fun s => by
      have he : ∀ i (e : Bool), F s i (endTime e) = w i (endTime e) := fun i e => by
        cases e
        exacts [(hends s i).1, (hends s i).2]
      exact ⟨hsys s, fun i e => by rw [he]; exact hw.end_ne i e, hw.smooth, hw.mem,
        fun p q hpq e => hw.height_ne p q hpq (by rwa [he, he] at e)⟩
    obtain rfl := h1
    exact ⟨hdata 1, fun σ => (hiso σ).trans _ _ _ (isIsotopic_of_halfPlaneFamily hw (hdata 1) F
      (fun _ => h) hF (fun i => (hw.smooth i).comp contDiff_snd.contDiffOn fun q hq => hq.2) hdata
      h0 (fun _ => eqOn_refl _ _) (fun _ => eqOn_refl _ _) (fun _ => eqOn_refl _ _) σ)⟩

/-- An embedded diagram without loops comes, up to isotopy, from arcs in the half plane with
heights; these lie over the arcs. -/
theorem exists_halfPlaneBand {T : Tangle (surface false).punctured} (hT : T.IsEmbeddedDiagram)
    (h0 : T.numLoops = 0) :
    ∃ (u : Fin T.numArcs → ℝ → ℂ) (h : Fin T.numArcs → ℝ → ℝ) (hd : IsHalfPlaneData u h),
      (∀ σ : T.End → ℤˣ, StatedTangle.IsIsotopic ⟨T, σ⟩
        (⟨hd.tangle, σ⟩ : StatedTangle (surface false).punctured)) ∧
      ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
        u i t = toHalfPlane (coordAt false (T.arc i t).proj) ∧ h i t = (T.arc i t).height := by
  set B := bandOf T
  have hB : IsBand false B := isBand_bandOf T
  set P : Fin T.numArcs → ℝ → Spot := fun i t => coordAt false (T.arc i t).proj
  have hPs : ∀ i, ContDiffOn ℝ ∞ (P i) (Icc 0 1) := fun i => (hB.smooth (.inr i)).fst
  choose u hus hue using fun i =>
    exists_contDiff_eqOn_Icc zero_lt_one (contDiff_toHalfPlane.comp_contDiffOn (hPs i))
  set h : Fin T.numArcs → ℝ → ℝ := fun i t => (P i t).2.2
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hd : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (u i) t = toHalfPlane (P i t) *
      (π * ((derivWithin (P i) (Icc 0 1) t).2.1 + (derivWithin (P i) (Icc 0 1) t).1 * I)) :=
    fun i t ht => by
    exact (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _
      ((hus i).differentiable (by simp) t).hasDerivAt.hasDerivWithinAt
      ((hasDerivWithinAt_toHalfPlane
        ((hPs i t ht).differentiableWithinAt (by simp)).hasDerivWithinAt).congr
        (fun s hs => hue i hs) (hue i ht))
  have him : ∀ i (e : Bool), (u i (endTime e)).im = 0 := fun i e => by
    rw [hue i (endTime_mem e)]
    exact (im_eq_zero_iff_level (coordAt_mem _)).2 (hB.ends i e)
  have htr : ∀ i (e : Bool), (deriv (u i) (endTime e)).im ≠ 0 := fun i e he => by
    refine hB.transverse i e (by_contra fun hx => ?_)
    rw [hd i _ (endTime_mem e), mul_im, (im_eq_zero_iff_level (coordAt_mem _)).2 (hB.ends i e)] at he
    simp only [mul_im, ofReal_re, ofReal_im, add_im, mul_re, I_re, I_im, add_re] at he
    simp only [mul_zero, zero_mul, add_zero, mul_one, zero_add, sub_zero, mul_eq_zero] at he
    rcases he with he | he | he
    · have h1 := im_eq_zero_iff_level (coordAt_mem (T.arc i (endTime e)).proj)
      exact exp_ne_zero _ (Complex.ext he (h1.2 (hB.ends i e)) :
        toHalfPlane (P i (endTime e)) = 0)
    · exact Real.pi_ne_zero he
    · exact hx he
  have hinj : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, u i s = u j t → i = j ∧ s = t :=
    fun i j s hs t ht e => by
    refine hT.2.2.2.2 i j s hs t ht (fst_eq_of_toHalfPlane_eq ?_)
    rwa [hue i hs, hue j ht] at e
  have hsys : IsArcSystem u := by
    refine ⟨fun i => ⟨⟨univ, isOpen_univ, subset_univ _, (hus i).contDiffOn⟩, fun t ht e => ?_,
      fun s hs t ht e => (hinj i i s hs t ht e).2, fun t ht => ?_, ?_, ?_, ?_, ?_⟩,
      fun i j hij => disjoint_left.2 ?_⟩
    · obtain ⟨c, hc, hv⟩ := hT.2.1 i t ht
      have hvec : (B (.inr i) t).2 = (0, 0, c) := by
        show coordDeriv false (T.arc i t).proj (T.arc i t).2 = _
        rw [show (T.arc i t).2 = (0, c) from hv, coordDeriv_vertical]
      refine velocity_ne_zero (v := derivWithin (P i) (Icc 0 1) t) (w := (0, 0, c)) ⟨rfl, rfl⟩
        hc.ne' (hvec ▸ hB.independent (.inr i) t ht) ((hd i t ht).symm.trans e)
    · rw [hue i (Ioo_subset_Icc_self ht)]
      refine (toHalfPlane_mem (coordAt_mem _)).1.lt_of_ne fun e => ?_
      have := (im_eq_zero_iff_level (coordAt_mem (T.arc i t).proj)).1 e.symm
      rcases this with h | h <;>
        linarith [(hB.arc_interior i t ht).1, (hB.arc_interior i t ht).2,
          show (coordAt false (T.arc i t).proj).1 = (B (.inr i) t).1.1 from rfl]
    · exact him i false
    · exact him i true
    · exact htr i false
    · exact htr i true
    · rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, e⟩
      exact hij (hinj i j s hs t ht e.symm).1
  have hdata : IsHalfPlaneData u h := by
    refine ⟨hsys, fun i e => ?_, fun i => (hPs i).snd.snd, fun i t ht => hB.height (.inr i) t ht,
      fun p q hpq e => hB.ends_ne p q hpq ?_⟩
    · have hm := toHalfPlane_mem (coordAt_mem (b := false) (T.arc i (endTime e)).proj)
      rw [← show u i (endTime e) = toHalfPlane (coordAt false (T.arc i (endTime e)).proj) from
        hue i (endTime_mem e)] at hm
      exact ⟨fun e0 => hm.2.1 (Complex.ext e0 (him i e)),
        fun e0 => hm.2.2 (Complex.ext (e0.trans (by simp)) (by simp [him i e]))⟩
    · refine (sameEdge_iff (coordAt_mem _) (coordAt_mem _) (hB.ends p.1 p.2) (hB.ends q.1 q.2)).2 ?_
      rwa [hue p.1 (endTime_mem p.2), hue q.1 (endTime_mem q.2)] at e
  refine ⟨u, h, hdata, ?_, fun i t ht => ⟨hue i ht, rfl⟩⟩
  -- the lengths of the vertical vectors become one
  set c : Fin T.numArcs → ℝ → ℝ := fun i t => (B (.inr i) t).2.2.2
  have hc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, 0 < c i t ∧ B (.inr i) t =
      (fromHalfPlane (u i t) (h i t), (0, 0, c i t)) := fun i t ht => by
    obtain ⟨a, ha, hv⟩ := hT.2.1 i t ht
    have hvec : (B (.inr i) t).2 = (0, 0, a) := by
      show coordDeriv false (T.arc i t).proj (T.arc i t).2 = _
      rw [show (T.arc i t).2 = (0, a) from hv, coordDeriv_vertical]
    refine ⟨by simp only [c, hvec]; exact ha, Prod.ext ?_ (by simp only [c, hvec])⟩
    rw [hue i ht]
    exact (fromHalfPlane_toHalfPlane (coordAt_mem _)).symm
  have hcs : ∀ i, ContDiffOn ℝ ∞ (c i) (Icc 0 1) := fun i => (hB.smooth (.inr i)).snd.snd.snd
  let β := Real.smoothTransition
  intro σ
  refine isIsotopic_of_bandFamily (α := ⟨T, σ⟩) (β := ⟨hdata.tangle, σ⟩) h0 rfl (Equiv.refl _)
    (fun _ => false) (fun s => halfPlaneBand u h fun i t => (1 - β s) * c i t + β s) (fun i => ?_)
    (fun s => hdata.isBand (fun i => (contDiffOn_const.mul (hcs i)).add contDiffOn_const)
      fun i t ht => ?_) (fun i t ht => ?_) (fun i t ht => ?_) fun i b => ?_
  · have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => (β q.1 : ℝ)) (univ ×ˢ Icc 0 1) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).contDiffOn
    exact ((contDiffOn_fromHalfPlane.comp ((hus i).contDiffOn.prodMk (hdata.smooth i))
        fun t ht => ⟨hdata.mem_halfPlaneSet i ht, mem_univ _⟩).comp contDiff_snd.contDiffOn
          fun q hq => hq.2).prodMk (contDiffOn_const.prodMk (contDiffOn_const.prodMk
        (((contDiffOn_const.sub h1).mul ((hcs i).comp contDiff_snd.contDiffOn
          fun q hq => hq.2)).add h1)))
  · rcases (Real.smoothTransition.nonneg s).eq_or_lt with h | h
    · simp [β, ← h, (hc i t ht).1]
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one s)) (hc i t ht).1.le) h
  · exact Eq.trans (by simp [halfPlaneBand, β]) (hc i t ht).2.symm
  · refine Eq.trans ?_ (hdata.frameCoord_arc i ht).symm
    simp [halfPlaneBand, β]
  · cases b <;> rfl

end Canon.Skein.StripModel
