import Canon.Other.Proofs.Lemmas.Analysis.SimpleZeroRatio
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.Band
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Quarters
import Canon.Other.Proofs.Skein.Curves
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Bands across the holes of the standard surface

The vertical plane over the centre of a hole cuts the surface in two closed curves, one on each
side of the axis, from the hole to the rim. Near the hole and near the rim the profile is the
product of a positive smooth function and of the factor of that circle, so the parallel sections
are ellipses up to a positive smooth stretch, and a band about either curve has a closed form.

## Main definitions

* `Canon.StandardSurface.arcBand`: the band across a hole on a side of the axis.
* `Canon.StandardSurface.arcCurve`: its core.

## Main results

* `Canon.StandardSurface.isAnnularBand_arcBand`: it is a band.
-/

noncomputable section

open Set Filter Function
open scoped Topology Manifold ContDiff

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g k : ℕ} {s : Bool}

/-- Near a circle the profile is a positive smooth multiple of the factor of the circle. -/
theorem exists_collarRatio :
    ∃ K : ℝ → ℝ, ContDiff ℝ ∞ K ∧ (∀ t, 0 < K t) ∧ ∀ t, K t * t = edge - bump (1 - 2 * t) := by
  have hf : ContDiff ℝ ∞ fun t : ℝ => edge - bump (1 - 2 * t) :=
    contDiff_const.sub (contDiff_bump.comp (by fun_prop))
  have hd : HasDerivAt (fun t : ℝ => edge - bump (1 - 2 * t)) (2 * deriv bump 1) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).const_sub 1
    have hb : HasDerivAt bump (deriv bump 1) (1 - 2 * 0) := by
      simpa using ((contDiff_bump.differentiable (by simp)) (1 : ℝ)).hasDerivAt
    simpa [mul_comm] using (hb.comp (0 : ℝ) h1).const_sub edge
  have hsign : ∀ t ∈ (univ : Set ℝ), t ≠ 0 → 0 < (edge - bump (1 - 2 * t)) / t := fun t _ ht => by
    rcases lt_or_gt_of_ne ht with h | h
    · refine div_pos_of_neg_of_neg (sub_neg.2 ?_) h
      exact strictMonoOn_bump (mem_Ici.2 zero_le_one) (mem_Ici.2 (by linarith)) (by linarith)
    · refine div_pos (sub_pos.2 ?_) h
      rcases le_or_gt (1 - 2 * t) 0 with h' | h'
      · rw [bump_of_nonpos h']; exact edge_pos
      · exact strictMonoOn_bump (mem_Ici.2 h'.le) (mem_Ici.2 zero_le_one) (by linarith)
  obtain ⟨K, hK, hpos, he⟩ := exists_pos_ratio isOpen_univ hf.contDiffOn contDiffOn_id hsign
    fun t _ ht => by
      rw [show t = 0 from ht, hd.deriv, deriv_id, div_one]
      exact ⟨by simp [edge], mul_pos two_pos (deriv_bump_pos one_pos)⟩
  exact ⟨K, contDiffOn_univ.1 hK, fun t => hpos t trivial, fun t => he t trivial⟩

/-- The ratio of the profile near a circle to the factor of the circle. -/
def collarRatio : ℝ → ℝ := exists_collarRatio.choose

/-- The ratio is smooth, positive, and has this product with the factor. -/
theorem collarRatio_spec :
    ContDiff ℝ ∞ collarRatio ∧ (∀ t, 0 < collarRatio t) ∧
      ∀ t, collarRatio t * t = edge - bump (1 - 2 * t) :=
  exists_collarRatio.choose_spec

/-- The centre of the `k`-th hole on the axis. -/
def holeAbscissa (k : ℕ) : ℝ := 3 * ((k : ℝ) + 1)

/-- The ordinate of the edge of the `k`-th hole over an abscissa. -/
def holeEdge (k : ℕ) (x : ℝ) : ℝ := √(1 - (x - holeAbscissa k) ^ 2)

/-- The ordinates of the two circles over the abscissae of a hole. -/
theorem holeEdge_lt_rim (hk : k < g) {x : ℝ} (hx : |x - holeAbscissa k| < 1 / 2) :
    0 < holeEdge k x ∧ holeEdge k x < rim g x ∧ 0 < 1 - (x - holeAbscissa k) ^ 2 ∧
      0 < (3 * (g : ℝ) + 2) ^ 2 - x ^ 2 := by
  have hk' : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  obtain ⟨h1, h2⟩ := abs_lt.1 hx
  simp only [holeAbscissa] at h1 h2
  have h3 : (x - holeAbscissa k) ^ 2 < 1 / 4 := by
    have := sq_lt_sq' (abs_lt.1 hx).1 (abs_lt.1 hx).2; norm_num at this ⊢; exact this
  have h4 : 1 < (3 * (g : ℝ) + 2) ^ 2 - x ^ 2 := by nlinarith
  exact ⟨Real.sqrt_pos.2 (by linarith), Real.sqrt_lt_sqrt (by linarith) (by
    nlinarith [sq_nonneg (x - holeAbscissa k)]), by linarith, by linarith⟩

/-- Away from the other holes the profile is the product of the collars of one hole and of the
rim. -/
theorem profile_eq_collar_mul {q : Space} (k : Fin g)
    (hfar : ∀ l, l ≠ k → 1 / 2 ≤ factor g (some l) q) :
    profile g q = (edge - bump (1 - 2 * factor g (some k) q)) *
      (edge - bump (1 - 2 * factor g none q)) / edge := by
  have hne := edge_pos.ne'
  rcases lt_or_ge (factor g (some k) q) (1 / 2) with h | h
  · have h' := half_le_factor (l := none) h (by simp)
    rw [profile_eq_of_factor_lt h, bump_of_nonpos (t := 1 - 2 * factor g none q) (by linarith)]
    field_simp
    ring
  · rw [bump_of_nonpos (t := 1 - 2 * factor g (some k) q) (by linarith)]
    rcases lt_or_ge (factor g none q) (1 / 2) with h' | h'
    · rw [profile_eq_of_factor_lt h']
      field_simp
      ring
    · rw [profile_eq_edge fun l => ?_, bump_of_nonpos (by linarith)]
      · field_simp
        ring
      · match l with
        | none => exact h'
        | some l => exact (eq_or_ne l k).elim (fun e => e ▸ h) (hfar l)

/-- Over the abscissae of a hole the profile is the product of the collars of the hole and of
the rim. -/
theorem profile_eq_mul (hk : k < g) {x : ℝ} (hx : |x - holeAbscissa k| < 1 / 2) (y z : ℝ) :
    profile g !₂[x, y, z] =
      (edge - bump (1 - 2 * ((x - holeAbscissa k) ^ 2 + y ^ 2 - 1))) *
        (edge - bump (1 - 2 * ((3 * (g : ℝ) + 2) ^ 2 - (x ^ 2 + y ^ 2)))) / edge := by
  set q : Space := !₂[x, y, z]
  have e1 : factor g (some ⟨k, hk⟩) q = (x - holeAbscissa k) ^ 2 + y ^ 2 - 1 := by
    simp [factor, q, holeAbscissa]
  have e2 : factor g none q = (3 * (g : ℝ) + 2) ^ 2 - (x ^ 2 + y ^ 2) := by simp [factor, q]
  have hfar : ∀ l : Fin g, l ≠ ⟨k, hk⟩ → 1 / 2 ≤ factor g (some l) q := fun l hl => by
    have hne : ((l : ℕ) : ℤ) - k ≠ 0 := by
      have : (l : ℕ) ≠ k := fun e => hl (Fin.ext e)
      omega
    have h1 : (1 : ℝ) ≤ |((l : ℕ) : ℝ) - k| := by exact_mod_cast Int.one_le_abs hne
    simp only [holeAbscissa] at hx
    have h2 : 5 / 2 ≤ |x - 3 * (((l : ℕ) : ℝ) + 1)| := by
      calc (5 / 2 : ℝ) ≤ 3 * |((l : ℕ) : ℝ) - k| - |x - 3 * ((k : ℝ) + 1)| := by linarith
        _ = |3 * (((l : ℕ) : ℝ) - k)| - |x - 3 * ((k : ℝ) + 1)| := by rw [abs_mul]; norm_num
        _ ≤ |3 * (((l : ℕ) : ℝ) - k) - (x - 3 * ((k : ℝ) + 1))| := abs_sub_abs_le_abs_sub _ _
        _ = |x - 3 * (((l : ℕ) : ℝ) + 1)| := by rw [← abs_neg]; ring_nf
    have h3 : 25 / 4 ≤ (x - 3 * (((l : ℕ) : ℝ) + 1)) ^ 2 := by
      rw [← sq_abs]; nlinarith
    simp [factor, q]
    nlinarith [sq_nonneg y]
  rw [profile_eq_collar_mul ⟨k, hk⟩ hfar, e1, e2]

variable (g k)

/-- The stretch of the heights over the abscissae of a hole. -/
def arcStretch (w : ℝ × ℝ) : ℝ :=
  (w.2 + holeEdge k w.1) * (rim g w.1 + w.2) *
    (collarRatio ((w.1 - holeAbscissa k) ^ 2 + w.2 ^ 2 - 1) *
      collarRatio ((3 * (g : ℝ) + 2) ^ 2 - (w.1 ^ 2 + w.2 ^ 2))) / edge

/-- The middle ordinate between a hole and the rim. -/
def arcMiddle (x : ℝ) : ℝ := (holeEdge k x + rim g x) / 2

/-- Half the distance between a hole and the rim along a parallel to the second axis. -/
def arcRadius (x : ℝ) : ℝ := (rim g x - holeEdge k x) / 2

/-- The abscissa of a point of the band across a hole. -/
def arcAbscissa (t : ℝ) : ℝ := holeAbscissa k + Real.arctan t / Real.pi

/-- The horizontal coordinates of a point of the band on the positive side. -/
def arcPlane (u : ℝ × ℝ) : ℝ × ℝ :=
  (arcAbscissa k u.2, arcMiddle g k (arcAbscissa k u.2) +
    arcRadius g k (arcAbscissa k u.2) * Real.cos (2 * Real.pi * u.1))

/-- The point of space of the band across a hole on a side of the axis. -/
def arcPoint (s : Bool) (u : ℝ × ℝ) : Space :=
  !₂[(arcPlane g k u).1, sign s * (arcPlane g k u).2,
    arcRadius g k (arcAbscissa k u.2) * Real.sin (2 * Real.pi * u.1) *
      √(arcStretch g k (arcPlane g k u))]

/-- The band across a hole on a side of the axis. -/
def arcBand (s : Bool) (u : ℝ × ℝ) : Surface g := ofPoint (base g) (arcPoint g k s u)

variable {g k}

/-- The abscissae of the band are near the centre. -/
theorem abs_arcAbscissa (t : ℝ) : |arcAbscissa k t - holeAbscissa k| < 1 / 2 := by
  rw [arcAbscissa, add_sub_cancel_left, abs_div, abs_of_pos Real.pi_pos,
    div_lt_iff₀ Real.pi_pos, abs_lt]
  constructor <;> linarith [Real.neg_pi_div_two_lt_arctan t, Real.arctan_lt_pi_div_two t]

/-- The ordinates of the band are between the hole and the rim. -/
theorem arcPlane_mem (hk : k < g) (u : ℝ × ℝ) :
    (arcPlane g k u).2 ∈ Icc (holeEdge k (arcAbscissa k u.2)) (rim g (arcAbscissa k u.2)) ∧
      0 < (arcPlane g k u).2 ∧ 0 < arcRadius g k (arcAbscissa k u.2) ∧
      0 < arcStretch g k (arcPlane g k u) := by
  obtain ⟨ha, hab, -, -⟩ := holeEdge_lt_rim hk (abs_arcAbscissa (k := k) u.2)
  have hr : 0 < arcRadius g k (arcAbscissa k u.2) := by unfold arcRadius; linarith
  have h1 := Real.neg_one_le_cos (2 * Real.pi * u.1)
  have h2 := Real.cos_le_one (2 * Real.pi * u.1)
  have hy : (arcPlane g k u).2 ∈ Icc (holeEdge k (arcAbscissa k u.2))
      (rim g (arcAbscissa k u.2)) := by
    constructor <;> simp only [arcPlane, arcMiddle, arcRadius] <;> nlinarith
  refine ⟨hy, ha.trans_le hy.1, hr, div_pos (mul_pos (mul_pos ?_ ?_) (mul_pos
    (collarRatio_spec.2.1 _) (collarRatio_spec.2.1 _))) edge_pos⟩
  · show 0 < (arcPlane g k u).2 + holeEdge k (arcAbscissa k u.2)
    linarith [hy.1]
  · show 0 < rim g (arcAbscissa k u.2) + (arcPlane g k u).2
    linarith [hy.1]

/-- The coordinates of a point of the band. -/
theorem incl_arcBand (hk : k < g) (s : Bool) (u : ℝ × ℝ) :
    incl (arcBand g k s u) = arcPoint g k s u := by
  refine incl_ofPoint _ ?_
  show rounded g _ = 0
  set x := arcAbscissa k u.2 with hx
  set y := (arcPlane g k u).2 with hy
  obtain ⟨ha, hab, hA, hB⟩ := holeEdge_lt_rim hk (abs_arcAbscissa (k := k) u.2)
  have he := edge_pos.ne'
  have e1 : (x - holeAbscissa k) ^ 2 + y ^ 2 - 1 = (y - holeEdge k x) * (y + holeEdge k x) := by
    have : holeEdge k x ^ 2 = 1 - (x - holeAbscissa k) ^ 2 := Real.sq_sqrt hA.le
    linear_combination this
  have e2 : (3 * (g : ℝ) + 2) ^ 2 - (x ^ 2 + y ^ 2) = (rim g x - y) * (rim g x + y) := by
    have : rim g x ^ 2 = (3 * (g : ℝ) + 2) ^ 2 - x ^ 2 := Real.sq_sqrt hB.le
    linear_combination -this
  have e3 : y = arcMiddle g k x + arcRadius g k x * Real.cos (2 * Real.pi * u.1) := rfl
  have e4 : (arcPlane g k u).1 = x := rfl
  rw [rounded, profile_congr (q' := !₂[x, sign s * y, 0]) (by simp [arcPoint, ← hy, e4])
    (by simp [arcPoint, ← hy, e4]), profile_eq_mul hk (abs_arcAbscissa u.2), mul_pow (sign s) y,
    sign_sq, one_mul, ← collarRatio_spec.2.2, ← collarRatio_spec.2.2]
  simp [arcPoint, mul_pow, Real.sq_sqrt (arcPlane_mem hk u).2.2.2.le]
  rw [arcStretch, e4, ← hy, e1, e2, ← hx]
  have e5 : (y - holeEdge k x) * (rim g x - y) =
      arcRadius g k x ^ 2 * Real.sin (2 * Real.pi * u.1) ^ 2 := by
    rw [e3, arcRadius, arcMiddle]
    linear_combination -((rim g x - holeEdge k x) / 2) ^ 2 *
      Real.sin_sq_add_cos_sq (2 * Real.pi * u.1)
  field_simp
  linear_combination (rim g x + y) * (y + holeEdge k x) *
    collarRatio ((y - holeEdge k x) * (y + holeEdge k x)) *
    collarRatio ((rim g x - y) * (rim g x + y)) * e5

/-- The band is smooth. -/
theorem contDiff_arcPoint (hk : k < g) (s : Bool) : ContDiff ℝ ∞ (arcPoint g k s) := by
  have hK := collarRatio_spec.1
  have hx : ContDiff ℝ ∞ fun u : ℝ × ℝ => arcAbscissa k u.2 :=
    contDiff_const.add (((Real.contDiff_arctan (n := ∞)).comp contDiff_snd).div_const _)
  have hA : ContDiff ℝ ∞ fun u : ℝ × ℝ => holeEdge k (arcAbscissa k u.2) :=
    contDiff_iff_contDiffAt.2 fun u => ((contDiff_const.sub ((hx.sub contDiff_const).pow 2)
      ).contDiffAt (x := u)).sqrt (holeEdge_lt_rim hk (abs_arcAbscissa u.2)).2.2.1.ne'
  have hB : ContDiff ℝ ∞ fun u : ℝ × ℝ => rim g (arcAbscissa k u.2) :=
    contDiff_iff_contDiffAt.2 fun u => ((contDiff_const.sub (hx.pow 2)).contDiffAt (x := u)).sqrt
      (holeEdge_lt_rim hk (abs_arcAbscissa u.2)).2.2.2.ne'
  have hy : ContDiff ℝ ∞ fun u => (arcPlane g k u).2 :=
    ((hA.add hB).div_const _).add (((hB.sub hA).div_const _).mul
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)))
  have hS : ContDiff ℝ ∞ fun u => arcStretch g k (arcPlane g k u) := by
    simp only [arcStretch, arcPlane] at hy ⊢
    exact (((hy.add hA).mul (hB.add hy)).mul ((hK.comp (((hx.sub contDiff_const).pow 2).add
      (hy.pow 2) |>.sub contDiff_const)).mul (hK.comp (contDiff_const.sub
        ((hx.pow 2).add (hy.pow 2)))))).div_const _
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · simpa [arcPoint, arcPlane] using hx
  · simpa [arcPoint] using contDiff_const.mul hy
  · simpa [arcPoint, arcRadius] using (((hB.sub hA).div_const 2).mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst))).mul
      (contDiff_iff_contDiffAt.2 fun u =>
        (hS.contDiffAt (x := u)).sqrt (arcPlane_mem hk u).2.2.2.ne')

variable (g k) in
/-- The abscissa and the position on the ellipse of a point of space near a band. -/
def arcDecode (s : Bool) (q : Space) : ℝ × (ℝ × ℝ) :=
  (q 0, ((sign s * q 1 - arcMiddle g k (q 0)) / arcRadius g k (q 0),
    q 2 / (arcRadius g k (q 0) * √(arcStretch g k (q 0, sign s * q 1)))))

/-- Decoding a point of the band. -/
theorem arcDecode_arcPoint (hk : k < g) (s : Bool) (u : ℝ × ℝ) :
    arcDecode g k s (arcPoint g k s u) =
      (arcAbscissa k u.2, (Real.cos (2 * Real.pi * u.1), Real.sin (2 * Real.pi * u.1))) := by
  obtain ⟨-, -, hr, hS⟩ := arcPlane_mem hk u
  have hr' := hr.ne'
  have hS' := (Real.sqrt_pos.2 hS).ne'
  simp [arcDecode, arcPoint, ← mul_assoc]
  simp only [arcPlane] at hS' ⊢
  refine ⟨trivial, ?_, ?_⟩ <;> field_simp
  ring

/-- Decoding is smooth at the points of the band. -/
theorem contDiffAt_arcDecode (hk : k < g) (s : Bool) (u : ℝ × ℝ) :
    ContDiffAt ℝ ∞ (arcDecode g k s) (arcPoint g k s u) := by
  obtain ⟨-, -, hr, hS⟩ := arcPlane_mem hk u
  have hK := collarRatio_spec.1
  obtain ⟨-, -, hA, hB⟩ := holeEdge_lt_rim hk (abs_arcAbscissa (k := k) u.2)
  set q := arcPoint g k s u with hq
  have e0 : q 0 = arcAbscissa k u.2 := by simp [hq, arcPoint, arcPlane]
  have e1 : sign s * q 1 = (arcPlane g k u).2 := by simp [hq, arcPoint, ← mul_assoc]
  have h0 : ContDiffAt ℝ ∞ (fun q : Space => q 0) q :=
    (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).contDiff.contDiffAt
  have h1 : ContDiffAt ℝ ∞ (fun q : Space => sign s * q 1) q :=
    contDiffAt_const.mul (EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).contDiff.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun q : Space => q 2) q :=
    (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).contDiff.contDiffAt
  have ha : ContDiffAt ℝ ∞ (fun q : Space => holeEdge k (q 0)) q :=
    (contDiffAt_const.sub ((h0.sub contDiffAt_const).pow 2)).sqrt (by rw [e0]; exact hA.ne')
  have hb : ContDiffAt ℝ ∞ (fun q : Space => rim g (q 0)) q :=
    (contDiffAt_const.sub (h0.pow 2)).sqrt (by rw [e0]; exact hB.ne')
  have hR : ContDiffAt ℝ ∞ (fun q : Space => arcRadius g k (q 0)) q := (hb.sub ha).div_const 2
  have hs : ContDiffAt ℝ ∞ (fun q : Space => arcStretch g k (q 0, sign s * q 1)) q :=
    (((h1.add ha).mul (hb.add h1)).mul
      ((hK.contDiffAt.comp q (((h0.sub contDiffAt_const).pow 2).add (h1.pow 2) |>.sub
        contDiffAt_const)).mul (hK.contDiffAt.comp q (contDiffAt_const.sub
          ((h0.pow 2).add (h1.pow 2)))))).div_const _
  have hS' : arcStretch g k (q 0, sign s * q 1) ≠ 0 := by rw [e0, e1]; exact hS.ne'
  refine h0.prodMk (((h1.sub ((ha.add hb).div_const 2)).div hR ?_).prodMk
    (h2.div (hR.mul (hs.sqrt hS')) ?_))
  · rw [e0]; exact hr.ne'
  · rw [e0, e1]; exact mul_ne_zero hr.ne' (Real.sqrt_pos.2 hS).ne'

/-- Two parameters with the same point of the band differ by whole turns. -/
theorem eq_of_arcBand_eq (hk : k < g) {u v : ℝ × ℝ} :
    arcBand g k s u = arcBand g k s v → u.2 = v.2 ∧ ∃ m : ℤ, v.1 = u.1 + m := fun h => by
  have h' := congrArg (fun p => arcDecode g k s (incl p)) h
  simp only [incl_arcBand hk, arcDecode_arcPoint hk, arcAbscissa, Prod.mk.injEq, add_right_inj,
    div_left_inj' Real.pi_ne_zero] at h'
  obtain ⟨ht, hc, hs⟩ := h'
  refine ⟨Real.arctan_injective ht, ?_⟩
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  refine ⟨-m, ?_⟩
  have := Real.pi_pos
  push_cast
  nlinarith

/-- The differential of the decoded band is injective. -/
theorem injective_fderiv_arcPoint (hk : k < g) (s : Bool) (u : ℝ × ℝ) :
    Injective (fderiv ℝ (arcPoint g k s) u) := by
  have hm : HasFDerivAt (fun u : ℝ × ℝ => (arcAbscissa k u.2,
      (Real.cos (2 * Real.pi * u.1), Real.sin (2 * Real.pi * u.1))))
      (((1 / (1 + u.2 ^ 2) / Real.pi) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (((-Real.sin (2 * Real.pi * u.1) * (2 * Real.pi)) •
            ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((Real.cos (2 * Real.pi * u.1) * (2 * Real.pi)) • ContinuousLinearMap.fst ℝ ℝ ℝ))) u := by
    have ht : HasDerivAt (arcAbscissa k) (1 / (1 + u.2 ^ 2) / Real.pi) u.2 :=
      ((Real.hasDerivAt_arctan u.2).div_const Real.pi).const_add _
    have hl : HasDerivAt (fun x : ℝ => 2 * Real.pi * x) (2 * Real.pi) u.1 := by
      simpa using (hasDerivAt_id u.1).const_mul (2 * Real.pi)
    exact (ht.comp_hasFDerivAt u (hasFDerivAt_snd)).prodMk
      ((((Real.hasDerivAt_cos _).comp u.1 hl).comp_hasFDerivAt u hasFDerivAt_fst).prodMk
        (((Real.hasDerivAt_sin _).comp u.1 hl).comp_hasFDerivAt u hasFDerivAt_fst))
  have hc := ((contDiffAt_arcDecode hk s u).differentiableAt (by simp)).hasFDerivAt.comp u
    ((contDiff_arcPoint hk s).differentiable (by simp) u).hasFDerivAt
  rw [show arcDecode g k s ∘ arcPoint g k s = _ from funext (arcDecode_arcPoint hk s)] at hc
  refine Injective.of_comp (f := fderiv ℝ (arcDecode g k s) (arcPoint g k s u)) ?_
  rw [← ContinuousLinearMap.coe_comp, hc.unique hm]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  simp only [ContinuousLinearMap.prod_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, Prod.mk_eq_zero] at hv
  obtain ⟨h1, h2, h3⟩ := hv
  have := Real.pi_pos
  have hv2 : v.2 = 0 := (mul_eq_zero.1 h1).resolve_left (by positivity)
  refine Prod.ext ?_ hv2
  have h4 : v.1 * (2 * Real.pi) = 0 := by
    linear_combination (-Real.sin (2 * Real.pi * u.1)) * h2 + Real.cos (2 * Real.pi * u.1) * h3 -
      (v.1 * (2 * Real.pi)) * Real.sin_sq_add_cos_sq (2 * Real.pi * u.1)
  exact (mul_eq_zero.1 h4).resolve_right (by positivity)

/-- The band across a hole is a band. -/
theorem isAnnularBand_arcBand (hk : k < g) (s : Bool) : IsAnnularBand (𝓡 2) (arcBand g k s) := by
  have he : incl ∘ arcBand g k s = arcPoint g k s := funext (incl_arcBand hk s)
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (arcBand g k s) :=
    contMDiff_of_incl (he ▸ (contDiff_arcPoint hk s).contMDiff)
  refine ⟨hsm, fun x t => ?_, fun p q => eq_of_arcBand_eq hk, fun u => ?_⟩
  · refine isEmbedding_incl.injective ?_
    rw [incl_arcBand hk, incl_arcBand hk]
    simp [arcPoint, arcPlane, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · have h := mfderiv_comp u (contMDiff_incl.mdifferentiable (by simp) _)
      (hsm.mdifferentiable (by simp) u)
    rw [he, mfderiv_eq_fderiv] at h
    have hi : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (arcBand g k s) u) := fun v w hvw =>
      injective_fderiv_arcPoint hk s u ((congrArg (fun L => L v) h).trans
        ((congrArg (mfderiv (𝓡 2) (𝓡 3) incl (arcBand g k s u)) hvw).trans
          (congrArg (fun L => L w) h).symm))
    let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (arcBand g k s) u
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) (by simp)).1 hi⟩

/-- Where the band is. -/
theorem arcBand_coord (hk : k < g) (s : Bool) (u : ℝ × ℝ) :
    incl (arcBand g k s u) 0 = arcAbscissa k u.2 ∧ 0 < sign s * incl (arcBand g k s u) 1 := by
  rw [incl_arcBand hk]
  exact ⟨by simp [arcPoint, arcPlane], by simp [arcPoint, ← mul_assoc, (arcPlane_mem hk u).2.1]⟩

variable (g) in
/-- The closed curve across a hole on a side of the axis. -/
def arcCurve (s : Bool) (hk : k < g) : SimpleClosedCurve (𝓡 2) (Surface g) where
  toFun θ := arcBand g k s (θ, 0)
  contMDiff_toFun :=
    (isAnnularBand_arcBand hk s).contMDiff.comp (contMDiff_id.prodMk_space contMDiff_const)
  periodic θ := (isAnnularBand_arcBand hk s).periodic θ 0
  injective_mod _ _ h := (eq_of_arcBand_eq hk h).2
  immersion θ := by
    have hd : HasFDerivAt (fun θ : ℝ => (θ, (0 : ℝ)))
        ((ContinuousLinearMap.id ℝ ℝ).prod 0) θ :=
      (hasFDerivAt_id θ).prodMk (hasFDerivAt_const 0 θ)
    have hm := hd.hasMFDerivAt
    have hb : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (arcBand g k s) (θ, 0) :=
      (isAnnularBand_arcBand hk s).contMDiff.mdifferentiable (by simp) _
    intro h
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (arcBand g k s ∘ fun θ : ℝ => (θ, (0 : ℝ))) θ (1 : ℝ) = 0 at h
    erw [(hb.hasMFDerivAt.comp θ hm).mfderiv] at h
    exact one_ne_zero (Prod.ext_iff.1 (((isAnnularBand_arcBand hk s).bijective_mfderiv (θ, 0)).1
      (a₁ := ((1 : ℝ), (0 : ℝ))) (a₂ := 0) (h.trans (map_zero _).symm))).1

/-- The curve lies over the centre of the hole on its side. -/
theorem arcCurve_coord (hk : k < g) {p : Surface g} (hp : p ∈ (arcCurve g s hk).range) :
    incl p 0 = holeAbscissa k ∧ 0 < sign s * incl p 1 := by
  obtain ⟨θ, rfl⟩ := hp
  simpa [arcCurve, arcAbscissa] using arcBand_coord hk s (θ, 0)

end Canon.StandardSurface

end
