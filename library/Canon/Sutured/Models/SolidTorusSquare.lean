/-
Square coordinates on the meridian discs of the solid torus.
-/
import Canon.Lemmas.Sutured.SolidTorus.Sutures
import Canon.Sutured.Closure
import Canon.Sutured.Models.BallProduct

/-!
# The solid torus as a square times a circle

The drum coordinates of the ball, on the vertical plane `y = 0`, carry a disc onto the square
`[-1, 1]²`.  So a point of the solid torus has a height, `±1` exactly on `R±`, a width, `±1`
exactly on the two annuli, and a longitude in the circle, and these determine it smoothly off
the corners.

## Main definitions

* `Sutured.SolidTorus.height`, `Sutured.SolidTorus.width`, `Sutured.SolidTorus.longitude`: the
  coordinates.
* `Sutured.SolidTorus.recover`: the point with given coordinates.
-/

namespace Sutured.SolidTorus

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Module Set Manifold Filter
open Sutured.Test (drumCoord drumHeight drumPoint drumDisc)

noncomputable section

attribute [local instance] finrank_real_complex_fact' Manifold.fact_finrank_euclideanSpace_succ

/-- The point of the unit disc of the vertical plane over a point of the solid torus. -/
def slice (p : SolidTorus) : Test.Space :=
  !₂[Real.sqrt 2 * p.ambient 0, 0, Real.sqrt 2 * p.ambient 1]

theorem norm_slice_sq (p : SolidTorus) : ‖slice p‖ ^ 2 = 2 * radial p.ambient := by
  rw [← Test.drumRadiusSq_add_sq]
  simp [Test.drumRadiusSq, slice, radial, mul_pow]
  ring

theorem norm_slice_le (p : SolidTorus) : ‖slice p‖ ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg _), norm_slice_sq]
  have h : 0 ≤ 1 / 2 - radial p.ambient := p.2
  linarith

/-- The height: `±1` on `R±`. -/
def height (p : SolidTorus) : ℝ := drumHeight (slice p)

/-- The width: `±1` on the two annuli. -/
def width (p : SolidTorus) : ℝ := Real.sqrt (1 + height p ^ 2) * (Real.sqrt 2 * p.ambient 0)

/-- The direction of `(x₂, x₃)`. -/
def longitude (p : SolidTorus) : Circle := direction 1 p

theorem drumCoord_slice (p : SolidTorus) : drumCoord (slice p) = ((width p : ℂ), height p) := by
  refine Prod.ext (Complex.ext ?_ ?_) rfl <;>
    simp [drumCoord, Test.drumBase, width, height, slice]

theorem abs_height_le (p : SolidTorus) : |height p| ≤ 1 := Test.abs_drumHeight_le (norm_slice_le p)

theorem abs_width_le (p : SolidTorus) : |width p| ≤ 1 := by
  have h := Test.norm_drumBase_le (norm_slice_le p)
  rw [show Test.drumBase (slice p) = (width p : ℂ) from congrArg Prod.fst (drumCoord_slice p),
    Complex.norm_real, Real.norm_eq_abs] at h
  exact h

/-- The point of space with height `h`, width `X` and longitude `c`. -/
def recover (q : ℝ × ℝ × ℂ) : Space :=
  !₂[(Real.sqrt 2)⁻¹ * drumPoint ((q.2.1 : ℂ), q.1) 0,
    (Real.sqrt 2)⁻¹ * drumPoint ((q.2.1 : ℂ), q.1) 2,
    Real.sqrt (1 - ‖drumPoint ((q.2.1 : ℂ), q.1)‖ ^ 2 / 2) * q.2.2.re,
    Real.sqrt (1 - ‖drumPoint ((q.2.1 : ℂ), q.1)‖ ^ 2 / 2) * q.2.2.im]

theorem drumPoint_one (X h : ℝ) : drumPoint ((X : ℂ), h) 1 = 0 := by
  simp [drumPoint]

theorem recover_coords (p : SolidTorus) :
    recover (height p, width p, (longitude p : ℂ)) = p.ambient := by
  have hP : drumPoint ((width p : ℂ), height p) = slice p := by
    rw [← drumCoord_slice]
    exact Test.drumPoint_drumCoord (norm_slice_le p)
  have hd : 0 < p.ambient 2 ^ 2 + p.ambient 3 ^ 2 := sq_two_add_sq_three_pos p
  have hs : Real.sqrt (1 - ‖slice p‖ ^ 2 / 2) =
      Real.sqrt (p.ambient 2 ^ 2 + p.ambient 3 ^ 2) := by
    congr 1
    rw [norm_slice_sq, radial]
    linarith [sum_sq_ambient p]
  ext j
  simp only [recover, hP, hs]
  have hne := (Real.sqrt_pos.2 hd).ne'
  fin_cases j <;> simp [slice, longitude, direction, side] <;> field_simp

/-- A point is determined by height, width and longitude. -/
theorem ext_coords {p q : SolidTorus} (h1 : height p = height q) (h2 : width p = width q)
    (h3 : longitude p = longitude q) : p = q :=
  ambient_injective (by rw [← recover_coords p, ← recover_coords q, h1, h2, h3])

/-- All coordinates occur. -/
theorem exists_coords {h X : ℝ} (hh : |h| ≤ 1) (hX : |X| ≤ 1) (c : Circle) :
    ∃ p, height p = h ∧ width p = X ∧ longitude p = c := by
  have hu : ‖((X : ℂ), h).1‖ ≤ 1 := by simpa using hX
  set P := drumPoint ((X : ℂ), h) with hPdef
  have hP1 : ‖P‖ ≤ 1 := Test.norm_drumPoint_le hu hh
  have hsum : P 0 ^ 2 + P 2 ^ 2 = ‖P‖ ^ 2 := by
    rw [← Test.drumRadiusSq_add_sq P, Test.drumRadiusSq, hPdef, drumPoint_one]
    ring
  have hP2 : ‖P‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hP1
  have hr := Real.sq_sqrt (show 0 ≤ 1 - ‖P‖ ^ 2 / 2 by linarith)
  have hc := re_sq_add_im_sq c
  have hmem : recover (h, X, (c : ℂ)) ∈ Metric.sphere (0 : Space) 1 := by
    rw [mem_sphere_zero_iff_norm, ← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, one_pow,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [recover, ← hPdef, mul_pow]
    rw [hr]
    linear_combination (1 / 2 : ℝ) * hsum + (1 - ‖P‖ ^ 2 / 2) * hc
  let p : SolidTorus := mk ⟨_, hmem⟩ (by
    show 0 ≤ 1 / 2 - radial (recover (h, X, (c : ℂ)))
    simp [radial, recover, ← hPdef, mul_pow]
    linarith [hsum])
  have hslice : slice p = P := by
    ext j
    fin_cases j <;> simp [slice, p, ambient, recover, ← hPdef]
    · simp [hPdef, drumPoint]
  have hcoord : drumCoord (slice p) = ((X : ℂ), h) := by
    rw [hslice]; exact Test.drumCoord_drumPoint hu hh
  rw [drumCoord_slice] at hcoord
  simp only [Prod.mk.injEq, Complex.ofReal_inj] at hcoord
  refine ⟨p, hcoord.2, hcoord.1, ?_⟩
  have hs : Real.sqrt (p.ambient 2 ^ 2 + p.ambient 3 ^ 2) = Real.sqrt (1 - ‖P‖ ^ 2 / 2) := by
    congr 1
    simp [p, ambient, recover, ← hPdef, mul_pow]
    rw [hr]
    linear_combination (1 - ‖P‖ ^ 2 / 2) * hc
  have hne : Real.sqrt (1 - ‖P‖ ^ 2 / 2) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  refine Circle.ext (Complex.ext ?_ ?_)
  · show p.ambient 2 / _ = _
    rw [hs]
    simp [p, ambient, recover, ← hPdef]
    exact mul_div_cancel_left₀ _ hne
  · show -(side 1 * p.ambient 3) / _ = _
    rw [hs]
    simp [p, ambient, recover, side, ← hPdef]
    exact mul_div_cancel_left₀ _ hne

/-- The circle as it is met by the longitude along the suture `i`. -/
def turn (i : Fin 2) (z : Circle) : Circle := if i = 0 then z⁻¹ else z

theorem turn_turn (i : Fin 2) (z : Circle) : turn i (turn i z) = z := by
  unfold turn; split_ifs <;> simp

theorem longitude_collar (i : Fin 2) (p : Circle × ℝ) : longitude (collar i p) = turn i p.1 := by
  have h : Real.sqrt ((collar i p).ambient 2 ^ 2 + (collar i p).ambient 3 ^ 2) =
      (Real.sqrt 2)⁻¹ := by
    rw [ambient_collar, sq_add_sq_collarPoint, one_div, Real.sqrt_inv]
  refine Circle.ext (Complex.ext ?_ ?_)
  · show (collar i p).ambient 2 / _ = _
    rw [h]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      simp [collarPoint, turn, Circle.coe_inv_eq_conj] <;> field_simp
  · show -(side 1 * (collar i p).ambient 3) / _ = _
    rw [h]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      simp [collarPoint, turn, side, Circle.coe_inv_eq_conj] <;> field_simp

theorem coords_collar (i : Fin 2) (z : Circle) {t : ℝ} (ht : |t| ≤ 1) :
    height (collar i (z, t)) = t ∧ width (collar i (z, t)) = side i := by
  have hs : slice (collar i (z, t)) = drumPoint ((side i : ℂ), t) := by
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    have hside : ‖(side i : ℂ)‖ ^ 2 = 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq, side_mul_side]
    ext j
    fin_cases j <;> simp [slice, collarPoint, drumPoint] <;>
      (try rw [show (side i : ℝ) ^ 2 = 1 by rw [sq, side_mul_side]]) <;> field_simp <;> norm_num
  have hn : ‖((side i : ℂ), t).1‖ ≤ 1 := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [side]
  have h := drumCoord_slice (collar i (z, t))
  rw [hs, Test.drumCoord_drumPoint hn ht] at h
  simp only [Prod.mk.injEq, Complex.ofReal_inj] at h
  exact ⟨h.2.symm, h.1.symm⟩

/-- Where the width is `±1` the point lies on an annulus, at its height. -/
theorem eq_collar_of_width {p : SolidTorus} {i : Fin 2} (h : width p = side i) :
    p = collar i (turn i (longitude p), height p) := by
  obtain ⟨h1, h2⟩ := coords_collar i (turn i (longitude p)) (abs_height_le p)
  exact ext_coords h1.symm (h.trans h2.symm) (by rw [longitude_collar, turn_turn])

/-- The height is `±1` exactly on `R±`. -/
theorem height_eq_iff {s : ℝ} (hs : s ^ 2 = 1) (p : SolidTorus) :
    height p = s ↔ radial p.ambient = 1 / 2 ∧ 1 / 2 ≤ s * p.ambient 1 := by
  have h2 : 0 < Real.sqrt 2 := by positivity
  have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine (Test.drumHeight_eq_iff_mem_cap hs (ClosedBall.mk _ (norm_slice_le p))).trans ?_
  show ‖slice p‖ = 1 ∧ (Real.sqrt 2)⁻¹ ≤ s * slice p 2 ↔ _
  rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, norm_slice_sq, one_pow]
  refine and_congr ⟨fun h => by linarith, fun h => by linarith⟩ ?_
  simp only [slice, PiLp.toLp_apply, Matrix.cons_val]
  rw [inv_le_iff_one_le_mul₀ h2,
    show s * (Real.sqrt 2 * p.ambient 1) * Real.sqrt 2 = 2 * (s * p.ambient 1) by
      linear_combination (s * p.ambient 1) * h22]
  constructor <;> intro h <;> linarith

theorem height_eq_one_iff (p : SolidTorus) : height p = 1 ↔ p ∈ sutures.rPlus := by
  rw [height_eq_iff (one_pow 2), one_mul]; rfl

theorem height_eq_neg_one_iff (p : SolidTorus) : height p = -1 ↔ p ∈ sutures.rMinus := by
  rw [height_eq_iff (by norm_num)]
  show _ ↔ radial p.ambient = 1 / 2 ∧ p.ambient 1 ≤ -(1 / 2)
  refine and_congr_right fun _ => ?_
  constructor <;> intro h <;> linarith

theorem drumDisc_slice_pos {p : SolidTorus} (hp : p ∈ sutures.cornersᶜ) :
    0 < drumDisc (slice p) := by
  refine lt_of_le_of_ne (Test.drumDisc_nonneg (norm_slice_le p)) fun h => hp ?_
  obtain ⟨ha, hb⟩ := (Test.drumDisc_eq_zero_iff (norm_slice_le p)).1 h.symm
  simp [Test.drumRadiusSq, slice, mul_pow] at ha hb
  have hx : p.ambient 0 ≠ 0 := fun e => by simp [e] at ha
  have hbd : p ∈ (𝓡∂ 3).boundary SolidTorus := (mem_boundary_iff p).2 (by unfold radial; linarith)
  obtain ⟨i, hi⟩ : ∃ i, 0 < side i * p.ambient 0 := by
    rcases hx.lt_or_gt with e | e
    exacts [⟨1, by simp [side, e]⟩, ⟨0, by simp [side, e]⟩]
  refine mem_iUnion.2 ⟨i, _, ?_, exists_collar_eq hbd hi⟩
  have hq : (side i * p.ambient 1 / p.ambient 0) ^ 2 = 1 := by
    rw [div_pow, mul_pow, sq (side i), side_mul_side, one_mul, div_eq_one_iff_eq (by positivity)]
    linarith
  exact sq_eq_one_iff.1 hq

/-! ### Smoothness -/

theorem contMDiff_slice : ContMDiff (𝓡∂ 3) 𝓘(ℝ, Test.Space) ∞ slice := by
  have h : ContDiff ℝ ∞ fun x : Space =>
      (!₂[Real.sqrt 2 * x 0, 0, Real.sqrt 2 * x 1] : Test.Space) := by
    rw [contDiff_euclidean]
    intro j
    fin_cases j
    · exact contDiff_const.mul (EuclideanSpace.proj (0 : Fin 4) : Space →L[ℝ] ℝ).contDiff
    · exact contDiff_const
    · exact contDiff_const.mul (EuclideanSpace.proj (1 : Fin 4) : Space →L[ℝ] ℝ).contDiff
  exact (h.comp_contMDiff contMDiff_ambient).congr fun _ => rfl

theorem continuous_height : Continuous height := by
  have h : Continuous fun p : SolidTorus =>
      ClosedBall.mk (slice p) (norm_slice_le p) :=
    Continuous.subtype_mk contMDiff_slice.continuous _
  exact (continuous_snd.comp (Test.continuous_drumCoord.comp h)).congr fun _ => rfl

theorem continuous_width : Continuous width :=
  ((continuous_const.add (continuous_height.pow 2)).sqrt).mul
    (continuous_const.mul ((EuclideanSpace.proj (0 : Fin 4) : Space →L[ℝ] ℝ).continuous.comp
      continuous_ambient))

theorem contMDiffAt_height {p : SolidTorus} (hp : p ∈ sutures.cornersᶜ) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ height p :=
  (Test.contDiffAt_drumHeight (drumDisc_slice_pos hp)
    (Test.drumDen_pos (norm_slice_le p))).contMDiffAt.comp p (contMDiff_slice p)

theorem contMDiffAt_width {p : SolidTorus} (hp : p ∈ sutures.cornersᶜ) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ width p := by
  have hs : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun q => Real.sqrt (1 + height q ^ 2)) p :=
    ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun x => by positivity :
      ContDiff ℝ ∞ fun x : ℝ => Real.sqrt (1 + x ^ 2)).contDiffAt.contMDiffAt.comp p
        (contMDiffAt_height hp)
  have hx : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun q => Real.sqrt 2 * q.ambient 0) p :=
    ((contDiff_const.mul (EuclideanSpace.proj (0 : Fin 4) : Space →L[ℝ] ℝ).contDiff :
      ContDiff ℝ ∞ fun x : Space => Real.sqrt 2 * x 0)).comp_contMDiff contMDiff_ambient p
  exact hs.mul hx

theorem contMDiff_longitude : ContMDiff (𝓡∂ 3) (𝓡 1) ∞ longitude := by
  refine ContMDiff.codRestrict_sphere (n := 1) ?_ _
  intro p
  have hd := sq_two_add_sq_three_pos p
  have hc : ∀ j : Fin 4, ContDiff ℝ ∞ fun x : Space => x j := fun j =>
    (EuclideanSpace.proj j : Space →L[ℝ] ℝ).contDiff
  have hs : ContDiffAt ℝ ∞ (fun x : Space => Real.sqrt (x 2 ^ 2 + x 3 ^ 2)) p.ambient :=
    (((hc 2).pow 2).add ((hc 3).pow 2)).contDiffAt.sqrt hd.ne'
  have hF : ContDiffAt ℝ ∞ (fun x : Space => Complex.equivRealProdCLM.symm
      (x 2 / Real.sqrt (x 2 ^ 2 + x 3 ^ 2), -(side 1 * x 3) / Real.sqrt (x 2 ^ 2 + x 3 ^ 2)))
      p.ambient :=
    Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp p.ambient
      (((hc 2).contDiffAt.div hs (Real.sqrt_pos.2 hd).ne').prodMk
        ((contDiff_const.mul (hc 3)).neg.contDiffAt.div hs (Real.sqrt_pos.2 hd).ne'))
  exact (hF.contMDiffAt.comp p (contMDiff_ambient p)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => rfl)

theorem contDiffAt_recover {q : ℝ × ℝ × ℂ} (hh : |q.1| ≤ 1) (hX : |q.2.1| ≤ 1) :
    ContDiffAt ℝ ∞ recover q := by
  have hu : ‖((q.2.1 : ℂ), q.1).1‖ ≤ 1 := by simpa using hX
  have hn : ‖((q.2.1 : ℂ), q.1).1‖ ^ 2 < 2 :=
    lt_of_le_of_lt (pow_le_one₀ (norm_nonneg _) hu) one_lt_two
  have hin : ContDiff ℝ ∞ fun r : ℝ × ℝ × ℂ => ((r.2.1 : ℂ), r.1) :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)).prodMk contDiff_fst
  have hP : ContDiffAt ℝ ∞ (fun r : ℝ × ℝ × ℂ => drumPoint ((r.2.1 : ℂ), r.1)) q :=
    ContDiffAt.comp (g := drumPoint) (f := fun r : ℝ × ℝ × ℂ => ((r.2.1 : ℂ), r.1)) q
      (Test.contDiffAt_drumPoint hn) hin.contDiffAt
  have hj : ∀ j : Fin 3, ContDiffAt ℝ ∞
      (fun r : ℝ × ℝ × ℂ => drumPoint ((r.2.1 : ℂ), r.1) j) q := fun j =>
    (EuclideanSpace.proj j : Test.Space →L[ℝ] ℝ).contDiff.contDiffAt.comp q hP
  have hle : ‖drumPoint ((q.2.1 : ℂ), q.1)‖ ^ 2 ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (Test.norm_drumPoint_le hu hh)
  have hs : ContDiffAt ℝ ∞
      (fun r : ℝ × ℝ × ℂ => Real.sqrt (1 - ‖drumPoint ((r.2.1 : ℂ), r.1)‖ ^ 2 / 2)) q :=
    (contDiffAt_const.sub (((contDiff_norm_sq ℝ).contDiffAt.comp q hP).div_const 2)).sqrt
      (by simp only [Function.comp_apply]; linarith)
  rw [contDiffAt_piLp]
  intro j
  fin_cases j
  · exact contDiffAt_const.mul (hj 0)
  · exact contDiffAt_const.mul (hj 2)
  · exact hs.mul (Complex.reCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)).contDiffAt
  · exact hs.mul (Complex.imCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)).contDiffAt

/-! ### The complement of the corners is connected -/

theorem isPreconnected_compl_corners : IsPreconnected (sutures.cornersᶜ) := by
  have hval : ∀ q : Metric.closedBall (0 : ℂ) 1 × Circle,
      (!₂[(Real.sqrt 2)⁻¹ * (q.1 : ℂ).re, (Real.sqrt 2)⁻¹ * (q.1 : ℂ).im,
        Real.sqrt (1 - ‖(q.1 : ℂ)‖ ^ 2 / 2) * (q.2 : ℂ).re,
        Real.sqrt (1 - ‖(q.1 : ℂ)‖ ^ 2 / 2) * (q.2 : ℂ).im] : Space) ∈ Metric.sphere (0 : Space) 1 ∧
      0 ≤ 1 / 2 - radial (!₂[(Real.sqrt 2)⁻¹ * (q.1 : ℂ).re, (Real.sqrt 2)⁻¹ * (q.1 : ℂ).im,
        Real.sqrt (1 - ‖(q.1 : ℂ)‖ ^ 2 / 2) * (q.2 : ℂ).re,
        Real.sqrt (1 - ‖(q.1 : ℂ)‖ ^ 2 / 2) * (q.2 : ℂ).im] : Space) := by
    intro q
    have hq : ‖(q.1 : ℂ)‖ ^ 2 ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 q.1.2)
    have hn : (q.1 : ℂ).re ^ 2 + (q.1 : ℂ).im ^ 2 = ‖(q.1 : ℂ)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hr := Real.sq_sqrt (show 0 ≤ 1 - ‖(q.1 : ℂ)‖ ^ 2 / 2 by linarith)
    constructor
    · rw [mem_sphere_zero_iff_norm, ← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero,
        one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [mul_pow]
      rw [hr]
      linear_combination (1 / 2 : ℝ) * hn + (1 - ‖(q.1 : ℂ)‖ ^ 2 / 2) * re_sq_add_im_sq q.2
    · simp [radial, mul_pow]
      linarith
  let f : Metric.closedBall (0 : ℂ) 1 × Circle → SolidTorus := fun q =>
    mk ⟨_, (hval q).1⟩ (hval q).2
  have hf : Continuous f := by
    refine Continuous.subtype_mk (Continuous.subtype_mk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)) _) _
    fin_cases j <;> simp <;> fun_prop
  have hrad : ∀ q, radial (f q).ambient = ‖(q.1 : ℂ)‖ ^ 2 / 2 := fun q => by
    simp [f, ambient, radial, mul_pow, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hsurj : Function.Surjective f := by
    intro p
    have hd := sq_two_add_sq_three_pos p
    have h0 : 0 ≤ 1 / 2 - radial p.ambient := p.2
    have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    let u : ℂ := ⟨Real.sqrt 2 * p.ambient 0, Real.sqrt 2 * p.ambient 1⟩
    have hu : ‖u‖ ^ 2 = 2 * radial p.ambient := by
      rw [Complex.sq_norm, Complex.normSq_apply, radial]
      linear_combination (p.ambient 0 ^ 2 + p.ambient 1 ^ 2) * h22
    have hs : Real.sqrt (1 - ‖u‖ ^ 2 / 2) = Real.sqrt (p.ambient 2 ^ 2 + p.ambient 3 ^ 2) := by
      congr 1
      rw [hu, radial]
      linarith [sum_sq_ambient p]
    refine ⟨(⟨u, mem_closedBall_zero_iff.2 ((sq_le_one_iff₀ (norm_nonneg _)).1
      (by linarith))⟩, longitude p), ambient_injective (PiLp.ext fun j => ?_)⟩
    have hne := (Real.sqrt_pos.2 hd).ne'
    simp only [f, ambient]
    simp only [ambient] at hne hs
    fin_cases j <;> simp [hs, longitude, direction, side, ambient]
    · simp [u, ambient]
    · simp [u, ambient]
    · field_simp
    · field_simp
  -- the open solid torus
  set O : Set SolidTorus := {p | radial p.ambient < 1 / 2}
  set B : Set (Metric.closedBall (0 : ℂ) 1 × Circle) := {q | ‖(q.1 : ℂ)‖ < 1}
  have hOB : O = f '' B := by
    ext p
    obtain ⟨q, rfl⟩ := hsurj p
    constructor
    · intro h
      refine ⟨q, ?_, rfl⟩
      show ‖(q.1 : ℂ)‖ < 1
      have : radial (f q).ambient < 1 / 2 := h
      rw [hrad] at this
      nlinarith [norm_nonneg (q.1 : ℂ)]
    · rintro ⟨q', hq', e⟩
      show radial (f q).ambient < 1 / 2
      rw [← e, hrad]
      have : ‖(q'.1 : ℂ)‖ < 1 := hq'
      nlinarith [norm_nonneg (q'.1 : ℂ)]
  have hB : IsPreconnected B := by
    have : B = (Subtype.val ⁻¹' Metric.ball (0 : ℂ) 1) ×ˢ (univ : Set Circle) := by
      ext q; simp [B]
    rw [this]
    refine IsPreconnected.prod ?_ isPreconnected_univ
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image,
      image_preimage_eq_of_subset]
    · exact (convex_ball _ _).isPreconnected
    · exact fun v hv => ⟨⟨v, Metric.ball_subset_closedBall hv⟩, rfl⟩
  have hO : IsPreconnected O := hOB ▸ hB.image f hf.continuousOn
  refine hO.subset_closure (fun p (hp : radial p.ambient < 1 / 2) h => ?_) fun p _ => ?_
  · obtain ⟨i, q, -, rfl⟩ := mem_iUnion.1 h
    exact hp.ne (radial_collarPoint i q)
  · obtain ⟨⟨u, c⟩, rfl⟩ := hsurj p
    rw [hOB]
    refine image_closure_subset_closure_image hf ⟨(u, c), ?_, rfl⟩
    have hBe : B = (Subtype.val ⁻¹' Metric.ball (0 : ℂ) 1) ×ˢ (univ : Set Circle) := by
      ext q; simp [B]
    rw [hBe, closure_prod_eq, closure_univ]
    refine ⟨?_, trivial⟩
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
      image_preimage_eq_of_subset (fun v hv => ⟨⟨v, Metric.ball_subset_closedBall hv⟩, rfl⟩)]
    show (u : ℂ) ∈ closure (Metric.ball (0 : ℂ) 1)
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact u.2

end

end Sutured.SolidTorus
