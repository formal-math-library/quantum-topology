/-
The elementary maps of the cube for the fusion of two balls.
-/
import Canon.Lemmas.RibbonGraph.SmoothStep
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.Kink
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Squeezes in the cube

Two balls are fused in a region over the ellipse about the place `3 / 4` of the row with the half
axes `wE` and `1 / 8`.  Its points are read by the coordinate `ell`, and the region is bounded
below by the graph `seamGraph` of the radius in this coordinate.  Discs of half width at most
`1 / 16` along the row and `1` across it are squashed to the height `1 / 8`, and near the centre
of the ellipse the radius is magnified.

## Main definitions

* `BordismPresentation.ModularFunctor.FusionShape`: the sizes.
* `BordismPresentation.ModularFunctor.squashMap c`: the squashing about the place `c`.
* `BordismPresentation.ModularFunctor.FusionShape.magnify k`: the magnification with the factor
  `k z` at the height `z`.
-/

open scoped ContDiff Topology
open Set Filter Function RibbonGraphB

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The sizes in the fusion of two balls: the half width of the ellipse, its core, and the half
widths of the two discs along the rows. -/
structure FusionShape where
  /-- The half width of the ellipse. -/
  wE : ℝ
  /-- The radius of the core of the ellipse. -/
  core : ℝ
  /-- The half width of the disc of the left ball. -/
  left : ℝ
  /-- The half width of the disc of the right ball. -/
  right : ℝ
  wE_mem : wE ∈ Ioo (3 / 16 : ℝ) (1 / 4)
  core_mem : core ∈ Ico (3 / 4 : ℝ) 1
  left_mem : left ∈ Ioc (0 : ℝ) (1 / 16)
  right_mem : right ∈ Ioc (0 : ℝ) (1 / 16)

/-- The factor of squashing at the place `y`: `1 / 8` within `1 / 16` of `c`, one outside
`1 / 8`. -/
def squashFactor (c y : ℝ) : ℝ :=
  1 - 7 / 8 * (1 - smoothStep (1 / 256) (1 / 64) ((y - c) ^ 2))

theorem contDiff_squashFactor (c : ℝ) : ContDiff ℝ ∞ (squashFactor c) :=
  contDiff_const.sub (contDiff_const.mul (contDiff_const.sub
    ((contDiff_smoothStep _ _).comp ((contDiff_id.sub contDiff_const).pow 2))))

theorem squashFactor_mem (c y : ℝ) : squashFactor c y ∈ Icc (1 / 8 : ℝ) 1 := by
  have h0 := smoothStep_nonneg (1 / 256) (1 / 64) ((y - c) ^ 2)
  have h1 := smoothStep_le_one (1 / 256) (1 / 64) ((y - c) ^ 2)
  constructor <;> simp only [squashFactor] <;> linarith

theorem squashFactor_of_near {c y : ℝ} (h : |y - c| ≤ 1 / 16) : squashFactor c y = 1 / 8 := by
  rw [squashFactor,
    smoothStep_of_le (by norm_num) (by nlinarith [abs_nonneg (y - c), sq_abs (y - c)])]
  norm_num

theorem squashFactor_of_far {c y : ℝ} (h : 1 / 8 ≤ |y - c|) : squashFactor c y = 1 := by
  rw [squashFactor, smoothStep_of_ge (by norm_num) (by nlinarith [sq_abs (y - c)])]
  norm_num

/-- **The squashing** across the row about the place `c`. -/
def squashMap (c : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + kink 1 (squashFactor c p.2.1) 2 (p.1 - 1 / 2), p.2)

theorem continuous_squashMap (c : ℝ) : Continuous (squashMap c) :=
  (continuous_const.add (continuous_const.kink
    ((contDiff_squashFactor c).continuous.comp (continuous_fst.comp continuous_snd))
    (continuous_fst.sub continuous_const) (fun _ => one_pos) fun _ => one_lt_two)).prodMk
      continuous_snd

theorem bijective_squashMap (c : ℝ) : Bijective (squashMap c) := by
  refine bijective_iff_has_inverse.2
    ⟨fun p => (1 / 2 + kink (squashFactor c p.2.1) 1 2 (p.1 - 1 / 2), p.2), fun p => ?_,
      fun p => ?_⟩ <;>
    obtain ⟨h1, h2⟩ := squashFactor_mem c p.2.1
  · simp only [squashMap, add_sub_cancel_left]
    rw [kink_kink one_pos (by linarith) one_lt_two (by linarith)]
    simp
  · simp only [squashMap, add_sub_cancel_left]
    rw [kink_kink (by linarith) one_pos (by linarith) one_lt_two]
    simp

/-- Near the plane of the row the squashing is linear. -/
theorem squashMap_of_abs_le {c : ℝ} {p : ℝ × ℝ × ℝ} (h : |p.1 - 1 / 2| ≤ 1) :
    squashMap c p = (1 / 2 + squashFactor c p.2.1 * (p.1 - 1 / 2), p.2) := by
  rw [squashMap, kink_of_le one_pos one_lt_two (by rwa [Real.norm_eq_abs]), smul_eq_mul, div_one]

theorem squashMap_of_far {c : ℝ} {p : ℝ × ℝ × ℝ}
    (h : 1 / 8 ≤ |p.2.1 - c| ∨ 2 ≤ |p.1 - 1 / 2|) : squashMap c p = p := by
  rcases h with h | h
  · rw [squashMap, squashFactor_of_far h, kink_self one_ne_zero]
    simp
  · rw [squashMap, kink_of_ge (by rwa [Real.norm_eq_abs])]
    simp

/-- Squashing keeps the sides of the plane of the row. -/
theorem squashMap_side (c : ℝ) (p : ℝ × ℝ × ℝ) :
    ∃ k > (0 : ℝ), (squashMap c p).1 - 1 / 2 = k * (p.1 - 1 / 2) :=
  ⟨_, kinkFactor_pos (b := squashFactor c p.2.1) one_pos
    (by linarith [(squashFactor_mem c p.2.1).1]) one_lt_two _, add_sub_cancel_left _ _⟩

namespace FusionShape

variable (σ : FusionShape)

theorem wE_pos : 0 < σ.wE :=
  lt_trans (by norm_num) σ.wE_mem.1

theorem core_pos : 0 < σ.core :=
  lt_of_lt_of_le (by norm_num) σ.core_mem.1

/-- The coordinate of the ellipse. -/
def ell (p : ℝ × ℝ × ℝ) : ℂ :=
  ⟨(p.2.1 - 3 / 4) / σ.wE, 8 * (1 / 2 - p.1)⟩

/-- The point with given coordinate and height. -/
def ellPoint (w : ℂ) (z : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 - w.im / 8, 3 / 4 + σ.wE * w.re, z)

@[simp]
theorem ell_ellPoint (w : ℂ) (z : ℝ) : σ.ell (σ.ellPoint w z) = w := by
  apply Complex.ext <;> simp [ell, ellPoint] <;> field_simp [σ.wE_pos.ne']

@[simp]
theorem ellPoint_ell (p : ℝ × ℝ × ℝ) : σ.ellPoint (σ.ell p) p.2.2 = p := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · simp [ell, ellPoint]
  · simp only [ell, ellPoint]
    rw [mul_div_cancel₀ _ σ.wE_pos.ne']
    ring

theorem contDiff_ell : ContDiff ℝ ∞ σ.ell := by
  rw [show σ.ell = fun p => ((p.2.1 - 3 / 4) / σ.wE) • (1 : ℂ) + (8 * (1 / 2 - p.1)) • Complex.I
    from funext fun p => by apply Complex.ext <;> simp [ell]]
  fun_prop

theorem contDiff_ellPoint : ContDiff ℝ ∞ fun q : ℂ × ℝ => σ.ellPoint q.1 q.2 :=
  (contDiff_const.sub ((Complex.imCLM.contDiff.comp contDiff_fst).div_const 8)).prodMk
    ((contDiff_const.add (contDiff_const.mul (Complex.reCLM.contDiff.comp contDiff_fst))).prodMk
      contDiff_snd)

theorem continuous_ell : Continuous σ.ell :=
  σ.contDiff_ell.continuous

/-- Far from the centre of the ellipse along or across the row its coordinate is outside. -/
theorem one_le_norm_ell {p : ℝ × ℝ × ℝ}
    (h : σ.wE ≤ |p.2.1 - 3 / 4| ∨ 1 / 8 ≤ |p.1 - 1 / 2|) : 1 ≤ ‖σ.ell p‖ := by
  rcases h with h | h
  · refine le_trans ?_ (Complex.abs_re_le_norm _)
    rwa [ell, abs_div, abs_of_pos σ.wE_pos, one_le_div σ.wE_pos]
  · refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp only [ell, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 8 by norm_num), abs_sub_comm (1 / 2 : ℝ)]
    linarith

/-- Radius to weight: zero on the core, one outside the ellipse. -/
def rim (r : ℝ) : ℝ :=
  min 1 (max 0 ((r - σ.core) / (1 - σ.core)))

theorem rim_mem (r : ℝ) : σ.rim r ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem rim_of_le {r : ℝ} (h : r ≤ σ.core) : σ.rim r = 0 := by
  rw [rim, max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h)
    (sub_nonneg.2 σ.core_mem.2.le)), min_eq_right zero_le_one]

theorem rim_of_ge {r : ℝ} (h : 1 ≤ r) : σ.rim r = 1 := by
  refine min_eq_left (le_max_of_le_right ?_)
  rw [one_le_div (sub_pos.2 σ.core_mem.2)]
  linarith

theorem continuous_rim : Continuous σ.rim :=
  continuous_const.min (continuous_const.max ((continuous_id.sub continuous_const).div_const _))

/-- The height of the seam over a radius. -/
def seamGraph (r : ℝ) : ℝ :=
  37 / 64 + 27 / 64 * σ.rim r

/-- The magnification of the core by the factor `k z` at the height `z`. -/
def magnify (k : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  σ.ellPoint (kink (1 / 60) (1 / 60 * k p.2.2) σ.core (σ.ell p)) p.2.2

theorem radius_lt_core : (1 / 60 : ℝ) < σ.core :=
  lt_of_lt_of_le (by norm_num) σ.core_mem.1

/-- The largest factor needed keeps the magnified radius in the core. -/
theorem mul_lt_core {k : ℝ} (hk : k ∈ Icc (1 : ℝ) (8 / σ.wE)) : 1 / 60 * k < σ.core := by
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hk.2 (by norm_num))
    (lt_of_lt_of_le ?_ σ.core_mem.1)
  rw [mul_div, div_lt_iff₀ σ.wE_pos]
  linarith [σ.wE_mem.1]

variable {k : ℝ → ℝ} (hk : ∀ z, k z ∈ Icc (1 : ℝ) (8 / σ.wE))

theorem continuous_magnify (hc : Continuous k) : Continuous (σ.magnify k) :=
  σ.contDiff_ellPoint.continuous.comp ((continuous_const.kink
    (continuous_const.mul (hc.comp (continuous_snd.comp continuous_snd))) σ.continuous_ell
    (fun _ => by norm_num) fun _ => σ.radius_lt_core).prodMk (continuous_snd.comp continuous_snd))

include hk in
theorem bijective_magnify : Bijective (σ.magnify k) := by
  have h0 : ∀ z, (0 : ℝ) < 1 / 60 * k z := fun z => mul_pos (by norm_num) (by linarith [(hk z).1])
  refine bijective_iff_has_inverse.2 ⟨fun p =>
    σ.ellPoint (kink (1 / 60 * k p.2.2) (1 / 60) σ.core (σ.ell p)) p.2.2, fun p => ?_, fun p => ?_⟩
  · simp only [magnify]
    rw [σ.ell_ellPoint, show (σ.ellPoint _ p.2.2).2.2 = p.2.2 from rfl,
      kink_kink (by norm_num) (h0 _) σ.radius_lt_core (σ.mul_lt_core (hk _)), σ.ellPoint_ell]
  · simp only [magnify]
    rw [σ.ell_ellPoint, show (σ.ellPoint _ p.2.2).2.2 = p.2.2 from rfl,
      kink_kink (h0 _) (by norm_num) (σ.mul_lt_core (hk _)) σ.radius_lt_core, σ.ellPoint_ell]

@[simp]
theorem magnify_height (k : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : (σ.magnify k p).2.2 = p.2.2 :=
  rfl

theorem magnify_of_ge {p : ℝ × ℝ × ℝ} (h : σ.core ≤ ‖σ.ell p‖) : σ.magnify k p = p := by
  rw [magnify, kink_of_ge h, σ.ellPoint_ell]

theorem magnify_of_one {p : ℝ × ℝ × ℝ} (h : k p.2.2 = 1) : σ.magnify k p = p := by
  rw [magnify, h, mul_one, kink_self (by norm_num), σ.ellPoint_ell]

theorem magnify_of_le {p : ℝ × ℝ × ℝ} (h : ‖σ.ell p‖ ≤ 1 / 60) :
    σ.magnify k p = σ.ellPoint (k p.2.2 • σ.ell p) p.2.2 := by
  rw [magnify, kink_of_le (by norm_num) σ.radius_lt_core h, mul_div_cancel_left₀ _ (by norm_num)]

/-- The core is kept. -/
theorem norm_ell_magnify_le_iff (hk : ∀ z, k z ∈ Icc (1 : ℝ) (8 / σ.wE)) (p : ℝ × ℝ × ℝ) :
    ‖σ.ell (σ.magnify k p)‖ ≤ σ.core ↔ ‖σ.ell p‖ ≤ σ.core := by
  rw [magnify, σ.ell_ellPoint]
  exact norm_kink_le_iff (by norm_num) (mul_pos (by norm_num) (by linarith [(hk p.2.2).1]))
    σ.radius_lt_core (σ.mul_lt_core (hk _)) _

/-- The weight of the rim is kept. -/
theorem rim_ell_magnify (hk : ∀ z, k z ∈ Icc (1 : ℝ) (8 / σ.wE)) (p : ℝ × ℝ × ℝ) :
    σ.rim ‖σ.ell (σ.magnify k p)‖ = σ.rim ‖σ.ell p‖ := by
  by_cases h : ‖σ.ell p‖ ≤ σ.core
  · rw [σ.rim_of_le h, σ.rim_of_le ((σ.norm_ell_magnify_le_iff hk p).2 h)]
  · rw [σ.magnify_of_ge (le_of_not_ge h)]

/-- Magnifying keeps the sides of the plane of the row. -/
theorem magnify_side (hk : ∀ z, k z ∈ Icc (1 : ℝ) (8 / σ.wE)) (p : ℝ × ℝ × ℝ) :
    ∃ c > (0 : ℝ), (σ.magnify k p).1 - 1 / 2 = c * (p.1 - 1 / 2) :=
  ⟨_, kinkFactor_pos (b := 1 / 60 * k p.2.2) (by norm_num)
    (mul_pos (by norm_num) (by linarith [(hk p.2.2).1])) σ.radius_lt_core ‖σ.ell p‖, by
      simp [magnify, kink, ellPoint, ell]
      ring⟩

end FusionShape

end BordismPresentation.ModularFunctor

end
