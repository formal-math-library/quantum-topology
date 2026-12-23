import Canon.Other.Proofs.Lemmas.Skein.Bigon.Profiles
import Canon.Other.Proofs.Lemmas.Skein.LocalModel.HalfPlaneCharts
import Canon.Other.Proofs.Lemmas.Skein.Reduced.WedgeTangle
import Canon.Other.Proofs.Lemmas.Skein.StatedComponents.Relations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Windows about a corner

In strip coordinates about a marked point there are two half plane charts of the punctured
surface: a window at the edge `x = 0`, and the chart of everything off that edge, whose own edge
is `x = 1`.

## Main results

* `Canon.Skein.IsCornerChart.isPositiveHalfPlaneChart_cornerWindow`
* `Canon.Skein.IsCornerChart.isPositiveHalfPlaneChart_offEdgeChart`
-/

noncomputable section

open Set Function Real Module
open scoped Manifold ContDiff

namespace Canon.Skein

open Bigon (wideRamp)

/-- The map of the plane into itself given by strip coordinates that depend on one coordinate
each. -/
def wedgeMap (X Y : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[wedgeX (X (v 0)) (Y (v 1)), wedgeY (X (v 0)) (Y (v 1))]

lemma isPositiveHalfPlaneChart_wedgeMap {X Y : ℝ → ℝ} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y)
    (hpos : ∀ s t, 0 < deriv X s * deriv Y t) (hXi : Injective X) (hYi : Injective Y)
    (hclose : ∀ s t, |X s - X t| < 2) (h0 : ∀ t, 0 ≤ sin (π * X t) ↔ 0 ≤ t) :
    IsPositiveHalfPlaneChart (ManifoldOrientation.halfSpace 2)
      fun p => planeCoords (wedgeMap X Y p.1 0) (wedgeMap X Y p.1 1) := by
  have hp : ∀ i, ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => v i := fun i =>
    contDiff_piLp_apply 2 (i := i)
  have hc : ContDiff ℝ ∞ (wedgeMap X Y) := contDiff_euclidean.2 fun l => by
    fin_cases l
    · exact (contDiff_wedge (hX.comp (hp 0)) (hY.comp (hp 1))).1
    · exact (contDiff_wedge (hX.comp (hp 0)) (hY.comp (hp 1))).2
  refine isPositiveHalfPlaneChart_planeCoords hc (fun v w e => ?_) (fun v => ?_) fun v => ?_
  · have e₀ : wedgeX (X (v 0)) (Y (v 1)) = wedgeX (X (w 0)) (Y (w 1)) := congrArg (· 0) e
    have e₁ : wedgeY (X (v 0)) (Y (v 1)) = wedgeY (X (w 0)) (Y (w 1)) := congrArg (· 1) e
    have he : exp (Y (v 1)) = exp (Y (w 1)) := by
      have h := sq_wedge (X (v 0)) (Y (v 1))
      rw [e₀, e₁, sq_wedge] at h
      exact ((sq_eq_sq₀ (exp_pos _).le (exp_pos _).le).1 h).symm
    have hs : sin (π * X (v 0)) = sin (π * X (w 0)) :=
      mul_left_cancel₀ (exp_pos (Y (w 1))).ne' (by simpa [wedgeX, he] using e₀)
    have hcs : cos (π * X (v 0)) = cos (π * X (w 0)) :=
      mul_left_cancel₀ (exp_pos (Y (w 1))).ne' (by simpa [wedgeY, he] using e₁)
    have h1 : cos (π * X (v 0) - π * X (w 0)) = 1 := by
      rw [cos_sub, hs, hcs, ← sq, ← sq, cos_sq_add_sin_sq]
    obtain ⟨hlo, hhi⟩ := abs_lt.1 (hclose (v 0) (w 0))
    have h2 : π * X (v 0) - π * X (w 0) = 0 :=
      (cos_eq_one_iff_of_lt_of_lt (by nlinarith [pi_pos]) (by nlinarith [pi_pos])).1 h1
    refine PiLp.ext fun l => ?_
    fin_cases l
    · exact hXi (mul_left_cancel₀ pi_ne_zero (sub_eq_zero.1 h2))
    · exact hYi (exp_injective he)
  · show 0 ≤ wedgeX (X (v 0)) (Y (v 1)) ↔ 0 ≤ v 0
    rw [wedgeX, mul_nonneg_iff_of_pos_left (exp_pos _)]
    exact h0 _
  · set S := sin (π * X (v 0))
    set C := cos (π * X (v 0))
    set E := exp (Y (v 1))
    have key : ∀ e : EuclideanSpace ℝ (Fin 2), fderiv ℝ (wedgeMap X Y) v e =
        !₂[E * (S * (deriv Y (v 1) * e 1) + C * (π * (deriv X (v 0) * e 0))),
          E * (C * (deriv Y (v 1) * e 1) - S * (π * (deriv X (v 0) * e 0)))] := by
      intro e
      have hl : HasDerivAt (fun s : ℝ => v + s • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add v
      have hi : ∀ l, HasDerivAt (fun s : ℝ => (v + s • e) l) (e l) 0 := fun l =>
        (EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt.comp_hasDerivAt 0 hl
      have hX' : HasDerivAt (fun s : ℝ => X ((v + s • e) 0)) (deriv X (v 0) * e 0) 0 :=
        (hX.differentiable (by simp) _).hasDerivAt.comp_of_eq (0 : ℝ) (hi 0) (by simp)
      have hY' : HasDerivAt (fun s : ℝ => Y ((v + s • e) 1)) (deriv Y (v 1) * e 1) 0 :=
        (hY.differentiable (by simp) _).hasDerivAt.comp_of_eq (0 : ℝ) (hi 1) (by simp)
      obtain ⟨k₀, k₁⟩ := hasDerivAt_wedge hX' hY'
      simp only [zero_smul, add_zero] at k₀ k₁
      have hP := (hc.differentiable (by simp) v).hasFDerivAt
      refine PiLp.ext fun l => ?_
      have h := ((EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt.comp v hP).comp_hasDerivAt_of_eq
        (0 : ℝ) hl (by simp)
      fin_cases l
      exacts [h.unique k₀, h.unique k₁]
    simp only [key, SmoothDisc.cross]
    have hu : S ^ 2 + C ^ 2 = 1 := sin_sq_add_cos_sq _
    have := mul_pos (mul_pos (pow_pos (exp_pos (Y (v 1))) 2) pi_pos) (hpos (v 0) (v 1))
    simp
    linear_combination this - E ^ 2 * π * deriv X (v 0) * deriv Y (v 1) * hu

/-- The strip coordinate across in the window at the edge `x = 0`. -/
def windowX (t : ℝ) : ℝ := wideRamp t / 256

lemma hasDerivAt_windowX (t : ℝ) : HasDerivAt windowX (Bigon.wideWeight t / 256) t :=
  (Bigon.hasDerivAt_wideRamp t).div_const 256

lemma contDiff_windowX : ContDiff ℝ ∞ windowX := Bigon.contDiff_wideRamp.div_const 256

lemma abs_windowX_lt (t : ℝ) : |windowX t| < 1 / 4 := by
  rw [windowX, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 256), div_lt_iff₀ (by norm_num)]
  linarith [Bigon.abs_wideRamp_lt t]

/-- The strip coordinate across in the chart off the edge `x = 0`. -/
def offEdgeX (t : ℝ) : ℝ := 1 - 2 * arctan t / π

lemma hasDerivAt_offEdgeX (t : ℝ) : HasDerivAt offEdgeX (-(2 * (1 / (1 + t ^ 2)) / π)) t :=
  (((hasDerivAt_arctan t).const_mul 2).div_const π).const_sub 1

lemma contDiff_offEdgeX : ContDiff ℝ ∞ offEdgeX :=
  contDiff_const.sub ((contDiff_const.mul contDiff_arctan).div_const π)

lemma offEdgeX_mem (t : ℝ) : offEdgeX t ∈ Ioo (0 : ℝ) 2 := by
  have := arctan_lt_pi_div_two t
  have := neg_pi_div_two_lt_arctan t
  constructor <;> rw [offEdgeX]
  · rw [sub_pos, div_lt_one pi_pos]; linarith
  · rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ pi_pos]; linarith

namespace IsCornerChart

variable {S : MarkedSurface} {p : S.carrier} {ψ : EuclideanHalfSpace 2 → S.carrier}
  (hψ : IsCornerChart S p ψ)

include hψ in
lemma wedgeMap_mem_punctured {X Y : ℝ → ℝ} {v : EuclideanSpace ℝ (Fin 2)}
    (h : 0 ≤ wedgeMap X Y v 0) :
    ψ (planeCoords (wedgeMap X Y v 0) (wedgeMap X Y v 1)) ∈ S.punctured := by
  refine hψ.ne_marked_of_ne_zero h ?_
  by_contra hn
  push Not at hn
  have := sq_wedge (X (v 0)) (Y (v 1))
  change wedgeX (X (v 0)) (Y (v 1)) = 0 ∧ wedgeY (X (v 0)) (Y (v 1)) = 0 at hn
  rw [hn.1, hn.2] at this
  nlinarith [exp_pos (Y (v 1))]

/-- A map in strip coordinates read about the marked point. -/
def wedgeChart (X Y : ℝ → ℝ) (h : ∀ v : EuclideanHalfSpace 2, 0 ≤ wedgeMap X Y v.1 0)
    (v : EuclideanHalfSpace 2) : S.punctured :=
  ⟨ψ (planeCoords (wedgeMap X Y v.1 0) (wedgeMap X Y v.1 1)), hψ.wedgeMap_mem_punctured (h v)⟩

lemma isPositiveHalfPlaneChart_wedgeChart {X Y : ℝ → ℝ} (hX : ContDiff ℝ ∞ X)
    (hY : ContDiff ℝ ∞ Y) (hpos : ∀ s t, 0 < deriv X s * deriv Y t) (hXi : Injective X)
    (hYi : Injective Y) (hclose : ∀ s t, |X s - X t| < 2)
    (h0 : ∀ t, 0 ≤ sin (π * X t) ↔ 0 ≤ t)
    (h : ∀ v : EuclideanHalfSpace 2, 0 ≤ wedgeMap X Y v.1 0) :
    IsPositiveHalfPlaneChart S.puncturedOrientation (hψ.wedgeChart X Y h) := by
  have hf := hψ.chart.comp (isPositiveHalfPlaneChart_wedgeMap hX hY hpos hXi hYi hclose h0)
  have hs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (hψ.wedgeChart X Y h) :=
    (ContMDiff.subtypeVal_comp_iff S.punctured _).1 hf.2.1
  exact ⟨Topology.IsOpenEmbedding.of_comp _ S.punctured.isOpen.isOpenEmbedding_subtypeVal hf.1, hs,
    fun v => (isPositiveFrame_restrict_iff (hs.mdifferentiableAt (by simp)) _).1 (hf.2.2 v)⟩

lemma windowX_nonneg {t : ℝ} (ht : 0 ≤ t) : windowX t ∈ Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (Bigon.wideRamp_zero ▸ Bigon.strictMono_wideRamp.monotone ht) (by norm_num),
    ?_⟩
  linarith [(abs_lt.1 (abs_windowX_lt t)).2]

/-- The window at the edge before the marked point. -/
def cornerWindow : EuclideanHalfSpace 2 → S.punctured :=
  hψ.wedgeChart windowX id fun v => wedgeX_nonneg (windowX_nonneg v.2) _

theorem isPositiveHalfPlaneChart_cornerWindow :
    IsPositiveHalfPlaneChart S.puncturedOrientation hψ.cornerWindow := by
  have hmono : StrictMono windowX := fun s t h =>
    div_lt_div_of_pos_right (Bigon.strictMono_wideRamp h) (by norm_num)
  have h0 : windowX 0 = 0 := by simp [windowX, Bigon.wideRamp_zero]
  refine hψ.isPositiveHalfPlaneChart_wedgeChart contDiff_windowX
    contDiff_id (fun s t => ?_) hmono.injective injective_id (fun s t => ?_) (fun t => ?_) _
  · simp [(hasDerivAt_windowX s).deriv, Bigon.wideWeight_pos s]
  · linarith [abs_sub (windowX s) (windowX t), abs_windowX_lt s, abs_windowX_lt t]
  · obtain ⟨hlo, hhi⟩ := abs_lt.1 (abs_windowX_lt t)
    refine ⟨fun h => not_lt.1 fun hn => ?_, fun h => ?_⟩
    · have hx : windowX t < 0 := h0 ▸ hmono hn
      exact absurd h (sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg pi_pos hx)
        (by nlinarith [pi_pos])).not_ge
    · exact sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le (windowX_nonneg h).1)
        (mul_le_of_le_one_right pi_pos.le (windowX_nonneg h).2)

lemma offEdgeX_le_one {t : ℝ} (ht : 0 ≤ t) : offEdgeX t ∈ Icc (0 : ℝ) 1 :=
  ⟨(offEdgeX_mem t).1.le, sub_le_self _ (div_nonneg (mul_nonneg two_pos.le
    (arctan_zero ▸ arctan_strictMono.monotone ht)) pi_pos.le)⟩

/-- The chart of the wedge off the edge before the marked point. -/
def offEdgeChart : EuclideanHalfSpace 2 → S.punctured :=
  hψ.wedgeChart offEdgeX (fun t => -t) fun v => wedgeX_nonneg (offEdgeX_le_one v.2) _

theorem isPositiveHalfPlaneChart_offEdgeChart :
    IsPositiveHalfPlaneChart S.puncturedOrientation hψ.offEdgeChart := by
  refine hψ.isPositiveHalfPlaneChart_wedgeChart
    contDiff_offEdgeX contDiff_neg
    (fun s t => ?_) (fun s t h => ?_) neg_injective (fun s t => ?_) (fun t => ?_) _
  · rw [(hasDerivAt_offEdgeX s).deriv, deriv_neg]
    have : 0 < 2 * (1 / (1 + s ^ 2)) / π := by positivity
    linarith
  · exact arctan_strictMono.injective (mul_left_cancel₀ two_ne_zero
      ((div_left_inj' pi_ne_zero).1 (sub_right_injective h)))
  · obtain ⟨a, b⟩ := offEdgeX_mem s
    obtain ⟨c, d⟩ := offEdgeX_mem t
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  · obtain ⟨a, b⟩ := offEdgeX_mem t
    have e : π * offEdgeX t = π - 2 * arctan t := by rw [offEdgeX]; field_simp
    rw [e, sin_pi_sub, sin_two_mul, sin_arctan, cos_arctan]
    constructor
    · intro h
      by_contra hn
      have : 0 < √(1 + t ^ 2) := sqrt_pos.2 (by positivity)
      have : 2 * (t / √(1 + t ^ 2)) * (1 / √(1 + t ^ 2)) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos
          (div_neg_of_neg_of_pos (not_le.1 hn) ‹_›)) (by positivity)
      linarith
    · intro h; positivity

lemma cornerWindow_eq {v : EuclideanHalfSpace 2} :
    hψ.cornerWindow v = hψ.wedgePoint (windowX (v.1 0)) (v.1 1) :=
  Subtype.ext (hψ.val_wedgePoint (windowX_nonneg v.2) _).symm

/-- Every point with a positive coordinate across the strip is in the chart off the edge. -/
lemma exists_offEdgeChart_eq {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) (y : ℝ) :
    ∃ v : EuclideanHalfSpace 2, v.1 1 = -y ∧ hψ.offEdgeChart v = hψ.wedgePoint x y := by
  have hθ : π / 2 * (1 - x) ∈ Ioo (-(π / 2)) (π / 2) := by
    constructor <;> nlinarith [pi_pos, hx.1, hx.2]
  have ht : 0 ≤ tan (π / 2 * (1 - x)) := tan_nonneg_of_nonneg_of_le_pi_div_two
    (mul_nonneg (by positivity) (sub_nonneg.2 hx.2)) hθ.2.le
  refine ⟨planeCoords (tan (π / 2 * (1 - x))) (-y), planeCoords_one ht, Subtype.ext ?_⟩
  rw [hψ.val_wedgePoint ⟨hx.1.le, hx.2⟩]
  simp only [offEdgeChart, wedgeChart, wedgeMap, planeCoords_zero ht, planeCoords_one ht,
    neg_neg]
  have e : offEdgeX (tan (π / 2 * (1 - x))) = x := by
    rw [offEdgeX, arctan_tan hθ.1 hθ.2]
    field_simp
    ring
  simp [e]

end IsCornerChart

end Canon.Skein

end
