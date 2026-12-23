import Canon.Other.Proofs.Knot.Framed.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The site of a detour in space

A chart carries a thickened square less a disc into space, affinely along the verticals.  In it a
component of a framed link runs along the line `y = -3` with the planar framing, another one is
the unit circle with the radial framing, and nothing else comes near.  The first component may
then be replaced by the graph of any function which is `-3` far out and passes outside the unit
circle, and the second moved down towards the circle of radius two, with framings turning
upwards.

## Main definitions

* `HandleCalculus.Detour.box`, `HandleCalculus.Detour.IsModelChart`
* `HandleCalculus.Detour.IsSite`
* `HandleCalculus.Detour.Profile`, `HandleCalculus.Detour.lineCurve`,
  `HandleCalculus.Detour.circleCurve`
-/

noncomputable section

open Set Filter Real Canon
open scoped ContDiff Topology

namespace HandleCalculus.Detour

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev Model := (ℝ × ℝ) × ℝ

/-- The square `|x|, |y| < 5` less the disc of squared radius `1 - η`, thickened to height `δ`. -/
def box (η δ : ℝ) : Set Model :=
  {p | 1 - η < p.1.1 ^ 2 + p.1.2 ^ 2 ∧ |p.1.1| < 5 ∧ |p.1.2| < 5 ∧ |p.2| < δ}

/-- The box is open. -/
theorem isOpen_box (η δ : ℝ) : IsOpen (box η δ) := by
  simp only [box, ofPred_and]
  exact (isOpen_lt continuous_const (by fun_prop)).inter ((isOpen_lt (by fun_prop)
    continuous_const).inter ((isOpen_lt (by fun_prop) continuous_const).inter
      (isOpen_lt (by fun_prop) continuous_const)))

/-- A smooth chart of the box in space which is affine along the verticals. -/
structure IsModelChart (η δ : ℝ) (q : Model → E3) : Prop where
  /-- The margin inside the unit circle. -/
  η_pos : 0 < η
  /-- The height. -/
  δ_pos : 0 < δ
  /-- The chart is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ q (box η δ)
  /-- The chart is injective. -/
  injOn : InjOn q (box η δ)
  /-- The differential is injective. -/
  fderiv_injective : ∀ p ∈ box η δ, Function.Injective (fderiv ℝ q p)
  /-- The chart is affine along the verticals. -/
  affine : ∀ p ∈ box η δ, q p = q (p.1, 0) + p.2 • fderiv ℝ q (p.1, 0) (0, 1)

namespace IsModelChart

variable {η δ : ℝ} {q : Model → E3} (hq : IsModelChart η δ q)
include hq

/-- The chart is differentiable in the box. -/
theorem hasFDerivAt {p : Model} (hp : p ∈ box η δ) : HasFDerivAt q (fderiv ℝ q p) p :=
  ((hq.contDiffOn.contDiffAt ((isOpen_box η δ).mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt

/-- Points of the plane outside the unit circle lie in the box. -/
theorem mem_box_plane {P : ℝ × ℝ} (h : 1 ≤ P.1 ^ 2 + P.2 ^ 2) (h1 : |P.1| < 5) (h2 : |P.2| < 5) :
    ((P, 0) : Model) ∈ box η δ :=
  ⟨by linarith [hq.η_pos], h1, h2, by simpa using hq.δ_pos⟩

/-- The differential of the chart sees the vertical vector as constant along verticals. -/
theorem fderiv_vertical {p : Model} (hp : p ∈ box η δ) :
    fderiv ℝ q p (0, 1) = fderiv ℝ q (p.1, 0) (0, 1) := by
  have h1 : HasDerivAt (fun z => q (p.1, z)) (fderiv ℝ q p (0, 1)) p.2 :=
    (hq.hasFDerivAt hp).comp_hasDerivAt_of_eq p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)) rfl
  have h2 : (fun z => q (p.1, z)) =ᶠ[𝓝 p.2]
      fun z => q (p.1, 0) + z • fderiv ℝ q (p.1, 0) (0, 1) := by
    filter_upwards [((continuous_const.prodMk continuous_id).isOpen_preimage _
      (isOpen_box η δ)).mem_nhds (show p.2 ∈ (fun z : ℝ => (p.1, z)) ⁻¹' box η δ from hp)]
      with z hz
    exact hq.affine (p.1, z) hz
  have h3 : HasDerivAt (fun z : ℝ => q (p.1, 0) + z • fderiv ℝ q (p.1, 0) (0, 1))
      (fderiv ℝ q (p.1, 0) (0, 1)) p.2 := by
    simpa using ((hasDerivAt_id' p.2).smul_const (fderiv ℝ q (p.1, 0) (0, 1))).const_add
      (q (p.1, 0))
  exact h1.unique (h3.congr_of_eventuallyEq h2)

end IsModelChart

/-- The parameter of the window: `32 π` times the signed distance to the integers. -/
def windowX (t : ℝ) : ℝ := 32 * π * (t - round t)

/-- The window repeats with period one. -/
theorem windowX_periodic : Function.Periodic windowX 1 := fun t => by
  simp [windowX, round_add_one]

/-- Parameters of the window of one value differ by integers. -/
theorem exists_int_of_windowX_eq {s t : ℝ} (h : windowX s = windowX t) :
    ∃ k : ℤ, t = s + k := by
  refine ⟨round t - round s, ?_⟩
  have := mul_left_cancel₀ (by positivity : (32 * π : ℝ) ≠ 0) h
  push_cast
  linarith

/-- A time in the window has its place. -/
theorem windowX_add_int {X : ℝ} (hX : |X| < 5) (k : ℤ) : windowX (X / (32 * π) + k) = X := by
  have hlt : |X / (32 * π)| < 1 / 2 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 32 * π), div_lt_iff₀ (by positivity)]
    nlinarith [pi_gt_three]
  have h0 : round (X / (32 * π)) = 0 := by
    rw [round_eq_zero_iff]
    obtain ⟨a, b⟩ := abs_lt.1 hlt
    exact ⟨by linarith, b⟩
  rw [windowX, round_add_intCast, h0]
  field_simp
  ring_nf

/-- Near a time in the window the parameter is affine. -/
theorem eventually_windowX {t₀ : ℝ} (h : |windowX t₀| < 5) :
    ∀ᶠ t in 𝓝 t₀, windowX t = 32 * π * (t - round t₀) ∧ |windowX t| < 5 := by
  have hc : ContinuousAt (fun t : ℝ => 32 * π * (t - round t₀)) t₀ := by fun_prop
  filter_upwards [hc.abs.eventually_lt continuousAt_const h] with t ht
  have e := windowX_add_int (X := 32 * π * (t - round t₀)) ht (round t₀)
  rw [mul_div_cancel_left₀ _ (by positivity : (32 * π : ℝ) ≠ 0), sub_add_cancel] at e
  exact ⟨e, e.symm ▸ ht⟩

/-- The window is left in an open set of times. -/
theorem eventually_lt_abs_windowX {t₀ c : ℝ} (h : c < |windowX t₀|) :
    ∀ᶠ t in 𝓝 t₀, c < |windowX t| := by
  rcases lt_or_ge c 0 with hc | hc
  · exact Eventually.of_forall fun t => hc.trans_le (abs_nonneg _)
  have h32 : (0 : ℝ) < 32 * π := by positivity
  have hd : c / (32 * π) < |t₀ - round t₀| := by
    rw [div_lt_iff₀ h32]
    rwa [windowX, abs_mul, abs_of_pos h32, mul_comm] at h
  filter_upwards [Metric.ball_mem_nhds t₀ (sub_pos.2 hd)] with t ht
  rw [Metric.mem_ball, Real.dist_eq] at ht
  rw [windowX, abs_mul, abs_of_pos h32]
  have h2 := round_le t₀ (round t)
  have h3 := abs_sub_le t₀ t (round t : ℝ)
  rw [abs_sub_comm t₀ t] at h3
  have : c / (32 * π) < |t - round t| := by linarith
  rw [div_lt_iff₀ h32] at this
  linarith

/-- A function on the line whose graph may carry the detour: `-3` far out, below five in height,
outside the unit circle. -/
structure Profile (f : ℝ → ℝ) : Prop where
  /-- The function is smooth. -/
  contDiff : ContDiff ℝ ∞ f
  /-- Far out it is the line. -/
  eq_of_large : ∀ x, 9 ≤ x ^ 2 → f x = -3
  /-- It stays in the square. -/
  abs_lt : ∀ x, |f x| < 5
  /-- It passes outside the unit circle. -/
  one_lt : ∀ x, 1 < x ^ 2 + f x ^ 2

/-- The share of the vertical in the framing, whole where the band is. -/
def turnShare (x : ℝ) : ℝ :=
  smoothTransition (((24 / 5) ^ 2 - x ^ 2) / ((24 / 5) ^ 2 - (9 / 2) ^ 2))

/-- The share is smooth. -/
theorem contDiff_turnShare : ContDiff ℝ ∞ turnShare :=
  smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)

/-- Inside `|x| ≤ 9/2` the share is whole. -/
theorem turnShare_of_small {x : ℝ} (h : x ^ 2 ≤ (9 / 2) ^ 2) : turnShare x = 1 :=
  smoothTransition.one_of_one_le (by rw [one_le_div (by norm_num)]; linarith)

/-- Beyond `|x| = 24/5` there is none. -/
theorem turnShare_of_large {x : ℝ} (h : (24 / 5) ^ 2 ≤ x ^ 2) : turnShare x = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))

variable (q : Model → E3)

open Classical in
/-- The curve `c` with its window replaced by the graph of `f`. -/
def lineCurve (c : ℝ → E3) (f : ℝ → ℝ) (t : ℝ) : E3 :=
  if |windowX t| < 5 then q ((windowX t, f (windowX t)), 0) else c t

/-- The planar vector turned upwards by the share `σ`. -/
def lineVector (σ x : ℝ) : Model := ((0, (1 - σ * turnShare x) / 8), σ * turnShare x)

open Classical in
/-- The field `v` with its window turned upwards by the share `σ` along the graph of `f`. -/
def lineField (v : ℝ → E3) (f : ℝ → ℝ) (σ t : ℝ) : E3 :=
  if |windowX t| < 5 then
    fderiv ℝ q ((windowX t, f (windowX t)), 0) (lineVector σ (windowX t))
  else v t

/-- The point of the lowered circle of radius `1 + τ`. -/
def circlePoint (δ τ t : ℝ) : Model :=
  (((1 + τ) * cos (2 * π * t), (1 + τ) * sin (2 * π * t)), -(τ * δ / 2))

/-- The radial vector turned upwards by the share `τ`. -/
def circleVector (τ t : ℝ) : Model :=
  (((1 - τ) / 8 * cos (2 * π * t), (1 - τ) / 8 * sin (2 * π * t)), τ)

/-- The lowered circle. -/
def circleCurve (δ τ t : ℝ) : E3 := q (circlePoint δ τ t)

/-- The field along the lowered circle. -/
def circleField (δ τ t : ℝ) : E3 := fderiv ℝ q (circlePoint δ τ t) (circleVector τ t)

variable {q}

/-- The component `i` of `U` runs along the line of the chart `q` and `j` is its unit circle,
both framed by the plane, and nothing else comes into the box. -/
structure IsSite (U : SpatialFramedLink) (i j : Fin U.numComponents) (η δ : ℝ) (q : Model → E3) :
    Prop where
  /-- The chart. -/
  chart : IsModelChart η δ q
  /-- The components differ. -/
  ne : i ≠ j
  /-- The line. -/
  line : ∀ X, |X| < 5 → U.curve i (X / (32 * π)) = q ((X, -3), 0) ∧
    U.framing i (X / (32 * π)) = fderiv ℝ q ((X, -3), 0) ((0, 1 / 8), 0)
  /-- The component meets the box along the line only. -/
  window : ∀ t, U.curve i t ∈ q '' box η δ → |windowX t| < 5
  /-- The circle. -/
  circle : ∀ t, U.curve j t = q ((cos (2 * π * t), sin (2 * π * t)), 0) ∧
    U.framing j t = fderiv ℝ q ((cos (2 * π * t), sin (2 * π * t)), 0)
      ((cos (2 * π * t) / 8, sin (2 * π * t) / 8), 0)
  /-- The other components avoid the box. -/
  others : ∀ l, l ≠ i → l ≠ j → ∀ t, U.curve l t ∉ q '' box η δ

end HandleCalculus.Detour

end
