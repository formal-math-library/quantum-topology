import Canon.Other.Proofs.Lemmas.TQFT.Surface.Basic
import Canon.Other.Proofs.Lemmas.TQFT.Surface.Straighten
import Canon.Other.Proofs.Lemmas.Manifold.Disc.Morse
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A critical point in its box, and the function pushed off it

A standard Morse function with a single critical point is, in a square around it, its value plus a
signed sum of squares. Adding a small multiple `δ` of a bump on the square moves the critical
value by `δ` and leaves the point the only critical one, so that the old critical level becomes a
regular level which differs from it only inside the square.

## Main definitions

* `CriticalBox W f r σ τ`: the square of half-side `r` around the one critical point.
* `CriticalBox.perturb`: the function with the bump added.

## Main results

* `exists_criticalBox`: every standard function with one critical point has such squares.
* `CriticalBox.eventually_isStandardMorse_perturb`: for small `δ` the new function is standard,
  with the same single critical point.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.TQFT

theorem mem_square_iff {r : ℝ} {q : ℝ × ℝ} :
    q ∈ Metric.ball (0 : ℝ × ℝ) r ↔ |q.1| < r ∧ |q.2| < r := by
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs]

theorem abs_signedSquares_lt {σ τ r : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) {q : ℝ × ℝ}
    (hq : q ∈ Metric.ball (0 : ℝ × ℝ) r) : |signedSquares σ τ q| < 2 * r ^ 2 := by
  obtain ⟨h₁, h₂⟩ := mem_square_iff.1 hq
  have e₁ : q.1 ^ 2 < r ^ 2 := sq_lt_sq' (abs_lt.1 h₁).1 (abs_lt.1 h₁).2
  have e₂ : q.2 ^ 2 < r ^ 2 := sq_lt_sq' (abs_lt.1 h₂).1 (abs_lt.1 h₂).2
  rw [signedSquares, abs_lt]
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;>
    constructor <;> nlinarith [sq_nonneg q.1, sq_nonneg q.2]

/-- The first factor of the bump: `1` for `u² ≤ a²` and `0` for `4 a² ≤ u²`. -/
def narrowBump (a u : ℝ) : ℝ := Real.smoothTransition ((4 * a ^ 2 - u ^ 2) / (3 * a ^ 2))

/-- The second factor of the bump: `1` for `v² ≤ 12 a²` and `0` for `16 a² ≤ v²`. -/
def wideBump (a v : ℝ) : ℝ := Real.smoothTransition ((16 * a ^ 2 - v ^ 2) / (4 * a ^ 2))

/-- The bump on the box `|u| ≤ 2 a`, `|v| ≤ 4 a`. -/
def boxBump (a : ℝ) (q : ℝ × ℝ) : ℝ := narrowBump a q.1 * wideBump a q.2

section Bump

variable {a : ℝ} (ha : 0 < a)

include ha in
theorem narrowBump_eq_one {u : ℝ} (h : u ^ 2 ≤ a ^ 2) : narrowBump a u = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).2 (by linarith))

include ha in
theorem narrowBump_eq_zero {u : ℝ} (h : 4 * a ^ 2 ≤ u ^ 2) : narrowBump a u = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))

include ha in
theorem wideBump_eq_one {v : ℝ} (h : v ^ 2 ≤ 12 * a ^ 2) : wideBump a v = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).2 (by linarith))

include ha in
theorem wideBump_eq_zero {v : ℝ} (h : 16 * a ^ 2 ≤ v ^ 2) : wideBump a v = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))

theorem narrowBump_mem (u : ℝ) : narrowBump a u ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem wideBump_mem (v : ℝ) : wideBump a v ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem boxBump_mem (q : ℝ × ℝ) : boxBump a q ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (narrowBump_mem q.1).1 (wideBump_mem q.2).1,
    mul_le_one₀ (narrowBump_mem q.1).2 (wideBump_mem q.2).1 (wideBump_mem q.2).2⟩

theorem contDiff_narrowBump : ContDiff ℝ ∞ (narrowBump a) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)

theorem contDiff_wideBump : ContDiff ℝ ∞ (wideBump a) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)

theorem contDiff_boxBump : ContDiff ℝ ∞ (boxBump a) :=
  (contDiff_narrowBump.comp contDiff_fst).mul (contDiff_wideBump.comp contDiff_snd)

include ha in
theorem boxBump_eq_zero {q : ℝ × ℝ} (h : 4 * a ^ 2 ≤ q.1 ^ 2 ∨ 16 * a ^ 2 ≤ q.2 ^ 2) :
    boxBump a q = 0 := by
  rcases h with h | h
  · simp [boxBump, narrowBump_eq_zero ha h]
  · simp [boxBump, wideBump_eq_zero ha h]

include ha in
theorem boxBump_eq_one {q : ℝ × ℝ} (hq : q ∈ Metric.ball (0 : ℝ × ℝ) a) : boxBump a q = 1 := by
  obtain ⟨h₁, h₂⟩ := mem_square_iff.1 hq
  have e₁ : q.1 ^ 2 < a ^ 2 := sq_lt_sq' (abs_lt.1 h₁).1 (abs_lt.1 h₁).2
  have e₂ : q.2 ^ 2 < a ^ 2 := sq_lt_sq' (abs_lt.1 h₂).1 (abs_lt.1 h₂).2
  rw [boxBump, narrowBump_eq_one ha e₁.le, wideBump_eq_one ha (by nlinarith), one_mul]

include ha in
theorem sq_le_of_deriv_narrowBump_ne_zero {u : ℝ} (h : deriv (narrowBump a) u ≠ 0) :
    a ^ 2 ≤ u ^ 2 := by
  by_contra! hu
  refine h ?_
  have he : narrowBump a =ᶠ[𝓝 u] fun _ => (1 : ℝ) := by
    filter_upwards [(continuous_pow 2).continuousAt.preimage_mem_nhds (Iio_mem_nhds hu)] with x hx
    exact narrowBump_eq_one ha (le_of_lt hx)
  rw [he.deriv_eq, deriv_const]

include ha in
theorem sq_le_of_deriv_wideBump_ne_zero {v : ℝ} (h : deriv (wideBump a) v ≠ 0) :
    a ^ 2 ≤ v ^ 2 := by
  by_contra! hv
  refine h ?_
  have he : wideBump a =ᶠ[𝓝 v] fun _ => (1 : ℝ) := by
    filter_upwards [(continuous_pow 2).continuousAt.preimage_mem_nhds (Iio_mem_nhds hv)] with x hx
    exact wideBump_eq_one ha (by nlinarith [show x ^ 2 < a ^ 2 from hx])
  rw [he.deriv_eq, deriv_const]

include ha in
theorem exists_deriv_bump_bound :
    ∃ C, ∀ u, |deriv (narrowBump a) u| ≤ C ∧ |deriv (wideBump a) u| ≤ C := by
  have hb : ∀ β : ℝ → ℝ, ContDiff ℝ ∞ β → (∀ u, 16 * a ^ 2 ≤ u ^ 2 → β u = 0) →
      ∃ C, ∀ u, |deriv β u| ≤ C := by
    intro β hβ hz
    have hs : HasCompactSupport β := by
      refine HasCompactSupport.intro (isCompact_Icc (a := -(4 * a)) (b := 4 * a))
        fun u hu => hz u ?_
      simp only [mem_Icc, not_and_or, not_le] at hu
      rcases hu with hu | hu <;> nlinarith
    obtain ⟨C, hC⟩ := hs.deriv.exists_bound_of_continuous (hβ.continuous_deriv (by simp))
    exact ⟨C, hC⟩
  obtain ⟨C₁, h₁⟩ := hb _ (contDiff_narrowBump (a := a))
    fun u hu => narrowBump_eq_zero ha (by nlinarith)
  obtain ⟨C₂, h₂⟩ := hb _ (contDiff_wideBump (a := a)) fun u hu => wideBump_eq_zero ha hu
  exact ⟨max C₁ C₂, fun u => ⟨(h₁ u).trans (le_max_left _ _), (h₂ u).trans (le_max_right _ _)⟩⟩

include ha in
/-- A small multiple of the bump adds no critical point to a signed sum of squares. -/
theorem eventually_fderiv_signedSquares_ne {σ τ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hτ : τ = 1 ∨ τ = -1) (c : ℝ) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ q : ℝ × ℝ,
      fderiv ℝ (fun q => c + signedSquares σ τ q + δ * boxBump a q) q = 0 → q = 0 := by
  obtain ⟨C, hC⟩ := exists_deriv_bump_bound ha
  have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), |δ| * C < a :=
    (((continuous_abs.mul continuous_const).tendsto' 0 0 (by simp)).eventually (gt_mem_nhds ha))
  filter_upwards [hev] with δ hδ q hq
  have hd : Differentiable ℝ fun q => c + signedSquares σ τ q + δ * boxBump a q := by
    refine (ContDiff.differentiable (n := ∞) ?_ (by simp))
    unfold signedSquares
    exact ((contDiff_const.add ((contDiff_const.mul (contDiff_fst.pow 2)).add
      (contDiff_const.mul (contDiff_snd.pow 2)))).add (contDiff_const.mul contDiff_boxBump))
  have h0 := (hd q).hasFDerivAt
  rw [hq] at h0
  have e₁ : 2 * σ * q.1 + δ * (deriv (narrowBump a) q.1 * wideBump a q.2) = 0 := by
    have hl : HasDerivAt (fun t : ℝ => (t, q.2)) (1, 0) q.1 :=
      (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
    have h₁ := h0.comp_hasDerivAt (f := fun t : ℝ => (t, q.2)) q.1 hl
    have h₂ : HasDerivAt (fun t => c + (σ * t ^ 2 + τ * q.2 ^ 2) +
        δ * (narrowBump a t * wideBump a q.2))
        (2 * σ * q.1 + δ * (deriv (narrowBump a) q.1 * wideBump a q.2)) q.1 := by
      refine (((((hasDerivAt_pow 2 q.1).const_mul σ).add_const _).const_add c).add
        ((((contDiff_narrowBump.differentiable (by simp) q.1).hasDerivAt).mul_const _).const_mul
          δ)).congr_deriv ?_
      ring
    exact h₂.unique (h₁.congr_deriv (by simp))
  have e₂ : 2 * τ * q.2 + δ * (narrowBump a q.1 * deriv (wideBump a) q.2) = 0 := by
    have hl : HasDerivAt (fun t : ℝ => (q.1, t)) (0, 1) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
    have h₁ := h0.comp_hasDerivAt (f := fun t : ℝ => (q.1, t)) q.2 hl
    have h₂ : HasDerivAt (fun t => c + (σ * q.1 ^ 2 + τ * t ^ 2) +
        δ * (narrowBump a q.1 * wideBump a t))
        (2 * τ * q.2 + δ * (narrowBump a q.1 * deriv (wideBump a) q.2)) q.2 := by
      refine (((((hasDerivAt_pow 2 q.2).const_mul τ).const_add _).const_add c).add
        ((((contDiff_wideBump.differentiable (by simp) q.2).hasDerivAt).const_mul _).const_mul
          δ)).congr_deriv ?_
      ring
    exact h₂.unique (h₁.congr_deriv (by simp))
  have key : ∀ (s u d w : ℝ), (s = 1 ∨ s = -1) → (d ≠ 0 → a ^ 2 ≤ u ^ 2) → |d| ≤ C →
      w ∈ Icc (0 : ℝ) 1 → 2 * s * u + δ * (d * w) = 0 → u = 0 := by
    intro s u d w hs hsupp hd' hw he
    by_cases hd0 : d = 0
    · subst hd0
      rcases hs with rfl | rfl <;> linarith
    · exfalso
      have hu : a ≤ |u| := by nlinarith [hsupp hd0, sq_abs u, abs_nonneg u]
      have h1 : |2 * s * u| = 2 * |u| := by
        rcases hs with rfl | rfl <;> simp [abs_mul]
      have h2 : |δ * (d * w)| ≤ |δ| * C := by
        rw [abs_mul, abs_mul, abs_of_nonneg hw.1]
        exact mul_le_mul_of_nonneg_left
          ((mul_le_of_le_one_right (abs_nonneg d) hw.2).trans hd') (abs_nonneg δ)
      rw [eq_neg_of_add_eq_zero_left he, abs_neg] at h1
      linarith
  refine Prod.ext ?_ ?_
  · exact key σ q.1 _ _ hσ (sq_le_of_deriv_narrowBump_ne_zero ha) (hC q.1).1 (wideBump_mem q.2) e₁
  · exact key τ q.2 _ _ hτ (sq_le_of_deriv_wideBump_ne_zero ha) (hC q.2).2 (narrowBump_mem q.1)
      (by linarith [e₂, mul_comm (narrowBump a q.1) (deriv (wideBump a) q.2)])

end Bump

variable {X Y : ClosedOrientedManifold 1} {W : Bordism X Y} {f : W.carrier → ℝ} {r σ τ : ℝ}

/-- A square of half-side `r` around the only critical point of a standard Morse function, in
positive coordinates in which the function is its value there plus `σ u² + τ v²`, small enough
that the values on it stay inside the unit interval. -/
structure CriticalBox (W : Bordism X Y) (f : W.carrier → ℝ) (r σ τ : ℝ) where
  /-- The critical point. -/
  centre : W.carrier
  /-- The coordinates. -/
  chart : ℝ × ℝ → W.carrier
  /-- The square is not degenerate. -/
  pos : 0 < r
  /-- The first sign. -/
  sign₁ : σ = 1 ∨ σ = -1
  /-- The second sign. -/
  sign₂ : τ = 1 ∨ τ = -1
  /-- The coordinates are centred at the critical point. -/
  chart_zero : chart 0 = centre
  /-- The coordinates are injective. -/
  injOn : InjOn chart (Metric.ball 0 r)
  /-- The coordinates are a local diffeomorphism. -/
  isLocalDiffeomorphOn :
    IsLocalDiffeomorphOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (collarModel 1) ∞ chart (Metric.ball 0 r)
  /-- The coordinates are positive. -/
  preserves : ∀ q ∈ Metric.ball (0 : ℝ × ℝ) r, PreservesOrientation
    (differential (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (collarModel 1) chart q).toLinearMap
    (planeOrientation.orient q) (W.orientation.orient (chart q))
  /-- The function in these coordinates. -/
  apply_chart : ∀ q ∈ Metric.ball (0 : ℝ × ℝ) r, f (chart q) = f centre + signedSquares σ τ q
  /-- There is no other critical point. -/
  critical_iff : ∀ w, IsCriticalPoint (collarModel 1) f w ↔ w = centre
  /-- The function is standard. -/
  standard : IsStandardMorse W f
  /-- The values on the square stay away from the ends of the interval. -/
  margin : 3 * r ^ 2 < f centre ∧ f centre + 3 * r ^ 2 < 1

/-- A standard function with exactly one critical point has arbitrarily small boxes. -/
theorem exists_criticalBox (hf : IsStandardMorse W f) {z : W.carrier}
    (hz : ∀ w, IsCriticalPoint (collarModel 1) f w ↔ w = z) :
    ∃ σ τ r₀, (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧ 0 < r₀ ∧
      ∀ r ∈ Ioc 0 r₀, Nonempty (CriticalBox W f r σ τ) := by
  obtain ⟨r₁, φ, σ, τ, hr₁, hσ, hτ, hφ0, hinj, hloc, hor, heq⟩ := hf.quadratic ((hz z).2 rfl)
  have hI := hf.adapted.criticalValue_mem_Ioo ((hz z).2 rfl)
  set m := min (f z) (1 - f z) with hm
  have hm0 : 0 < m := lt_min hI.1 (by linarith [hI.2])
  refine ⟨σ, τ, min r₁ (m / 4), hσ, hτ, lt_min hr₁ (by linarith), fun r hr => ?_⟩
  have hsub : Metric.ball (0 : ℝ × ℝ) r ⊆ Metric.ball 0 r₁ :=
    Metric.ball_subset_ball (hr.2.trans (min_le_left _ _))
  have hr4 : r ≤ m / 4 := hr.2.trans (min_le_right _ _)
  have hm1 : m ≤ f z := min_le_left _ _
  have hm2 : m ≤ 1 - f z := min_le_right _ _
  refine ⟨{ centre := z, chart := φ, pos := hr.1, sign₁ := hσ, sign₂ := hτ, chart_zero := hφ0
            injOn := hinj.mono hsub
            isLocalDiffeomorphOn := fun q => hloc ⟨q.1, hsub q.2⟩
            preserves := fun q hq => hor q (hsub hq)
            apply_chart := fun q hq => by rw [heq q (hsub hq), signedSquares]; ring
            critical_iff := hz, standard := hf
            margin := ⟨by nlinarith [hr.1], by nlinarith [hr.1]⟩ }⟩

namespace CriticalBox

variable (B : CriticalBox W f r σ τ)

open Classical in
/-- The bump of the box, extended by zero. -/
def bump (w : W.carrier) : ℝ :=
  if w ∈ B.chart '' Metric.ball 0 r then boxBump (r / 10) (invFunOn B.chart (Metric.ball 0 r) w)
  else 0

/-- The function with `δ` times the bump of the box added. -/
def perturb (δ : ℝ) (w : W.carrier) : ℝ := f w + δ * B.bump w

include B in
theorem radius_pos : 0 < r / 10 := div_pos B.pos (by norm_num)

theorem isLocalDiffeomorphAt {q : ℝ × ℝ} (hq : q ∈ Metric.ball (0 : ℝ × ℝ) r) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (collarModel 1) ∞ B.chart q :=
  B.isLocalDiffeomorphOn ⟨q, hq⟩

theorem contMDiffAt_chart {q : ℝ × ℝ} (hq : q ∈ Metric.ball (0 : ℝ × ℝ) r) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (collarModel 1) ∞ B.chart q :=
  (B.isLocalDiffeomorphAt hq).contMDiffAt

include B in
theorem zero_mem : (0 : ℝ × ℝ) ∈ Metric.ball (0 : ℝ × ℝ) r := Metric.mem_ball_self B.pos

theorem bump_chart {q : ℝ × ℝ} (hq : q ∈ Metric.ball (0 : ℝ × ℝ) r) :
    B.bump (B.chart q) = boxBump (r / 10) q := by
  rw [bump, if_pos (mem_image_of_mem _ hq), B.injOn.leftInvOn_invFunOn hq]

theorem perturb_chart (δ : ℝ) {q : ℝ × ℝ} (hq : q ∈ Metric.ball (0 : ℝ × ℝ) r) :
    B.perturb δ (B.chart q) = f B.centre + signedSquares σ τ q + δ * boxBump (r / 10) q := by
  rw [perturb, B.bump_chart hq, B.apply_chart q hq]

/-- The closed half-size square, which carries the bump. -/
def core : Set W.carrier := B.chart '' Metric.closedBall 0 (r / 2)

include B in
theorem closedBall_subset : Metric.closedBall (0 : ℝ × ℝ) (r / 2) ⊆ Metric.ball 0 r :=
  Metric.closedBall_subset_ball (by linarith [B.pos])

theorem isClosed_core : IsClosed B.core :=
  ((isCompact_closedBall _ _).image_of_continuousOn fun _ hq =>
    ((B.contMDiffAt_chart (B.closedBall_subset hq)).continuousAt).continuousWithinAt).isClosed

theorem bump_eq_zero {w : W.carrier} (hw : w ∉ B.core) : B.bump w = 0 := by
  by_cases hmem : w ∈ B.chart '' Metric.ball 0 r
  · obtain ⟨q, hq, rfl⟩ := hmem
    rw [B.bump_chart hq]
    refine boxBump_eq_zero B.radius_pos ?_
    by_contra! hcon
    refine hw ⟨q, ?_, rfl⟩
    have h0 := B.pos
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_le, abs_le]
    refine ⟨abs_le.1 ?_, abs_le.1 ?_⟩
    · exact abs_le_of_sq_le_sq (by nlinarith [hcon.1]) (by linarith)
    · exact abs_le_of_sq_le_sq (by nlinarith [hcon.2]) (by linarith)
  · rw [bump, if_neg hmem]

theorem eventuallyEq_perturb_of_notMem (δ : ℝ) {w : W.carrier} (hw : w ∉ B.core) :
    B.perturb δ =ᶠ[𝓝 w] f := by
  filter_upwards [B.isClosed_core.isOpen_compl.mem_nhds hw] with v hv
  simp [perturb, B.bump_eq_zero hv]

theorem isInteriorPoint_of_mem {w : W.carrier} (hw : w ∈ B.chart '' Metric.ball 0 r) :
    (collarModel 1).IsInteriorPoint w := by
  obtain ⟨q, hq, rfl⟩ := hw
  exact ((B.isLocalDiffeomorphAt hq).isInteriorPoint_iff (by simp)).1
    BoundarylessManifold.isInteriorPoint

theorem core_subset : B.core ⊆ B.chart '' Metric.ball 0 r := image_mono B.closedBall_subset

theorem contMDiff_perturb (δ : ℝ) : ContMDiff (collarModel 1) 𝓘(ℝ, ℝ) ∞ (B.perturb δ) := by
  intro w
  have hf := B.standard.adapted.isMorse.1 w
  by_cases hw : w ∈ B.chart '' Metric.ball 0 r
  · obtain ⟨q, hq, rfl⟩ := hw
    refine (B.isLocalDiffeomorphAt hq).contMDiffAt_comp_iff_o.1 ?_
    have hb : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        fun p => f B.centre + signedSquares σ τ p + δ * boxBump (r / 10) p := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff]
      unfold signedSquares
      exact (contDiff_const.add ((contDiff_const.mul (contDiff_fst.pow 2)).add
        (contDiff_const.mul (contDiff_snd.pow 2)))).add (contDiff_const.mul contDiff_boxBump)
    exact hb.contMDiffAt.congr_of_eventuallyEq
      (eventually_of_mem (Metric.isOpen_ball.mem_nhds hq) fun p hp => B.perturb_chart δ hp)
  · exact hf.congr_of_eventuallyEq
      (B.eventuallyEq_perturb_of_notMem δ fun h => hw (B.core_subset h))

theorem perturb_centre (δ : ℝ) : B.perturb δ B.centre = f B.centre + δ := by
  conv_lhs => rw [← B.chart_zero]
  rw [B.perturb_chart δ B.zero_mem, boxBump_eq_one B.radius_pos (Metric.mem_ball_self B.radius_pos)]
  simp [signedSquares]

theorem eventually_isCriticalPoint_perturb :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ w, IsCriticalPoint (collarModel 1) (B.perturb δ) w → w = B.centre := by
  filter_upwards [eventually_fderiv_signedSquares_ne B.radius_pos B.sign₁ B.sign₂ (f B.centre)]
    with δ hδ w hw
  by_cases hc : w ∈ B.core
  · obtain ⟨q, hq, rfl⟩ := B.core_subset hc
    have hφ := B.contMDiffAt_chart hq
    have h0 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (B.perturb δ ∘ B.chart) q = 0 := by
      rw [mfderiv_comp q hw.1 (hφ.mdifferentiableAt (by simp)), hw.2]
      exact ContinuousLinearMap.zero_comp _
    have he : B.perturb δ ∘ B.chart =ᶠ[𝓝 q]
        fun p => f B.centre + signedSquares σ τ p + δ * boxBump (r / 10) p :=
      eventually_of_mem (Metric.isOpen_ball.mem_nhds hq) fun p hp => B.perturb_chart δ hp
    rw [he.mfderiv_eq, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod,
      mfderiv_eq_fderiv] at h0
    rw [hδ q h0, B.chart_zero]
  · have he := B.eventuallyEq_perturb_of_notMem δ hc
    refine (B.critical_iff w).1 ⟨hw.1.congr_of_eventuallyEq he.symm, ?_⟩
    rw [← he.mfderiv_eq]
    exact hw.2

/-- For small `δ` the perturbed function is standard, with the same single critical point, moved
to the value `f z + δ`. -/
theorem eventually_isStandardMorse_perturb :
    ∀ᶠ δ in 𝓝 (0 : ℝ), IsStandardMorse W (B.perturb δ) ∧
      ∀ w, IsCriticalPoint (collarModel 1) (B.perturb δ) w ↔ w = B.centre := by
  have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), |δ| < r ^ 2 :=
    (continuous_abs.tendsto' 0 0 abs_zero).eventually (gt_mem_nhds (by nlinarith [B.pos]))
  filter_upwards [B.eventually_isCriticalPoint_perturb, hev] with δ hcrit hδ
  have hr := B.pos
  have hnear : B.perturb δ =ᶠ[𝓝 B.centre] fun w => f w + δ := by
    rw [← B.chart_zero, ← B.isLocalDiffeomorphOn.isLocalHomeomorphOn.map_nhds_eq B.zero_mem]
    refine eventually_map.2 ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) B.radius_pos] with q hq
    have hq' : q ∈ Metric.ball (0 : ℝ × ℝ) r :=
      Metric.ball_subset_ball (by linarith) hq
    rw [perturb, B.bump_chart hq', boxBump_eq_one B.radius_pos hq, mul_one]
  have hbd : ∀ w ∈ (collarModel 1).boundary W.carrier, w ∉ B.core := fun w hw hc =>
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint w).1
      (B.isInteriorPoint_of_mem (B.core_subset hc)) hw
  have had := B.standard.adapted
  have hcore : ∀ w ∈ B.core, B.perturb δ w ∈ Ioo (0 : ℝ) 1 ∧ f w ∈ Ioo (0 : ℝ) 1 := by
    rintro w hw
    obtain ⟨q, hq, rfl⟩ := B.core_subset hw
    obtain ⟨h₁, h₂⟩ := abs_lt.1 (abs_signedSquares_lt B.sign₁ B.sign₂ hq)
    obtain ⟨h₃, h₄⟩ := boxBump_mem (a := r / 10) q
    have h₅ : |δ * boxBump (r / 10) q| ≤ |δ| := by
      rw [abs_mul, abs_of_nonneg h₃]
      exact mul_le_of_le_one_right (abs_nonneg δ) h₄
    obtain ⟨h₆, h₇⟩ := abs_le.1 h₅
    obtain ⟨m₁, m₂⟩ := B.margin
    rw [B.perturb_chart δ hq, B.apply_chart q hq]
    exact ⟨⟨by linarith, by linarith⟩, by nlinarith, by nlinarith⟩
  have hout : ∀ w ∉ B.core, B.perturb δ w = f w := fun w hw => by
    simp [perturb, B.bump_eq_zero hw]
  have hcentre : IsNondegenerateCriticalPoint (collarModel 1) (B.perturb δ) B.centre := by
    obtain ⟨hint, hC2, ⟨hd, hd0⟩, hnd⟩ := had.isMorse.2 _ ((B.critical_iff _).2 rfl)
    refine ⟨hint, (B.contMDiff_perturb δ _).of_le (WithTop.coe_le_coe.2 le_top),
      ⟨((B.contMDiff_perturb δ).mdifferentiable (by simp)) _, ?_⟩, ?_⟩
    · rw [hnear.mfderiv_eq]
      exact (HasMFDerivAt.mfderiv (hd.hasMFDerivAt.add (hasMFDerivAt_const δ _))).trans
        (by rw [hd0]; exact add_zero _)
    · intro u hu
      refine hnd u fun v => ?_
      rw [← hu v]
      set e := extChartAt (collarModel 1) B.centre
      have htend : Tendsto e.symm (𝓝 (e B.centre)) (𝓝 B.centre) := by
        have := map_extChartAt_symm_nhdsWithin_range (I := collarModel 1) B.centre
        rw [nhdsWithin_eq_nhds.2 (range_mem_nhds_isInteriorPoint hint)] at this
        exact this.le
      have he : B.perturb δ ∘ e.symm =ᶠ[𝓝 (e B.centre)] fun p => (f ∘ e.symm) p + δ :=
        htend.eventually hnear
      simp only [chartHessian]
      rw [he.fderiv.fderiv_eq,
        show fderiv ℝ (fun p => (f ∘ e.symm) p + δ) = fderiv ℝ (f ∘ e.symm) from
          funext fun p => fderiv_add_const δ]
  have hset : {w | IsCriticalPoint (collarModel 1) (B.perturb δ) w} ⊆ {B.centre} := hcrit
  have hne : ∀ w ∈ (collarModel 1).boundary W.carrier, B.perturb δ =ᶠ[𝓝 w] f := fun w hw =>
    B.eventuallyEq_perturb_of_notMem δ (hbd w hw)
  have hsets : ∀ t : ℝ, t ∉ Ioo (0 : ℝ) 1 → B.perturb δ ⁻¹' {t} = f ⁻¹' {t} := fun t ht => by
    ext w
    simp only [mem_preimage, mem_singleton_iff]
    by_cases hw : w ∈ B.core
    · exact ⟨fun h => absurd (h ▸ (hcore w hw).1) ht, fun h => absurd (h ▸ (hcore w hw).2) ht⟩
    · rw [hout w hw]
  refine ⟨⟨⟨⟨B.contMDiff_perturb δ, fun w hw => hcrit w hw ▸ hcentre⟩, fun w => ?_,
    (hsets 0 (by simp)).trans had.preimage_zero, (hsets 1 (by simp)).trans had.preimage_one,
    had.boundary_eq, (Set.finite_singleton _).subset hset,
    fun a ha b hb _ => (hcrit a ha).trans (hcrit b hb).symm, fun {w} hw => ?_⟩,
    fun x => ?_, fun y => ?_, fun {w} hw => ?_⟩,
    fun w => ⟨hcrit w, fun h => h ▸ hcentre.2.2.1⟩⟩
  · by_cases hw : w ∈ B.core
    · exact Ioo_subset_Icc_self (hcore w hw).1
    · rw [hout w hw]; exact had.mem_Icc w
  · rw [hcrit w hw, B.perturb_centre]
    obtain ⟨h₁, h₂⟩ := B.margin
    obtain ⟨h₃, h₄⟩ := abs_lt.1 hδ
    exact ⟨by nlinarith, by nlinarith⟩
  · have hb : W.inCollar (x, 0) ∈ (collarModel 1).boundary W.carrier := by
      rw [W.boundary_eq]; exact .inl ⟨(x, 0), rfl, rfl⟩
    exact EventuallyEq.trans
      ((W.isLocalDiffeomorph_inCollar (x, 0)).contMDiffAt.continuousAt.eventually
      (hne _ hb)) (B.standard.eq_inCollar x)
  · have hb : W.outCollar (y, 0) ∈ (collarModel 1).boundary W.carrier := by
      rw [W.boundary_eq]; exact .inr ⟨(y, 0), rfl, rfl⟩
    exact EventuallyEq.trans
      ((W.isLocalDiffeomorph_outCollar (y, 0)).contMDiffAt.continuousAt.eventually
      (hne _ hb)) (B.standard.eq_outCollar y)
  · obtain rfl := hcrit w hw
    have hsub : Metric.ball (0 : ℝ × ℝ) (r / 10) ⊆ Metric.ball 0 r :=
      Metric.ball_subset_ball (by linarith)
    refine ⟨r / 10, B.chart, σ, τ, B.radius_pos, B.sign₁, B.sign₂, B.chart_zero,
      B.injOn.mono hsub, fun q => B.isLocalDiffeomorphOn ⟨q.1, hsub q.2⟩,
      fun q hq => B.preserves q (hsub hq), fun q hq => ?_⟩
    rw [B.perturb_chart δ (hsub hq), boxBump_eq_one B.radius_pos hq, B.perturb_centre,
      signedSquares]
    ring

end CriticalBox

end Canon.TQFT
