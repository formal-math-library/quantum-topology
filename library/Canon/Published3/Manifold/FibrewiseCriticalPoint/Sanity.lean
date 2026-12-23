import Canon.Published3.Manifold.FibrewiseCriticalPoint
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Tests of the fibrewise critical points

* over the projection of a product they are the critical points of the members of the family, and
  over a point the critical points;
* in the family `u³ / 3 - s u` they are the points with `u² = s`;
* on the conics `x² + y² = t` of `ℂ²` those of the distance from the origin are the nearest points;
* a function or a map without a differential has none.
-/

namespace Published3

open Manifold
open scoped Manifold ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {T : Type*} [TopologicalSpace T] [ChartedSpace G T]

/-- Property. Over a point the fibrewise critical points are the critical points. -/
theorem isFibrewiseCriticalPoint_const (t : T) (ψ : Y → ℝ) (y : Y) :
    IsFibrewiseCriticalPoint I J (fun _ => t) ψ y ↔ IsCriticalPoint I ψ y := by
  refine ⟨fun h => ⟨h.2.1, ?_⟩,
    fun h => ⟨mdifferentiableAt_const, h.1, fun v _ => by rw [h.2]; rfl⟩⟩
  ext v
  exact h.2.2 v (by rw [mfderiv_const]; rfl)

/-- Property. For a family of functions on a manifold they are the critical points of its
members. -/
theorem isFibrewiseCriticalPoint_snd {ψ : Y × T → ℝ} {y : Y} {t : T}
    (h : MDifferentiableAt (I.prod J) 𝓘(ℝ, ℝ) ψ (y, t)) :
    IsFibrewiseCriticalPoint (I.prod J) J Prod.snd ψ (y, t) ↔
      IsCriticalPoint I (fun x => ψ (x, t)) y := by
  have hy : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun x => ψ (x, t)) y :=
    h.comp y (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  constructor
  · refine fun h' => ⟨hy, ?_⟩
    ext v
    have h1 := h'.2.2 ((v, 0) : E × F) (by rw [mfderiv_snd]; rfl)
    have h2 := mfderiv_prod_eq_add_apply (v := ((v, 0) : E × F)) h
    exact ((add_zero _).symm.trans (congrArg₂ (· + ·) rfl (map_zero _).symm)).trans
      (h2.symm.trans h1)
  · refine fun h' => ⟨mdifferentiableAt_snd, h, fun v hv => ?_⟩
    rw [mfderiv_snd] at hv
    have hv' : v.2 = 0 := hv
    rw [mfderiv_prod_eq_add_apply h, h'.2, hv']
    exact (congrArg₂ (· + ·) rfl (map_zero _)).trans (add_zero _)

/-- Example. In the family `u³ / 3 - s u` of functions of `u` the fibrewise critical points form the
parabola `u² = s`. -/
theorem isFibrewiseCriticalPoint_cubic (u s : ℝ) :
    IsFibrewiseCriticalPoint 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) Prod.snd
      (fun z : ℝ × ℝ => z.1 ^ 3 / 3 - z.2 * z.1) (u, s) ↔ u ^ 2 = s := by
  have h : HasFDerivAt (fun z : ℝ × ℝ => z.1 ^ 3 / 3 - z.2 * z.1)
      ((u ^ 2 - s) • ContinuousLinearMap.fst ℝ ℝ ℝ - u • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, s) := by
    have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := (u, s))).pow 3).mul_const (3⁻¹ : ℝ)
    have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := (u, s))).mul (hasFDerivAt_fst (𝕜 := ℝ) (p := (u, s)))
    refine (h1.sub h2).congr_fderiv ?_
    ext <;> simp
  have h' : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) (u, s) :=
    hasFDerivAt_snd
  constructor
  · intro hc
    have h3 := hc.2.2 ((1, 0) : ℝ × ℝ) (by rw [mfderiv_eq_fderiv, h'.fderiv]; rfl)
    rw [mfderiv_eq_fderiv, h.fderiv] at h3
    have h4 : (u ^ 2 - s) * 1 - u * 0 = 0 := h3
    linarith
  · intro hu
    refine ⟨h'.differentiableAt.mdifferentiableAt, h.differentiableAt.mdifferentiableAt,
      fun v hv => ?_⟩
    rw [mfderiv_eq_fderiv, h'.fderiv] at hv
    rw [mfderiv_eq_fderiv, h.fderiv]
    have hv' : v.2 = 0 := hv
    change (u ^ 2 - s) * v.1 - u * v.2 = 0
    rw [hv', hu]
    ring

/-- Example. On the conic `x² + y² = t` in `ℂ²` the critical points of the squared distance from the
origin are the points nearest to the origin. -/
theorem isFibrewiseCriticalPoint_conic (x y : ℂ) :
    IsFibrewiseCriticalPoint 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ × ℂ => z.1 ^ 2 + z.2 ^ 2)
      (fun z => ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) (x, y) ↔ ‖x‖ ^ 2 + ‖y‖ ^ 2 = ‖x ^ 2 + y ^ 2‖ := by
  have hπ : HasFDerivAt (fun z : ℂ × ℂ => z.1 ^ 2 + z.2 ^ 2)
      ((2 * x) • ContinuousLinearMap.fst ℝ ℂ ℂ + (2 * y) • ContinuousLinearMap.snd ℝ ℂ ℂ)
      (x, y) := by
    refine (((hasFDerivAt_fst (𝕜 := ℝ) (p := (x, y))).pow 2).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := (x, y))).pow 2)).congr_fderiv ?_
    ext <;> simp
  have hψ : HasFDerivAt (fun z : ℂ × ℂ => ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
      (2 • (innerSL ℝ x) ∘L ContinuousLinearMap.fst ℝ ℂ ℂ +
        2 • (innerSL ℝ y) ∘L ContinuousLinearMap.snd ℝ ℂ ℂ) (x, y) :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := (x, y))).norm_sq.add
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (x, y))).norm_sq
  have hcrit : IsFibrewiseCriticalPoint 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ × ℂ => z.1 ^ 2 + z.2 ^ 2)
      (fun z => ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) (x, y) ↔
        ∀ u v : ℂ, x * u + y * v = 0 → (u * conj x + v * conj y).re = 0 := by
    refine ⟨fun h u v huv => ?_, fun h => ⟨hπ.differentiableAt.mdifferentiableAt,
      hψ.differentiableAt.mdifferentiableAt, fun w hw => ?_⟩⟩
    · have h1 := h.2.2 ((u, v) : ℂ × ℂ) (by
        rw [mfderiv_eq_fderiv, hπ.fderiv]
        change 2 * x * u + 2 * y * v = 0
        linear_combination 2 * huv)
      rw [mfderiv_eq_fderiv, hψ.fderiv] at h1
      have h2 : 2 • (u * conj x).re + 2 • (v * conj y).re = (0 : ℝ) := h1
      rw [← smul_add, smul_eq_zero_iff_right two_ne_zero] at h2
      exact h2
    · rw [mfderiv_eq_fderiv, hπ.fderiv] at hw
      have hw' : 2 * x * w.1 + 2 * y * w.2 = 0 := hw
      have h1 := h w.1 w.2 (by linear_combination hw' / 2)
      rw [mfderiv_eq_fderiv, hψ.fderiv]
      change 2 • (w.1 * conj x).re + 2 • (w.2 * conj y).re = (0 : ℝ)
      rw [← smul_add, ← Complex.add_re, h1, smul_zero]
  have hnorm : (‖x‖ ^ 2 + ‖y‖ ^ 2) ^ 2 =
      ‖x ^ 2 + y ^ 2‖ ^ 2 + ‖x * conj y - y * conj x‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two]
    ring
  rw [hcrit]
  constructor
  · intro h
    have h1 := h (-y * conj (x * conj y - y * conj x)) (x * conj (x * conj y - y * conj x))
      (by ring)
    have h2 : ‖x * conj y - y * conj x‖ ^ 2 = 0 := by
      rw [← Complex.normSq_eq_norm_sq, ← h1, ← Complex.ofReal_re (Complex.normSq _),
        ← Complex.mul_conj]
      congr 1
      ring
    rw [h2, add_zero] at hnorm
    exact (sq_eq_sq₀ (by positivity) (by positivity)).1 hnorm
  · intro h u v huv
    rw [h, left_eq_add, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hnorm
    have hx : x * (u * conj x + v * conj y) = 0 := by
      linear_combination conj x * huv + v * hnorm
    have hy : y * (u * conj x + v * conj y) = 0 := by
      linear_combination conj y * huv - u * hnorm
    rcases mul_eq_zero.1 hx with h0 | h0
    · rcases mul_eq_zero.1 hy with h1 | h1
      · simp [h0, h1]
      · rw [h1, Complex.zero_re]
    · rw [h0, Complex.zero_re]

/-- Non-example. A function without a differential has no fibrewise critical point: the absolute
value at `0`. -/
theorem not_isFibrewiseCriticalPoint_abs :
    ¬ IsFibrewiseCriticalPoint 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ => (0 : ℝ)) (fun u : ℝ => |u|) 0 := fun h =>
  not_differentiableAt_abs_zero h.2.1.differentiableAt

/-- Non-example. A map without a differential has no fibrewise critical point. -/
theorem not_isFibrewiseCriticalPoint_over_abs :
    ¬ IsFibrewiseCriticalPoint 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => |u|) (fun _ => (0 : ℝ)) 0 := fun h =>
  not_differentiableAt_abs_zero h.1.differentiableAt

end Published3
