/-
Tests for cusps of parametrised curves.
-/
import Canon.Published3.PlaneCurve.Cusp
import Canon.Lemmas.Links3.PlaneCurve.PolynomialCurve
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Tests for cusps of parametrised curves

* The semicubical parabola `(t², t³)` has an ordinary cusp, which is not degenerate and has the
  multiplicity two.
* The ramphoid cusp `(t², t⁴ + t⁵)` is degenerate and has the multiplicity two, and `(t³, t⁴)` has
  the multiplicity three.
* A regular point and a jump satisfy none of the three conditions, and the semicubical parabola with
  its vertex moved away has no ordinary cusp.
* A constant curve and the slow arc `(t³, 0)` count as degenerate, with multiplicity at least three.
* At a singular point exactly one of the ordinary and the degenerate cusp occurs, and a point of
  multiplicity at least three is a degenerate cusp.
* All three notions are invariant under changes of the parameter.
-/

namespace Published3.PlaneCurve
namespace Sanity

open Polynomial
open scoped ContDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem linearIndependent_pair_prod (a b c d : ℝ) :
    LinearIndependent ℝ ![((a, b) : ℝ × ℝ), (c, d)] ↔ a * d - b * c ≠ 0 := by
  rw [LinearIndependent.pair_iff]
  constructor
  · intro h hd
    have h1 := h d (-b) (by ext <;> simp <;> linarith)
    have h2 := h c (-a) (by ext <;> simp <;> linarith)
    have h3 := h 1 0
    simp_all
  · intro h s t hst
    obtain ⟨h1, h2⟩ : s * a + t * c = 0 ∧ s * b + t * d = 0 := by simpa using hst
    constructor
    · refine (mul_eq_zero.1 (?_ : s * (a * d - b * c) = 0)).resolve_right h
      linear_combination d * h1 - c * h2
    · refine (mul_eq_zero.1 (?_ : t * (a * d - b * c) = 0)).resolve_right h
      linear_combination a * h2 - b * h1

theorem deriv_polynomialCurve_zero (p q : ℝ[X]) :
    deriv (polynomialCurve p q) 0 = (p.coeff 1, q.coeff 1) := by
  rw [← iteratedDeriv_one, iteratedDeriv_polynomialCurve_zero]
  simp

/-- The three notions for a curve with polynomial coordinates. -/
theorem polynomialCurve_cusps (p q : ℝ[X]) (hp : p.coeff 1 = 0) (hq : q.coeff 1 = 0) :
    (IsOrdinaryCusp (polynomialCurve p q) 0 ↔ p.coeff 2 * q.coeff 3 - q.coeff 2 * p.coeff 3 ≠ 0) ∧
    (IsDegenerateCusp (polynomialCurve p q) 0 ↔
      p.coeff 2 * q.coeff 3 - q.coeff 2 * p.coeff 3 = 0) ∧
    (ThreeLeMultiplicity (polynomialCurve p q) 0 ↔ p.coeff 2 = 0 ∧ q.coeff 2 = 0) := by
  have hs : ContDiffAt ℝ ∞ (polynomialCurve p q) 0 := (contDiff_polynomialCurve p q).contDiffAt
  have h1 : deriv (polynomialCurve p q) 0 = 0 := by
    rw [deriv_polynomialCurve_zero, hp, hq]; rfl
  have hli : LinearIndependent ℝ ![iteratedDeriv 2 (polynomialCurve p q) 0,
      iteratedDeriv 3 (polynomialCurve p q) 0] ↔
        p.coeff 2 * q.coeff 3 - q.coeff 2 * p.coeff 3 ≠ 0 := by
    rw [iteratedDeriv_polynomialCurve_zero, iteratedDeriv_polynomialCurve_zero,
      linearIndependent_pair_prod]
    refine not_congr ⟨fun h => ?_, fun h => ?_⟩
    · norm_num [Nat.factorial] at h
      linarith
    · norm_num [Nat.factorial]
      linear_combination 12 * h
  refine ⟨⟨fun h => hli.1 h.2.2, fun h => ⟨hs, h1, hli.2 h⟩⟩,
    ⟨fun h => not_not.1 fun h' => h.2.2 (hli.2 h'), fun h => ⟨hs, h1, fun h' => hli.1 h' h⟩⟩,
    ⟨fun h => ?_, fun h => ⟨hs, h1, ?_⟩⟩⟩
  · have := h.2.2
    rw [iteratedDeriv_polynomialCurve_zero] at this
    simpa [Nat.factorial] using this
  · rw [iteratedDeriv_polynomialCurve_zero, h.1, h.2]
    simp

/-- The semicubical parabola `(t², t³)` has an ordinary cusp at the origin. -/
theorem isOrdinaryCusp_semicubical : IsOrdinaryCusp (polynomialCurve (X ^ 2) (X ^ 3)) 0 := by
  rw [(polynomialCurve_cusps _ _ _ _).1] <;> simp [coeff_X_pow]

/-- The cusp of the semicubical parabola is not degenerate. -/
theorem not_isDegenerateCusp_semicubical :
    ¬ IsDegenerateCusp (polynomialCurve (X ^ 2) (X ^ 3)) 0 := by
  rw [(polynomialCurve_cusps _ _ _ _).2.1] <;> simp [coeff_X_pow]

/-- The multiplicity of the cusp of the semicubical parabola is less than three. -/
theorem not_threeLeMultiplicity_semicubical :
    ¬ ThreeLeMultiplicity (polynomialCurve (X ^ 2) (X ^ 3)) 0 := by
  rw [(polynomialCurve_cusps _ _ _ _).2.2] <;> simp [coeff_X_pow]

/-- The ramphoid cusp `(t², t⁴ + t⁵)` is a degenerate cusp. -/
theorem isDegenerateCusp_ramphoid :
    IsDegenerateCusp (polynomialCurve (X ^ 2) (X ^ 4 + X ^ 5)) 0 := by
  rw [(polynomialCurve_cusps _ _ _ _).2.1] <;> simp [coeff_X_pow]

/-- The multiplicity of the ramphoid cusp is less than three. -/
theorem not_threeLeMultiplicity_ramphoid :
    ¬ ThreeLeMultiplicity (polynomialCurve (X ^ 2) (X ^ 4 + X ^ 5)) 0 := by
  rw [(polynomialCurve_cusps _ _ _ _).2.2] <;> simp [coeff_X_pow]

/-- The multiplicity of `(t³, t⁴)` is at least three. -/
theorem threeLeMultiplicity_cubic_quartic :
    ThreeLeMultiplicity (polynomialCurve (X ^ 3) (X ^ 4)) 0 := by
  rw [(polynomialCurve_cusps _ _ _ _).2.2] <;> simp [coeff_X_pow]

/-- A point of multiplicity at least three is a degenerate cusp. -/
theorem isDegenerateCusp_of_threeLeMultiplicity {γ : ℝ → F} {t : ℝ} (h : ThreeLeMultiplicity γ t) :
    IsDegenerateCusp γ t :=
  ⟨h.1, h.2.1, fun hli => hli.ne_zero 0 h.2.2⟩

/-- A singular point of a smooth curve is an ordinary or a degenerate cusp, and never both. -/
theorem xor_of_deriv_eq_zero {γ : ℝ → F} {t : ℝ} (hs : ContDiffAt ℝ ∞ γ t)
    (h : deriv γ t = 0) : Xor (IsOrdinaryCusp γ t) (IsDegenerateCusp γ t) := by
  by_cases hli : LinearIndependent ℝ ![iteratedDeriv 2 γ t, iteratedDeriv 3 γ t]
  · exact Or.inl ⟨⟨hs, h, hli⟩, fun h' => h'.2.2 hli⟩
  · exact Or.inr ⟨⟨hs, h, hli⟩, fun h' => hli h'.2.2⟩

/-- The curve `(t + t², t³)` has no ordinary cusp, although its second and third derivatives are
linearly independent: its velocity does not vanish. -/
theorem not_isOrdinaryCusp_regular :
    ¬ IsOrdinaryCusp (polynomialCurve (X + X ^ 2) (X ^ 3)) 0 := by
  intro h
  have := h.2.1
  rw [deriv_polynomialCurve_zero] at this
  simp [coeff_X_pow] at this

/-- The straight line `(t, 0)` has no degenerate cusp, although its higher derivatives vanish. -/
theorem not_isDegenerateCusp_line : ¬ IsDegenerateCusp (polynomialCurve X 0) 0 := by
  intro h
  have := h.2.1
  rw [deriv_polynomialCurve_zero] at this
  simp at this

/-- The multiplicity of the straight line `(t, 0)` is less than three. -/
theorem not_threeLeMultiplicity_line : ¬ ThreeLeMultiplicity (polynomialCurve X 0) 0 :=
  fun h => not_isDegenerateCusp_line (isDegenerateCusp_of_threeLeMultiplicity h)

theorem not_continuousAt_jump :
    ¬ ContinuousAt (fun t : ℝ => ((if t < 0 then 0 else 1, 0) : ℝ × ℝ)) 0 := by
  intro h
  have hc : ContinuousAt (fun t : ℝ => if t < 0 then (0 : ℝ) else 1) 0 :=
    continuous_fst.continuousAt.comp h
  have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 0))
  have h2 : Filter.Tendsto (fun t : ℝ => if t < 0 then (0 : ℝ) else 1) (nhdsWithin 0 (Set.Iio 0))
      (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [if_pos (Set.mem_Iio.1 ht)]
  simpa using tendsto_nhds_unique h1 h2

/-- A curve with a jump has no multiplicity there. -/
theorem not_threeLeMultiplicity_jump :
    ¬ ThreeLeMultiplicity (fun t : ℝ => ((if t < 0 then 0 else 1, 0) : ℝ × ℝ)) 0 :=
  fun h => not_continuousAt_jump h.1.continuousAt

/-- A curve with a jump has no degenerate cusp there. -/
theorem not_isDegenerateCusp_jump :
    ¬ IsDegenerateCusp (fun t : ℝ => ((if t < 0 then 0 else 1, 0) : ℝ × ℝ)) 0 :=
  fun h => not_continuousAt_jump h.1.continuousAt

/-- If the vertex of the semicubical parabola is moved to another point, then the curve has no
ordinary cusp any more. -/
theorem not_isOrdinaryCusp_update :
    ¬ IsOrdinaryCusp (Function.update (polynomialCurve (X ^ 2) (X ^ 3)) 0 (1, 0)) 0 := by
  intro h
  have h1 := continuousAt_update_same.1 h.1.continuousAt
  have h2 : ContinuousAt (polynomialCurve (X ^ 2) (X ^ 3)) 0 :=
    (contDiff_polynomialCurve _ _ (n := 0)).continuous.continuousAt
  have h3 := tendsto_nhds_unique h1 (h2.tendsto.mono_left nhdsWithin_le_nhds)
  simpa [polynomialCurve] using congrArg Prod.fst h3

/-- A constant curve counts as a curve of multiplicity at least three. -/
theorem threeLeMultiplicity_const (c : F) (t : ℝ) : ThreeLeMultiplicity (fun _ => c) t :=
  ⟨contDiffAt_const, by simp, by simp [iteratedDeriv_const]⟩

/-- The arc `(t³, 0)`, whose image is a smooth line, has multiplicity at least three. -/
theorem threeLeMultiplicity_slow_line : ThreeLeMultiplicity (polynomialCurve (X ^ 3) 0) 0 := by
  rw [(polynomialCurve_cusps _ _ _ _).2.2] <;> simp [coeff_X_pow]

/-- The three notions do not depend on the parameter: a change of parameter `φ` with
`φ'(s) ≠ 0` takes a cusp at `φ s` to a cusp of the same kind at `s`. -/
theorem comp_parameter {γ : ℝ → F} {φ : ℝ → ℝ} {s : ℝ} (hφ : ContDiffAt ℝ ∞ φ s)
    (h0 : deriv φ s ≠ 0) :
    (IsOrdinaryCusp γ (φ s) → IsOrdinaryCusp (γ ∘ φ) s) ∧
    (IsDegenerateCusp γ (φ s) → IsDegenerateCusp (γ ∘ φ) s) ∧
    (ThreeLeMultiplicity γ (φ s) → ThreeLeMultiplicity (γ ∘ φ) s) := by
  have key : ContDiffAt ℝ ∞ γ (φ s) → deriv γ (φ s) = 0 → ContDiffAt ℝ ∞ (γ ∘ φ) s ∧
      deriv (γ ∘ φ) s = 0 ∧
      iteratedDeriv 2 (γ ∘ φ) s =
        deriv φ s ^ 2 • iteratedDeriv 2 γ (φ s) + (0 : ℝ) • iteratedDeriv 3 γ (φ s) ∧
      iteratedDeriv 3 (γ ∘ φ) s = (3 * iteratedDeriv 2 φ s * deriv φ s) • iteratedDeriv 2 γ (φ s) +
        deriv φ s ^ 3 • iteratedDeriv 3 γ (φ s) := by
    intro hγ h
    refine ⟨hγ.comp s hφ, ?_, ?_, ?_⟩
    · rw [deriv.scomp s (hγ.differentiableAt (by simp)) (hφ.differentiableAt (by simp)), h,
        smul_zero]
    · rw [iteratedDeriv_scomp_two (hγ.of_le (WithTop.coe_le_coe.2 le_top))
        (hφ.of_le (WithTop.coe_le_coe.2 le_top)), h, smul_zero,
        zero_smul]
    · rw [iteratedDeriv_scomp_three (hγ.of_le (WithTop.coe_le_coe.2 le_top))
        (hφ.of_le (WithTop.coe_le_coe.2 le_top)), h, smul_zero,
        add_zero]
      module
  have hli : deriv φ s ^ 2 * deriv φ s ^ 3 ≠ 0 * (3 * iteratedDeriv 2 φ s * deriv φ s) := by
    simp [h0]
  refine ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨h1, h2, h3⟩ => ?_, fun ⟨h1, h2, h3⟩ => ?_⟩ <;>
    obtain ⟨k1, k2, k3, k4⟩ := key h1 h2
  · refine ⟨k1, k2, ?_⟩
    rw [k3, k4, LinearIndependent.pair_add_smul_add_smul_iff]
    exact ⟨h3, hli⟩
  · refine ⟨k1, k2, ?_⟩
    rw [k3, k4, LinearIndependent.pair_add_smul_add_smul_iff]
    exact fun h => h3 h.1
  · exact ⟨k1, k2, by rw [k3, h3, smul_zero, zero_smul, add_zero]⟩

end Sanity
end Published3.PlaneCurve
