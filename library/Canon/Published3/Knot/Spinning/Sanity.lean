/-
Tests for Artin's spinning construction.
-/
import Canon.Published3.Knot.Spinning
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Tests for `Published3.spin`

* Values: at the angle `0` the curve itself, at a right angle and at `π` its images; a point of the
  boundary plane stays where it is.
* A simple curve above the boundary plane sweeps out a surface without self-intersections.
* The half circle sweeps out the unit sphere of a hyperplane, the unknotted sphere.
* A surface-knot is a `0`-twist spin of an arc exactly if spinning the arc sweeps it out.
* Half a turn sweeps out a surface in a half-space of `ℝ⁴`.
-/

namespace Published3.SpinningSanity

open Real Set

variable {γ : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- Spinning starts with the curve, in the half-space `z ≥ 0` of the hyperplane of the first three
coordinates. -/
theorem spin_zero (t : ℝ) : spin γ (0, t) = !₂[γ t 0, γ t 1, γ t 2, 0] := by
  ext i
  fin_cases i <;> simp [spin, SurfaceKnot.spinPoint]

/-- After a right angle the third coordinate has become the fourth one. -/
theorem spin_pi_div_two (t : ℝ) : spin γ (π / 2, t) = !₂[γ t 0, γ t 1, 0, γ t 2] := by
  ext i
  fin_cases i <;> simp [spin, SurfaceKnot.spinPoint]

/-- After half a turn the curve has come to its mirror image in the boundary plane. -/
theorem spin_pi (t : ℝ) : spin γ (π, t) = !₂[γ t 0, γ t 1, -γ t 2, 0] := by
  ext i
  fin_cases i <;> simp [spin, SurfaceKnot.spinPoint]

/-- A full turn brings every point back. -/
theorem spin_add_two_pi (φ t : ℝ) : spin γ (φ + 2 * π, t) = spin γ (φ, t) := by
  ext i
  fin_cases i <;> simp [spin, SurfaceKnot.spinPoint]

/-- A point of the curve on the boundary plane does not move. -/
theorem spin_of_boundary {t : ℝ} (h : γ t 2 = 0) (φ : ℝ) :
    spin γ (φ, t) = !₂[γ t 0, γ t 1, 0, 0] := by
  ext i
  fin_cases i <;> simp [spin, SurfaceKnot.spinPoint, h]

/-- Two angles of `[0, 2π)` with the same cosine and the same sine are equal. -/
theorem eq_of_cos_eq_of_sin_eq {φ ψ : ℝ} (hφ : φ ∈ Ico 0 (2 * π)) (hψ : ψ ∈ Ico 0 (2 * π))
    (hc : cos φ = cos ψ) (hs : sin φ = sin ψ) : φ = ψ := by
  have h : (φ : Real.Angle) = ψ := Real.Angle.cos_sin_inj hc hs
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  have hp := pi_pos
  have h1 : n < 1 := by
    have : (n : ℝ) < 1 := by nlinarith [hφ.2, hψ.1]
    exact_mod_cast this
  have h2 : -1 < n := by
    have : (-1 : ℝ) < n := by nlinarith [hψ.2, hφ.1]
    exact_mod_cast this
  obtain rfl : n = 0 := by omega
  simpa [sub_eq_zero] using hn

/-- A simple curve above the boundary plane sweeps out a surface without self-intersections during
one turn. -/
theorem injOn_spin {s : Set ℝ} (h : InjOn γ s) (hpos : ∀ t ∈ s, 0 < γ t 2) :
    InjOn (spin γ) (Ico 0 (2 * π) ×ˢ s) := by
  rintro ⟨φ, t⟩ ⟨hφ, ht⟩ ⟨ψ, u⟩ ⟨hψ, hu⟩ he
  have hi : ∀ i, spin γ (φ, t) i = spin γ (ψ, u) i := fun i => by rw [he]
  have h0 : γ t 0 = γ u 0 := hi 0
  have h1 : γ t 1 = γ u 1 := hi 1
  have h2 : cos φ * γ t 2 = cos ψ * γ u 2 := hi 2
  have h3 : sin φ * γ t 2 = sin ψ * γ u 2 := hi 3
  have h4 : γ t 2 = γ u 2 := by
    rw [← sq_eq_sq₀ (hpos t ht).le (hpos u hu).le]
    linear_combination (cos φ * γ t 2 + cos ψ * γ u 2) * h2 + (sin φ * γ t 2 + sin ψ * γ u 2) * h3 -
      γ t 2 ^ 2 * sin_sq_add_cos_sq φ + γ u 2 ^ 2 * sin_sq_add_cos_sq ψ
  rw [h4] at h2 h3
  have h5 := (hpos u hu).ne'
  refine Prod.ext (eq_of_cos_eq_of_sin_eq hφ hψ (mul_right_cancel₀ h5 h2) (mul_right_cancel₀ h5 h3))
    (h ht hu ?_)
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h4

/-- **The half circle sweeps out the unknotted sphere**, the unit sphere of the hyperplane where the
second coordinate vanishes. -/
theorem image_spin_halfCircle :
    spin (fun t => !₂[cos t, 0, sin t]) '' (univ ×ˢ Icc 0 π) = {x | x 1 = 0 ∧ ‖x‖ = 1} := by
  ext x
  have hn : ‖x‖ = 1 ↔ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, one_pow]
    simp only [norm_eq_abs, sq_abs]
  rw [mem_ofPred_eq, hn]
  constructor
  · rintro ⟨⟨φ, t⟩, -, rfl⟩
    refine ⟨rfl, ?_⟩
    show cos t ^ 2 + 0 ^ 2 + (cos φ * sin t) ^ 2 + (sin φ * sin t) ^ 2 = 1
    linear_combination sin t ^ 2 * sin_sq_add_cos_sq φ + sin_sq_add_cos_sq t
  · rintro ⟨h1, h2⟩
    rw [h1] at h2
    have h0 : x 0 ∈ Icc (-1 : ℝ) 1 := by
      constructor <;> nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
    have hs : sin (arccos (x 0)) = ‖(⟨x 2, x 3⟩ : ℂ)‖ := by
      rw [sin_arccos, Complex.norm_def, Complex.normSq_mk]
      congr 1
      linarith
    refine ⟨(Complex.arg ⟨x 2, x 3⟩, arccos (x 0)), ⟨trivial, arccos_nonneg _, arccos_le_pi _⟩, ?_⟩
    ext i
    fin_cases i
    · exact cos_arccos h0.1 h0.2
    · exact h1.symm
    · show cos (Complex.arg ⟨x 2, x 3⟩) * sin (arccos (x 0)) = x 2
      rw [hs, mul_comm, Complex.norm_mul_cos_arg]
    · show sin (Complex.arg ⟨x 2, x 3⟩) * sin (arccos (x 0)) = x 3
      rw [hs, mul_comm, Complex.norm_mul_sin_arg]

open scoped Manifold ContDiff in
/-- **Spinning is twist spinning without a twist**: a surface-knot is a `0`-twist spin of an arc
exactly if it is the surface that the arc sweeps out. -/
theorem isTwistSpin_zero_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M]
    {c : SurfaceKnot.TwistSpinArc} {K : SurfaceKnot M} :
    SurfaceKnot.IsTwistSpin 0 c K ↔ range K.toFun = spin (c.knot 0) '' (univ ×ˢ Icc 0 π) := by
  have h : ∀ p, SurfaceKnot.ballTurn 0 p = p := by
    intro p
    rw [SurfaceKnot.ballTurn]
    split_ifs
    · ext i
      fin_cases i <;> simp [SurfaceKnot.axisRotation]
    · rfl
  simp only [SurfaceKnot.IsTwistSpin, Int.cast_zero, zero_mul, h]
  rfl

/-- Half a turn sweeps out a surface in the half-space of `ℝ⁴` where the last coordinate is not
negative; only the curve, its mirror image and the points of the boundary plane lie on the boundary.
-/
theorem spin_three_nonneg {φ t : ℝ} (hφ : φ ∈ Icc 0 π) (ht : 0 ≤ γ t 2) :
    0 ≤ spin γ (φ, t) 3 ∧ (spin γ (φ, t) 3 = 0 ↔ φ = 0 ∨ φ = π ∨ γ t 2 = 0) := by
  have h : spin γ (φ, t) 3 = sin φ * γ t 2 := rfl
  have hs := sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2
  refine ⟨h ▸ mul_nonneg hs ht, ?_⟩
  rw [h, mul_eq_zero, ← or_assoc]
  refine or_congr_left ⟨fun h0 => ?_, ?_⟩
  · by_contra hcon
    obtain ⟨h1, h2⟩ := not_or.1 hcon
    exact (sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hφ.1 (Ne.symm h1)) (lt_of_le_of_ne hφ.2 h2)).ne' h0
  · rintro (rfl | rfl)
    · exact sin_zero
    · exact sin_pi

end Published3.SpinningSanity
