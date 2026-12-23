/-
The commutator of two curves of the torus which meet once: proof.
-/
import Canon.SkeinStructure.TorusCurves.Statements
import Canon.Lemmas.SkeinStructure.TorusCurves.Commutator
import Canon.Lemmas.SkeinStructure.Parameters
import Canon.Lemmas.SkeinStructure.TorusCurves.SlopePowerSum

/-!
# Two curves meeting once: proof

In the coordinates of the frame `x`, `y` the two products are the two resolutions of one crossing
of flat bands along the axes, and the oriented smoothing is the staircase of slope `x + y`.
-/

noncomputable section

namespace SkeinStructure

open Homfly Homfly.TorusAlgebra Skein

/-- Two curves of the torus meeting once commute up to `(s - s⁻¹)` times the curve of the sum of
their classes.

Route: no result is cited.  In frame coordinates the two products differ by one crossing change
(`mk_slopeBand_mul_mk_slopeBand`, `mk_crossBands_sub`), and the smoothing is the curve of slope
`x + y` (`mk_staircase`); the reduction by a mapping class to the two axes is not needed. -/
theorem slopeCurve_commutator_of_det_eq_one_proved {K : Type} [Field K]
    [Algebra (MvPolynomial (Fin 2) ℚ) K] [IsFractionRing (MvPolynomial (Fin 2) ℚ) K]
    (s v : Kˣ) (hs : (s : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 0))
    (hv : (v : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 1))
    (x y : ℤ × ℤ) (hxy : x.1 * y.2 - x.2 * y.1 = 1) :
    (Int.gcd x.1 x.2 = 1 ∧ Int.gcd y.1 y.2 = 1 ∧ Int.gcd (x + y).1 (x + y).2 = 1) ∧
      ((∃! P, IsSlopePowerSum v s x P) ∧ (∃! Q, IsSlopePowerSum v s y Q) ∧
        ∃! S, IsSlopePowerSum v s (x + y) S) ∧
      ∀ P Q S : TorusAlgebra v s, IsSlopePowerSum v s x P → IsSlopePowerSum v s y Q →
        IsSlopePowerSum v s (x + y) S → P * Q - Q * P = ((s : K) - (↑s⁻¹ : K)) • S := by
  obtain ⟨p, q⟩ := x
  obtain ⟨r, w⟩ := y
  have hc := isCoprime_of_det_eq_one hxy
  have hc' := isCoprime_add_of_det_eq_one hxy
  have hne : ∀ {a b : ℤ}, IsCoprime a b → ((a, b) : ℤ × ℤ) ≠ 0 := by
    intro a b hab h0
    simp only [Prod.mk_eq_zero] at h0
    exact not_isCoprime_zero_zero (h0.1 ▸ h0.2 ▸ hab)
  have hpow : ∀ {d : ℕ} (j : ℕ), 0 < j → j ≤ d → (s : K) ^ (2 * j) ≠ 1 := fun j hj _ =>
    pow_two_mul_ne_one (fun _ hn => zpow_parameter_ne_one hs hn) j hj
  refine ⟨⟨Int.isCoprime_iff_gcd_eq_one.1 hc.1, Int.isCoprime_iff_gcd_eq_one.1 hc.2,
    Int.isCoprime_iff_gcd_eq_one.1 hc'⟩, ⟨existsUnique_isSlopePowerSum v s (hne hc.1) hpow,
    existsUnique_isSlopePowerSum v s (hne hc.2) hpow,
    existsUnique_isSlopePowerSum v s (hne hc') hpow⟩,
    fun P Q S hP hQ hS => ?_⟩
  rw [isSlopePowerSum_eq_slopeBand v s hc.1 hP, isSlopePowerSum_eq_slopeBand v s hc.2 hQ,
    isSlopePowerSum_eq_slopeBand v s (p := p + r) (q := q + w) hc' hS]
  exact slopeBand_commutator _ _ _ hxy

end SkeinStructure

end
