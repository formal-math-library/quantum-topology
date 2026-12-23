import Canon.Other.Proofs.Lemmas.QuantumGroup.Alcove.Geometry
import Canon.Other.Proofs.QuantumGroup.SimpleDatum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Quantum dimensions at a level are positive

At `q = exp (π i / ℓ)` each factor `q ^ m - q ^ (-m)` with `0 < m < ℓ` is `2 i` times a positive
sine. If the lacing number divides `ℓ`, all pairings of `λ + ρ` with positive roots lie in that
range for `λ` in the alcove, so the trace of `K_{2ρ}` on its Weyl module is a positive real.

## Main results

* `Canon.CartanDatum.IsFiniteType.exists_pos_weylProduct_eq`
* `Canon.LusztigSpecialisation.exists_pos_trace_pivotalElement_weylModule`
-/

noncomputable section

open Finsupp

namespace Canon

/-- At `exp (π i / ℓ)` the difference of opposite powers is `2 i` times a sine. -/
lemma zpow_sub_zpow_neg_eq_sin {ζ : ℂˣ} {ℓ : ℕ}
    (hζ : (ζ : ℂ) = Complex.exp (Real.pi * Complex.I / ℓ)) (m : ℤ) :
    ((ζ ^ m : ℂˣ) : ℂ) - ((ζ ^ (-m) : ℂˣ) : ℂ) =
      2 * Complex.I * (Real.sin (Real.pi * m / ℓ) : ℝ) := by
  rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, hζ, ← Complex.exp_int_mul,
    ← Complex.exp_int_mul, Complex.ofReal_sin, Complex.sin]
  have e1 : ((m : ℂ)) * (Real.pi * Complex.I / ℓ) =
      ((Real.pi * m / ℓ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have e2 : ((-m : ℤ) : ℂ) * (Real.pi * Complex.I / ℓ) =
      -((Real.pi * m / ℓ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [e1, e2]
  linear_combination (Complex.exp (((Real.pi * m / ℓ : ℝ) : ℂ) * Complex.I) -
    Complex.exp (-((Real.pi * m / ℓ : ℝ) : ℂ) * Complex.I)) * Complex.I_mul_I

namespace CartanDatum

variable {I : Type*} {D : CartanDatum I}

/-- When every pairing with a positive root lies strictly between zero and `ℓ`, the Weyl product
at `exp (π i / ℓ)` is a power of `2 i` times a positive real. -/
theorem IsFiniteType.exists_pos_weylProduct_eq (h : D.IsFiniteType) {ζ : ℂˣ} {ℓ : ℕ}
    (hζ : (ζ : ℂ) = Complex.exp (Real.pi * Complex.I / ℓ)) {x : I → ℤ}
    (hx : ∀ β ∈ D.positiveRoots, 0 < D.weightPairing x β ∧ D.weightPairing x β < ℓ) :
    ∃ P : ℝ, 0 < P ∧
      D.weylProduct ζ x = (2 * Complex.I) ^ h.finite_positiveRoots.toFinset.card * (P : ℂ) := by
  refine ⟨∏ β ∈ h.finite_positiveRoots.toFinset, Real.sin (Real.pi * D.weightPairing x β / ℓ),
    Finset.prod_pos fun β hβ => ?_, ?_⟩
  · obtain ⟨h0, h1⟩ := hx β (by simpa using hβ)
    have h0' : (0 : ℝ) < D.weightPairing x β := by exact_mod_cast h0
    have h1' : (D.weightPairing x β : ℝ) < ℓ := by exact_mod_cast h1
    have hℓ : (0 : ℝ) < ℓ := h0'.trans h1'
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ hℓ]
    exact mul_lt_mul_of_pos_left h1' Real.pi_pos
  · rw [h.weylProduct_eq_prod, Complex.ofReal_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun β _ => zpow_sub_zpow_neg_eq_sin hζ _

/-- If the lacing number divides `ℓ`, a weight of the alcove of a normalised simple datum pairs,
shifted by `ρ`, with every positive root strictly between zero and `ℓ`. -/
theorem IsNormalisedSimple.weightPairing_lt_level [Fintype I] (h : D.IsNormalisedSimple) {ℓ : ℕ}
    (hdvd : D.lacingNumber ∣ ℓ) {μ : I → ℤ} (hμ : μ ∈ D.fundamentalAlcove ℓ) {β : I →₀ ℤ}
    (hβ : β ∈ D.positiveRoots) :
    0 < D.weightPairing (μ + D.weylVector) β ∧ D.weightPairing (μ + D.weylVector) β < ℓ := by
  refine ⟨weightPairing_pos hμ.1 hβ.2 (ne_zero_of_mem_positiveRoots hβ), ?_⟩
  obtain ⟨θ, hθ⟩ := h.1.exists_isHighestRoot
  obtain ⟨φ, hφ⟩ := h.1.exists_isHighestShortRoot
  have hb := hμ.2 φ θ hφ (by rw [IsAlcoveWallRoot, if_pos hdvd]; exact hθ)
  rw [h.2 φ hφ.1] at hb
  have := weightPairing_mono (D := D) (x := μ + D.weylVector) (fun i => (hμ.1 i).le) (hθ.2 β hβ)
  linarith

end CartanDatum

namespace LusztigSpecialisation

variable {I : Type*} [Fintype I] {D : CartanDatum I}

/-- At `exp (π i / ℓ)`, `ℓ` a multiple of the lacing number, the trace of `K_{2ρ}` on the Weyl
module of a weight of the alcove is a positive real. -/
theorem exists_pos_trace_pivotalElement_weylModule (hD : D.IsNormalisedSimple) {ζ : ℂˣ} {ℓ : ℕ}
    (hdvd : D.lacingNumber ∣ ℓ) (h0 : (0 : I → ℤ) ∈ D.fundamentalAlcove ℓ)
    (hζ : (ζ : ℂ) = Complex.exp (Real.pi * Complex.I / ℓ)) {n : I → ℕ}
    (hn : (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ) :
    ∃ r : ℝ, 0 < r ∧ LinearMap.trace ℂ (WeylModule D ζ n)
      (Algebra.lsmul ℂ ℂ (WeylModule D ζ n) (pivotalElement D ζ)) = r := by
  obtain ⟨P, hP, eP⟩ := hD.1.1.exists_pos_weylProduct_eq hζ
    fun β hβ => hD.weightPairing_lt_level hdvd hn hβ
  obtain ⟨P₀, hP₀, eP₀⟩ := hD.1.1.exists_pos_weylProduct_eq hζ (x := D.weylVector)
    fun β hβ => by simpa using hD.weightPairing_lt_level hdvd h0 hβ
  refine ⟨P / P₀, div_pos hP hP₀, ?_⟩
  have hne : ((2 * Complex.I : ℂ) ^ hD.1.1.finite_positiveRoots.toFinset.card) * (P₀ : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero Complex.I_ne_zero))
      (Complex.ofReal_ne_zero.2 hP₀.ne')
  refine mul_right_cancel₀ hne ?_
  conv_lhs => rw [← eP₀]
  rw [trace_pivotalElement_mul_weylProduct ζ hD.1.1 n, eP, Complex.ofReal_div]
  have : (P₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hP₀.ne'
  field_simp

end LusztigSpecialisation

end Canon

end
