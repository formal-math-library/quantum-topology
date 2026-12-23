/-
Tests for the R-symbols of the Fibonacci anyons.
-/
import Canon.Lemmas.Anyon.Fibonacci
import Canon.Published2.AnyonModel.Fibonacci

/-!
# Tests for the R-symbols of the Fibonacci anyons

* With the F-symbols of the golden string net for the square root of the golden ratio they satisfy
  the hexagon equations of Kitaev.
* The double exchange of two particles is given by the topological spin `e^{4πi/5}` of the particle.
* The double exchange of two particles is not trivial, so the exchange is not symmetric.
-/

namespace Published2.AnyonModel.FibonacciSanity

open Complex Real goldenRatio YangLee.StringNet

/-- Property. The F- and R-symbols of the Fibonacci anyons satisfy the hexagon equations. -/
theorem hexagon_fibonacciR :
    Anyon.Hexagon (fun a b c => vertexAllowed a b c = true) (fSymbol (√φ : ℝ)) fibonacciR := by
  have hs : ((√φ : ℝ) : ℂ) ^ 2 = φ := by
    rw [← ofReal_pow, Real.sq_sqrt Real.goldenRatio_pos.le]
  have hN : Anyon.fibN = fun a b c => vertexAllowed a b c = true := by
    funext a b c
    cases a <;> cases b <;> cases c <;> simp [Anyon.fibN, vertexAllowed]
  have hF : Anyon.fibF = fSymbol (√φ : ℝ) := by
    funext a b c u e f
    unfold Anyon.fibF
    rw [← hs]
    generalize ((√φ : ℝ) : ℂ) = s
    cases a <;> cases b <;> cases c <;> cases u <;> cases e <;> cases f <;>
      simp [Anyon.fibN, fSymbol, vertexAllowed, neg_div]
  have hR : Anyon.fibR = fibonacciR := by
    funext a b c
    cases a <;> cases b <;> cases c <;>
      simp [Anyon.fibR, Anyon.fibN, fibonacciR, vertexAllowed, neg_div]
  convert Anyon.hexagon_fibF using 1 <;> simp only [hN, hF, hR]

/-- Value. The double exchange of two particles `τ` is `θ⁻²` in the vacuum channel and `θ⁻¹` in the
channel `τ`, for the topological spin `θ = e^{4πi/5}` of the particle. -/
theorem fibonacciR_sq :
    fibonacciR true true false ^ 2 = (cexp (4 * π * I / 5) ^ 2)⁻¹ ∧
      fibonacciR true true true ^ 2 = (cexp (4 * π * I / 5))⁻¹ := by
  constructor
  · change cexp (-4 * π * I / 5) ^ 2 = _
    rw [← inv_pow, ← Complex.exp_neg]
    congr 2
    ring
  · change cexp (3 * π * I / 5) ^ 2 = _
    rw [← Complex.exp_neg, ← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨1, by push_cast; ring⟩

/-- The exchange is not symmetric: two particles `τ` exchanged twice in the channel `τ` get a
phase other than `1`. -/
theorem fibonacciR_mul_ne_one : fibonacciR true true true * fibonacciR true true true ≠ 1 := by
  change cexp (3 * π * I / 5) * cexp (3 * π * I / 5) ≠ 1
  rw [← Complex.exp_add, Ne, Complex.exp_eq_one_iff]
  rintro ⟨n, hn⟩
  have h1 : (6 : ℂ) = 10 * n := by
    have h2 : ((6 : ℂ) - 10 * n) * (π * I) = 0 := by linear_combination 5 * hn
    have h3 : (π * I : ℂ) ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right h3)
  have h4 : (6 : ℤ) = 10 * n := by exact_mod_cast h1
  omega

end Published2.AnyonModel.FibonacciSanity
