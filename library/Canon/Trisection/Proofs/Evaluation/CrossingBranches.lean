/-
Branches of simple zeros and the order near a simple zero.
-/
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Branches of simple zeros

A smooth family of pairs of equations in two unknowns has near a zero with non-vanishing Jacobian
exactly one branch of zeros.  Near a simple zero of a function the order of the parameters is
that of the values, up to the sign of the derivative.

## Main results

* `HandleCalculus.exists_branch`: the branch.
* `HandleCalculus.eventually_lt_of_hasStrictDerivAt`: the order.
-/

noncomputable section

open Filter Function
open scoped Topology ContDiff

namespace HandleCalculus

/-- A family of two equations with a simple zero at the parameter zero has exactly one branch of
zeros near it. -/
theorem exists_branch {G : ℝ × ℝ × ℝ → ℝ × ℝ} {p₀ : ℝ × ℝ}
    (hG : ContDiffAt ℝ ∞ G (0, p₀)) (h0 : G (0, p₀) = 0)
    (hinj : ∀ v, fderiv ℝ G (0, p₀) (0, v) = 0 → v = 0) :
    ∃ φ : ℝ → ℝ × ℝ, φ 0 = p₀ ∧ Tendsto φ (𝓝 0) (𝓝 p₀) ∧
      (∀ᶠ e in 𝓝 0, G (e, φ e) = 0) ∧
      ∀ᶠ w in 𝓝 (0, p₀), G w = 0 → φ w.1 = w.2 := by
  have hd := hG.hasStrictFDerivAt (by simp)
  let L : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
    fderiv ℝ G (0, p₀) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)
  have hL : Injective L := (injective_iff_map_eq_zero _).2 hinj
  have hinv : L.IsInvertible :=
    ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap hL).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun v => rfl⟩
  have hiff := hd.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv
  refine ⟨hd.implicitFunctionOfProdDomain hinv, hiff.self_of_nhds.1 rfl,
    hd.tendsto_implicitFunctionOfProdDomain hinv, ?_, hiff.mono fun w hw hw0 => hw.1 (hw0.trans
      h0.symm)⟩
  filter_upwards [hd.eventually_apply_implicitFunctionOfProdDomain hinv] with e he
  rw [he, h0]

/-- Near a simple zero the values times the derivative follow the order of the parameters. -/
theorem eventually_lt_of_hasStrictDerivAt {v : ℝ → ℝ} {d t₀ : ℝ} (h : HasStrictDerivAt v d t₀)
    (hd : d ≠ 0) : ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, t₀), p.1 < p.2 → d * v p.1 < d * v p.2 := by
  have hb := h.hasStrictFDerivAt.isLittleO.def (show 0 < |d| / 2 by positivity)
  filter_upwards [hb] with p hp hlt
  have he : |v p.1 - v p.2 - d * (p.1 - p.2)| ≤ |d| / 2 * (p.2 - p.1) := by
    simpa [abs_of_neg (sub_neg.2 hlt), mul_comm] using hp
  have h2 : d * (v p.1 - v p.2 - d * (p.1 - p.2)) ≤
      |d| * (|d| / 2 * (p.2 - p.1)) :=
    (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left he (abs_nonneg d)))
  nlinarith [sq_abs d, mul_pos (pow_pos (abs_pos.2 hd) 2) (sub_pos.2 hlt)]

end HandleCalculus
