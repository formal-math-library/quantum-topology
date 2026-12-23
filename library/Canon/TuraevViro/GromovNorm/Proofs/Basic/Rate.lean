/-
The upper growth rate read on SO(3) state sums: comparison, products, invariance.
-/
import Canon.Bridge.Proofs.TuraevViro.InvariantOddStateSum
import Canon.Lemmas.TuraevViro.OddLevels
import Canon.TuraevViro.GromovNorm.Proofs.Basic.Exterior
import Canon.TuraevViro.GrowthRate

/-!
# The upper growth rate

The invariant at an odd level is the SO(3) state sum times a power of two which does not depend on
the level, and constant factors do not change exponential rates.  So the upper growth rate is that
of the SO(3) state sums, and depends only on the homeomorphism class of a toral manifold.

## Main results

* `TuraevViro.upperRate_le_of_norm_le_mul`: comparison up to a subexponential factor.
* `TuraevViro.upperRate_le_add_of_norm_le_mul`: rates add under products.
* `TuraevViro.GluedTetrahedra.upperGrowthRate_eq_upperRate_invariantSO3`
* `TuraevViro.GluedTetrahedra.upperGrowthRate_eq_of_homeomorph`
-/

noncomputable section

open Filter
open scoped Topology Real ENNReal Manifold

namespace TuraevViro

/-- The rate of a product is at most the sum of the rates, term by term. -/
theorem levelRate_le_add {u v w : ℕ → ℂ} {r : ℕ} (h : ‖u r‖ ≤ ‖v r‖ * ‖w r‖) :
    levelRate u r ≤ levelRate v r + levelRate w r := by
  rw [levelRate, levelRate, levelRate, ← EReal.left_distrib_of_nonneg_of_ne_top
    (EReal.coe_nonneg.2 (by positivity)) (EReal.coe_ne_top _), ← ENNReal.log_mul_add]
  refine mul_le_mul_of_nonneg_left (ENNReal.log_le_log ?_) (EReal.coe_nonneg.2 (by positivity))
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h

/-- Upper rates add under products, if both are bounded above. -/
theorem upperRate_le_add_of_norm_le_mul {u v w : ℕ → ℂ} {A B : ℝ}
    (h : ∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r}, ‖u r‖ ≤ ‖v r‖ * ‖w r‖)
    (hv : upperRate v ≤ A) (hw : upperRate w ≤ B) : upperRate u ≤ ((A + B : ℝ) : EReal) := by
  refine (limsup_le_limsup (h.mono fun r hr => levelRate_le_add hr)).trans
    ((EReal.limsup_add_le ?_ ?_).trans ?_)
  · exact .inr (hw.trans_lt (EReal.coe_lt_top B)).ne
  · exact .inl (hv.trans_lt (EReal.coe_lt_top A)).ne
  · rw [EReal.coe_add]
    exact add_le_add hv hw

/-- A factor whose rate is at most zero does not raise the upper rate. -/
theorem upperRate_le_of_norm_le_mul {u v w : ℕ → ℂ}
    (h : ∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r}, ‖u r‖ ≤ ‖v r‖ * ‖w r‖)
    (hv : upperRate v ≤ 0) : upperRate u ≤ upperRate w := by
  rcases eq_or_ne (upperRate w) ⊤ with hw | hw
  · exact hw ▸ le_top
  refine (limsup_le_limsup (h.mono fun r hr => levelRate_le_add hr)).trans
    ((EReal.limsup_add_le (.inr hw) (.inl (hv.trans_lt EReal.zero_lt_top).ne)).trans ?_)
  exact (add_le_add hv le_rfl).trans (zero_add _).le

/-- A constant has rate zero. -/
theorem upperRate_const {c : ℂ} (hc : c ≠ 0) : upperRate (fun _ => c) = 0 := by
  have := OddLevels.neBot
  refine Tendsto.limsup_eq ?_
  have : Tendsto (fun r : ℕ => 2 * π / r * Real.log ‖c‖) (atTop ⊓ 𝓟 {r : ℕ | Odd r}) (𝓝 0) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat (2 * π)).mono_left inf_le_left).mul_const
      (Real.log ‖c‖)
  refine (EReal.tendsto_coe.2 this).congr fun r => ?_
  rw [levelRate, ← ofReal_norm, ENNReal.log_ofReal_of_pos (norm_pos_iff.2 hc), ← EReal.coe_mul]

namespace GluedTetrahedra

variable {M : Type} [TopologicalSpace M]

/-- **The upper growth rate of the SO(3) state sums.** -/
theorem upperGrowthRate_eq_upperRate_invariantSO3 (T : GluedTetrahedra M) :
    T.upperGrowthRate = upperRate fun r =>
      T.invariantSO3 r (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _)) := by
  set b : ℤ := (Module.finrank (ZMod 2) (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{0} (ZMod 2)) 2).obj (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of M)) : ℤ) -
        T.numClosedComponents with hb
  have hroot : ∀ r : ℕ, (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _)) ^ 2 =
      QuantumGroup.turaevViroRoot r := fun r => by
    ext
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0, QuantumGroup.turaevViroRoot,
      Complex.expPrimitiveRoot, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  have h : ∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r}, T.invariantOdd r = 2 ^ b *
      T.invariantSO3 r (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _)) :=
    OddLevels.eventually_iff.2 ⟨3, fun r h3 ho => T.invariantOdd_eq_two_zpow_mul ho h3 (hroot r)⟩
  refine le_antisymm (upperRate_le_of_norm_le_mul (v := fun _ => (2 : ℂ) ^ b) ?_ ?_)
    (upperRate_le_of_norm_le_mul (v := fun _ => ((2 : ℂ) ^ b)⁻¹) ?_ ?_)
  · exact h.mono fun r hr => by rw [hr, norm_mul]
  · rw [upperRate_const (zpow_ne_zero _ two_ne_zero)]
  · exact h.mono fun r hr => by
      rw [hr, ← norm_mul, inv_mul_cancel_left₀ (zpow_ne_zero _ two_ne_zero)]
  · rw [upperRate_const (inv_ne_zero (zpow_ne_zero _ two_ne_zero))]

/-- **Invariance of the upper growth rate.**  Triangulations of homeomorphic compact oriented
manifolds bounded by tori have the same upper growth rate. -/
theorem upperGrowthRate_eq_of_homeomorph [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] {k : ℕ} (B : Manifold3.BoundaryTori M k)
    (μ : TopManifold.ROrientation ℤ 3 ↥(TopManifold.boundary 3 M)ᶜ) {N : Type}
    [TopologicalSpace N] (e : M ≃ₜ N) (T : GluedTetrahedra M) (T' : GluedTetrahedra N) :
    T.upperGrowthRate = T'.upperGrowthRate := by
  rw [upperGrowthRate_eq_upperRate_invariantSO3, upperGrowthRate_eq_upperRate_invariantSO3]
  exact limsup_congr (OddLevels.eventually_iff.2 ⟨3, fun r h3 ho => by
    rw [levelRate, levelRate, T.invariantSO3_eq_of_homeomorph B μ e T' ho h3]⟩)

end GluedTetrahedra

end TuraevViro

end
