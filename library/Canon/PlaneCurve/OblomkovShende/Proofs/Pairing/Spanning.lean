/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Assembly.Separation
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Pairing.CrossedStaircase
import Canon.PlaneCurve.OblomkovShende.Proofs.Induction.LinkLaw

/-!
# The pairings with staircases span those with Schur functions

The reading sends `Q` to `s ^ (-2)`, of infinite order, so the separation of Schur functions by
crossed staircases applies to a combination of pairings.

## Main statement

* `SkeinStructure.PlaneCurve.forall_schur_of_forall_staircase`.
-/

open SymmetricFunction (schur)

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {K : Type} [Field K] {v s : Kˣ} (R : SkeinReading K v s)

/-- A combination of pairings that vanishes on all staircases vanishes on all Schur functions. -/
theorem forall_schur_of_forall_staircase (n : ℕ) (a : YoungDiagram →₀ K)
    (h : ∀ Ns, IsStaircase n Ns → (a.sum fun μ r => r * R.read (pairingSeries μ Ns)) = 0)
    (ν : YoungDiagram) :
    (a.sum fun μ r => r *
      R.read (evalSeries (twistSeries (PowerSeries.C (schur ℤ μ * schur ℤ ν))))) = 0 := by
  let L : PowerSeries (MvPolynomial ℕ ℤ) →+ K := AddMonoidHom.mk'
    (fun H => a.sum fun μ r =>
      r * R.read (evalSeries (twistSeries (PowerSeries.C (schur ℤ μ) * H))))
    fun H H' => by
      simp only [mul_add, twistSeries_add, evalSeries_add, map_add]
      exact Finsupp.sum_add
  have hL : ∀ H, L (PowerSeries.X * H) = (s : K) ^ (-2 : ℤ) * L H := fun H => by
    simp [L, mul_left_comm _ PowerSeries.X H, twistSeries_X_mul, evalSeries_X_mul, R.read_X,
      Finsupp.mul_sum, mul_left_comm]
  have hq : Function.Injective fun i : ℕ => ((s : K) ^ (-2 : ℤ)) ^ i := fun i j e => by
    by_contra hne
    simp only [← zpow_natCast, ← zpow_mul] at e
    refine R.s_pow_ne_one (-2 * i - -2 * j) (by omega) (Units.ext ?_)
    rw [Units.val_zpow_eq_zpow_val, zpow_sub₀ s.ne_zero, e, div_self (zpow_ne_zero _ s.ne_zero),
      Units.val_one]
  simpa only [L, AddMonoidHom.mk'_apply, ← map_mul] using
    apply_C_schur_eq_zero_of_staircase hq (fun Ns => symSeries (crossedStaircase Ns))
      symSeries_crossedStaircase_nil symSeries_crossedStaircase_cons ν.cells.card n L hL
      (fun Ns _ hN => h Ns hN) ν rfl

end SkeinStructure.PlaneCurve

end
