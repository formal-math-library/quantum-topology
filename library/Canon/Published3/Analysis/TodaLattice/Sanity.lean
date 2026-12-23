/-
Tests for the force of a generalised Toda lattice.
-/
import Canon.Published3.Analysis.TodaLattice
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Tests for the force of a generalised Toda lattice

* The force is minus the gradient of the potential, and the energy is conserved.
* For the simple roots of `sl_n` it is the force in the lattice of Toda: each particle is pushed by
  its two neighbours, exponentially in the distance.
* In one dimension the equation of motion has the solution `log (2 / cosh² t)`, a particle that
  bounces off the potential, and with a negative constant it is the equation `u'' = exp (2 u)` of
  Liouville, solved by `-log t`.
* A translation of the position rescales the constants.
-/

namespace Published3.TodaLatticeSanity

open Finset
open scoped RealInnerProductSpace

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### The potential -/

/-- The potential energy. -/
noncomputable def potential (r : ι → ℝ) (ψ : ι → V) (q : V) : ℝ := ∑ i, r i * Real.exp ⟪ψ i, q⟫

/-- **The force is minus the gradient of the potential.** -/
theorem hasGradientAt_potential [CompleteSpace V] (r : ι → ℝ) (ψ : ι → V) (q : V) :
    HasGradientAt (potential r ψ) (-todaForce r ψ q) q := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h : ∀ i, HasFDerivAt (fun q => r i * Real.exp ⟪ψ i, q⟫)
      (r i • Real.exp ⟪ψ i, q⟫ • innerSL ℝ (ψ i)) q := fun i =>
    ((innerSL ℝ (ψ i)).hasFDerivAt.exp).const_mul (r i)
  refine (HasFDerivAt.fun_sum fun i _ => h i).congr_fderiv ?_
  ext v
  simp [todaForce, mul_assoc]

/-- **The energy is conserved** along every solution of the equation of motion. -/
theorem energy_eq [CompleteSpace V] (r : ι → ℝ) (ψ : ι → V) {q p : ℝ → V}
    (hq : ∀ t, HasDerivAt q (p t) t) (hp : ∀ t, HasDerivAt p (todaForce r ψ (q t)) t) (s t : ℝ) :
    ‖p s‖ ^ 2 / 2 + potential r ψ (q s) = ‖p t‖ ^ 2 / 2 + potential r ψ (q t) := by
  refine is_const_of_deriv_eq_zero (f := fun t => ‖p t‖ ^ 2 / 2 + potential r ψ (q t)) ?_ ?_ s t
  all_goals
    have h : ∀ t, HasDerivAt (fun t => ‖p t‖ ^ 2 / 2 + potential r ψ (q t)) 0 t := fun t => by
      have h1 := ((hp t).norm_sq.div_const 2).add
        ((hasGradientAt_potential r ψ (q t)).hasFDerivAt.comp_hasDerivAt t (hq t))
      refine h1.congr_deriv ?_
      simp [real_inner_comm]
  · exact fun t => (h t).differentiableAt
  · exact fun t => (h t).deriv

/-- A translation of the position rescales the constants. -/
theorem todaForce_add (r : ι → ℝ) (ψ : ι → V) (q c : V) :
    todaForce r ψ (q + c) = todaForce (fun i => r i * Real.exp ⟪ψ i, c⟫) ψ q := by
  simp only [todaForce, inner_add_right, Real.exp_add]
  exact congrArg _ (sum_congr rfl fun i _ => by congr 1; ring)

/-! ### The lattice of Toda -/

/-- The simple roots of `sl_n`, the differences of neighbouring coordinates. -/
noncomputable def chainRoot (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin (n + 1)) :=
  EuclideanSpace.single i.castSucc 1 - EuclideanSpace.single i.succ 1

/-- The force on each particle. -/
theorem todaForce_chainRoot {n : ℕ} (q : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin (n + 1)) :
    todaForce (fun _ => 1) (chainRoot n) q j =
      (∑ i : Fin n with i.succ = j, Real.exp (q i.castSucc - q i.succ)) -
        ∑ i : Fin n with i.castSucc = j, Real.exp (q i.castSucc - q i.succ) := by
  have h : ∀ i, ⟪chainRoot n i, q⟫ = q i.castSucc - q i.succ := fun i => by
    simp [chainRoot, inner_sub_left, EuclideanSpace.inner_single_left]
  simp only [todaForce, h, one_mul, sum_filter, PiLp.neg_apply, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.smul_apply, smul_eq_mul, ← sum_sub_distrib, ← sum_neg_distrib]
  simp only [chainRoot, PiLp.sub_apply, PiLp.single_apply]
  refine sum_congr rfl fun i _ => ?_
  simp only [eq_comm (a := j)]
  split_ifs <;> ring

/-- **The lattice of Toda**: a particle between two others is pushed forward by the one behind and
back by the one in front. -/
theorem todaForce_chain_middle {n : ℕ} (q : EuclideanSpace ℝ (Fin (n + 2))) (i : Fin n) :
    todaForce (fun _ => 1) (chainRoot (n + 1)) q i.succ.castSucc =
      Real.exp (q i.castSucc.castSucc - q i.succ.castSucc) -
        Real.exp (q i.succ.castSucc - q i.succ.succ) := by
  rw [todaForce_chainRoot, sum_filter, sum_filter, Fintype.sum_eq_single i.castSucc,
    Fintype.sum_eq_single i.succ]
  · simp only [Fin.succ_castSucc, if_true]
  · intro k hk
    exact if_neg fun h => hk (Fin.castSucc_injective _ h)
  · intro k hk
    exact if_neg fun h => hk (Fin.succ_injective _ (h.trans (Fin.succ_castSucc i).symm))

/-- The first particle is only pushed back, the last one only forward. -/
theorem todaForce_chain_ends {n : ℕ} (q : EuclideanSpace ℝ (Fin (n + 2))) :
    todaForce (fun _ => 1) (chainRoot (n + 1)) q 0 = -Real.exp (q 0 - q 1) ∧
      todaForce (fun _ => 1) (chainRoot (n + 1)) q (Fin.last (n + 1)) =
        Real.exp (q (Fin.last n).castSucc - q (Fin.last (n + 1))) := by
  constructor
  · rw [todaForce_chainRoot, sum_filter, sum_filter, Fintype.sum_eq_single 0]
    · simp
    · intro k _
      simp
  · rw [todaForce_chainRoot, sum_filter, sum_filter, Fintype.sum_eq_single (Fin.last n)]
    · simp [Fin.castSucc_ne_last]
    · intro k hk
      exact if_neg fun h => hk (Fin.succ_injective _ (h.trans (Fin.succ_last n).symm))

/-! ### One dimension -/

/-- In one dimension, with the constant one, the force is `-exp q`. -/
theorem todaForce_one (q : ℝ) :
    todaForce (fun _ : Unit => 1) (fun _ => (1 : ℝ)) q = -Real.exp q := by
  simp [todaForce]

/-- **A solution**: `log (2 / cosh² t)`, which comes in from minus infinity and returns. -/
theorem hasDerivAt_bounce (t : ℝ) :
    HasDerivAt (fun t => Real.log (2 / Real.cosh t ^ 2)) (-2 * Real.tanh t) t ∧
      HasDerivAt (fun t => -2 * Real.tanh t)
        (todaForce (fun _ : Unit => 1) (fun _ => (1 : ℝ)) (Real.log (2 / Real.cosh t ^ 2))) t := by
  have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have hs := Real.cosh_sq t
  constructor
  · have h := ((((Real.hasDerivAt_cosh t).pow 2).inv (pow_ne_zero 2 hc)).const_mul 2).log
      (by simpa using hc)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t => by simp [div_eq_mul_inv])
    simp only [Real.tanh_eq_sinh_div_cosh, Pi.pow_apply, Pi.inv_apply]
    field_simp
    ring
  · have h := ((Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hc).const_mul (-2)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t => by
      simp [Real.tanh_eq_sinh_div_cosh])
    rw [todaForce_one, Real.exp_log (by positivity)]
    field_simp
    linear_combination -hs

/-- **The equation of Liouville** `u'' = exp (2 u)` is the case of the constant `-1/2` and the
vector `2`; it has the solution `-log t`. -/
theorem liouville (u : ℝ) {t : ℝ} (ht : 0 < t) :
    todaForce (fun _ : Unit => -1 / 2) (fun _ => (2 : ℝ)) u = Real.exp (2 * u) ∧
      HasDerivAt (fun t => -Real.log t) (-t⁻¹) t ∧
      HasDerivAt (fun t => -t⁻¹)
        (todaForce (fun _ : Unit => -1 / 2) (fun _ => (2 : ℝ)) (-Real.log t)) t := by
  have h : ∀ u : ℝ, todaForce (fun _ : Unit => -1 / 2) (fun _ => (2 : ℝ)) u = Real.exp (2 * u) :=
    fun u => by
      simp [todaForce, mul_comm u]
      ring
  refine ⟨h u, (Real.hasDerivAt_log ht.ne').neg, (hasDerivAt_inv ht.ne').neg.congr_deriv ?_⟩
  rw [h, neg_neg, show 2 * -Real.log t = -(2 * Real.log t) by ring, Real.exp_neg, two_mul,
    Real.exp_add, Real.exp_log ht, sq]

end Published3.TodaLatticeSanity
