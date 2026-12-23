import Canon.Other.Proofs.Lemmas.Knot.TorusClass
import Canon.Other.Proofs.Lemmas.Skein.LoopClass
import Canon.Other.Proofs.Lemmas.Skein.Torus.Threaded
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.AlgebraMap

/-!
# The traces of threaded curves on the torus

A linear form on the skein algebra of the torus that sends each link to its product of negated
traces for a representation of the fundamental group is multiplicative, and it sends the threaded
element `(a, b)` to the trace of the straight loop of that slope, with the sign
`(-1) ^ (a + b + a b)`.

## Main results

* `Canon.Skein.Torus.apply_threaded`
-/

noncomputable section

open scoped Manifold ContDiff MatrixGroups
open Polynomial

namespace Canon.Skein.Torus

variable {S R : Type*} [CommRing S] [CommRing R] [Algebra S R] {A : Sˣ}
  (σ : FundamentalGroup Torus 1 →* SL(2, R)) {φ : SkeinAlgebra orientation S A →ₗ[S] R}
  (hφ : ∀ L, φ (SkeinAlgebra.mk orientation S A L) = linkTrace (thickenedRepresentation σ) L)

/-- The trace of a straight curve is minus that of its loop. -/
theorem linkTrace_curve (p q : ℤ) (h : IsCoprime p q) :
    linkTrace (thickenedRepresentation σ) (curve 1 p q h).flatLift =
      -slTrace (σ (torusBaseClass q p)) := by
  rw [thickenedRepresentation, linkTrace_comp]
  refine (Fintype.prod_subsingleton _ (⟨0, Nat.one_pos⟩ : Fin _)).trans (congrArg Neg.neg ?_)
  have hrep : LoopRepresents (fun t : ℝ => Circle.exp (2 * Real.pi * t))
      (FundamentalGroup.fromPath ⟦circlePath⟧) := by
    have h1 := LoopRepresents.of_curveClass (ContinuousMap.id Circle)
    exact h1
  have h1 : torusCurve q p (1 : Circle) = 1 := by simp [torusCurve, Prod.ext_iff]
  rw [show σ (torusBaseClass q p) =
      σ.comp (FundamentalGroup.mapOfEq (torusCurve q p) h1)
        (FundamentalGroup.fromPath ⟦circlePath⟧) from rfl,
    trace_eq_loopTrace (c := ⟨_, by fun_prop⟩) hrep,
    loopTrace_map σ (torusCurve q p) h1 fun t => by
      simp [mul_add, Circle.exp_add, Circle.exp_two_pi]]
  congr 1
  ext1 t
  have hz : ∀ n : ℤ, Circle.exp (2 * Real.pi * n * t) = Circle.exp (2 * Real.pi * t) ^ n :=
    fun n => by rw [← Circle.exp_zsmul, zsmul_eq_mul]; congr 1; ring
  show line 1 p q t = (Circle.exp (2 * Real.pi * t) ^ p, Circle.exp (2 * Real.pi * t) ^ q)
  simp [line, hz]

/-- The Chebyshev polynomial at a negated trace is a signed trace of a power. -/
theorem eval_C_neg_slTrace (X : SL(2, R)) (n : ℕ) :
    (Chebyshev.C R n).eval (-slTrace X) = (-1) ^ n * slTrace (X ^ n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [slTrace]
    | 1 => simp
    | m + 2 =>
      rw [show ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 by omega, Chebyshev.C_add_two, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_X, show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by omega,
        ih (m + 1) (by omega), ih m (by omega)]
      have h := slTrace_mul_slTrace (X ^ (m + 1)) X
      rw [← pow_succ' X (m + 1), pow_succ' X m, inv_mul_cancel_left, ← pow_succ' X m] at h
      linear_combination (-1 : R) ^ m * h

include hφ

/-- The linear form is multiplicative. -/
theorem apply_mul (u v : SkeinAlgebra orientation S A) : φ (u * v) = φ u * φ v := by
  induction u using SkeinAlgebra.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp [add_mul, ha, hb]
  | hmk r L =>
    induction v using SkeinAlgebra.induction_on with
    | h0 => simp
    | hadd a b ha hb => simp only [mul_add, map_add, ha, hb]
    | hmk s K => simp [SkeinAlgebra.mk_mul_mk, hφ, linkTrace_stack]

/-- The linear form on a threaded element. -/
theorem apply_threaded (a b : ℤ) : φ (threaded A a b) =
    (((-1) ^ (a + b + a * b) : Rˣ) : R) * slTrace (σ (torusBaseClass b a)) := by
  let f : SkeinAlgebra orientation S A →ₐ[S] R :=
    AlgHom.ofLinearMap φ ((hφ _).trans (Fin.prod_univ_zero _)) (apply_mul σ hφ)
  rcases eq_or_ne (Int.gcd a b) 0 with hg | hg
  · obtain ⟨rfl, rfl⟩ := Int.gcd_eq_zero_iff.1 hg
    rw [threaded_zero_zero, torusBaseClass_zero, map_one]
    exact (map_ofNat f 2).trans (by simp [slTrace])
  · obtain ⟨p, q, hpq, ha, hb⟩ : ∃ p q : ℤ, IsCoprime p q ∧ a = (Int.gcd a b : ℤ) * p ∧
        b = (Int.gcd a b : ℤ) * q :=
      ⟨_, _, Int.isCoprime_iff_gcd_eq_one.2
        (Int.gcd_div_gcd_div_gcd (Nat.pos_of_ne_zero hg)),
        (Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)).symm,
        (Int.mul_ediv_cancel' (Int.gcd_dvd_right a b)).symm⟩
    generalize hn : Int.gcd a b = n at ha hb
    subst ha hb
    rw [threaded_multiple A p q hpq n (by omega), threaded_of_isCoprime A p q hpq]
    refine (Polynomial.aeval_algHom_apply f _ _).symm.trans ?_
    rw [show f (SkeinAlgebra.mk orientation S A (curve 1 p q hpq).flatLift) = _ from
        (hφ _).trans (linkTrace_curve σ p q hpq), Polynomial.aeval_def,
      ← Polynomial.eval_map, Chebyshev.map_C, eval_C_neg_slTrace,
      ← torusBaseClass_zpow, map_zpow, zpow_natCast]
    congr 1
    have hodd : Odd (p + q + p * q) := by
      rw [← Int.not_even_iff_odd]
      intro h
      have h' : Even p ∧ Even q := by
        rcases Int.even_or_odd p with hp | hp <;> rcases Int.even_or_odd q with hq | hq <;>
          simp_all [Int.even_add, Int.even_mul, ← Int.not_even_iff_odd]
      obtain ⟨⟨p', rfl⟩, ⟨q', rfl⟩⟩ := h'
      exact (by decide : ¬ ((2 : ℤ) = 1 ∨ (2 : ℤ) = -1)) (Int.isUnit_iff.1
        (hpq.isUnit_of_dvd' ⟨p', by ring⟩ ⟨q', by ring⟩))
    rcases Nat.even_or_odd n with he | ho
    · obtain ⟨k, rfl⟩ := he
      rw [(Even.neg_one_pow ⟨k, rfl⟩), Even.neg_one_zpow ⟨k * p + k * q + 2 * k * k * p * q,
        by push_cast; ring⟩, Units.val_one]
    · obtain ⟨k, rfl⟩ := ho
      rw [(Odd.neg_one_pow ⟨k, rfl⟩), Odd.neg_one_zpow, Units.val_neg, Units.val_one]
      obtain ⟨j, hj⟩ := hodd
      exact ⟨k * p + k * q + 2 * k * k * p * q + 2 * k * p * q + j,
          by push_cast; linear_combination hj⟩

end Canon.Skein.Torus

end
