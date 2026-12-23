import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.AdjointAction
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.Antipode

/-!
# The adjoint action of divided powers on `U_ℏ`

Both `E_i ▷` and `F_i ▷` are sums of two q-commuting multiplication operators, so their divided
powers are given by the q-binomial theorem; `K_γ ▷` is conjugation.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Section 5.2.

## Main statements

* `Canon.FormalQuantumGroup.IsStandardData.adjoint_dividedE`, `adjoint_dividedF`: the divided
  powers.
* `Canon.FormalQuantumGroup.IsStandardData.adjoint_K`: the group-like elements.
-/

open PowerSeries MulOpposite LinearMap
open Finsupp (single)

noncomputable section

namespace Canon.FormalQuantumGroup.IsStandardData

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [CommRing k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} (h : IsStandardData D d w)
  (i : I) (n : ℕ) (x : FormalQuantumGroup D.a d)

/-- `E_i^(n) ▷ x` in divided powers. -/
theorem adjoint_dividedE : h.adjoint (dividedE D.a d i n) x = ∑ j ∈ Finset.range (n + 1),
    ((q d i ^ (-((j : ℤ) * ((n : ℤ) - j))) : (PowerSeries k)ˣ) : PowerSeries k) •
      (K D.a d (single i (1 : ℤ)) ^ j * (dividedE D.a d i (n - j) * x) *
        (invFactorial d i j • (h.antipode (E D.a d i)).unop ^ j)) := by
  set s := (h.antipode (E D.a d i)).unop with hs
  set kk := K D.a d (single i (1 : ℤ)) with hkk
  have hsum : h.adjoint (E D.a d i) =
      mulLeft (PowerSeries k) kk * mulRight (PowerSeries k) s +
        mulLeft (PowerSeries k) (E D.a d i) := LinearMap.ext fun y => by
    rw [h.adjoint_E, ← K_single_one, ← hs, ← hkk, add_comm]
    simp [mul_assoc]
  have hq : mulLeft (PowerSeries k) (E D.a d i) *
        (mulLeft (PowerSeries k) kk * mulRight (PowerSeries k) s) =
      ((q d i ^ (-2 : ℤ) : (PowerSeries k)ˣ) : PowerSeries k) •
        ((mulLeft (PowerSeries k) kk * mulRight (PowerSeries k) s) *
          mulLeft (PowerSeries k) (E D.a d i)) := LinearMap.ext fun y => by
    simp only [Module.End.mul_apply, LinearMap.smul_apply, mulLeft_apply, mulRight_apply]
    rw [← mul_assoc, mul_assoc (E D.a d i) y s, ← mul_assoc kk, hkk,
      K_mul_E h.coe_scaling, form_single_self, q_eq_vParam_pow (h.coe_scaling i), ← vParam,
      smul_mul_assoc, smul_smul, ← Units.val_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add,
      show (D.d i : ℤ) * -2 + 2 * (D.d i : ℤ) = 0 by ring, zpow_zero, Units.val_one, one_smul,
      mul_assoc]
  rw [dividedE, map_smul, map_pow, hsum, invFactorial_smul_add_pow hq, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(commute_mulLeft_right kk s).mul_pow, LinearMap.pow_mulLeft, LinearMap.pow_mulRight,
    LinearMap.pow_mulLeft]
  simp only [Module.End.mul_apply, LinearMap.smul_apply, mulLeft_apply, mulRight_apply, dividedE,
    smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
  congr 1
  ring

/-- `F_i^(n) ▷ x` in divided powers. -/
theorem adjoint_dividedF : h.adjoint (dividedF D.a d i n) x = ∑ j ∈ Finset.range (n + 1),
    ((q d i ^ (-((j : ℤ) * ((n : ℤ) - j))) : (PowerSeries k)ˣ) : PowerSeries k) •
      (dividedF D.a d i j * (x * (invFactorial d i (n - j) •
          (h.antipode (F D.a d i)).unop ^ (n - j))) * K D.a d (single i (1 : ℤ)) ^ j) := by
  set s := (h.antipode (F D.a d i)).unop with hs
  set kk := K D.a d (single i (1 : ℤ)) with hkk
  have hsum : h.adjoint (F D.a d i) =
      mulLeft (PowerSeries k) (F D.a d i) * mulRight (PowerSeries k) kk +
        mulRight (PowerSeries k) s := LinearMap.ext fun y => by
    rw [h.adjoint_F, ← K_single_one, ← hs, ← hkk]
    simp [mul_assoc]
  have hks : kk * s = ((q d i ^ (-2 : ℤ) : (PowerSeries k)ˣ) : PowerSeries k) • (s * kk) := by
    rw [hs, IsStandardData.antipode, antipodeHom_F, ← K_single_one, ← hkk, mul_neg, neg_mul,
      ← mul_assoc, hkk, K_mul_F h.coe_scaling, form_single_self,
      q_eq_vParam_pow (h.coe_scaling i), ← vParam, smul_mul_assoc, smul_neg, ← zpow_natCast,
      ← zpow_mul, show (D.d i : ℤ) * -2 = -(2 * (D.d i : ℤ)) by ring]
  have hq : mulRight (PowerSeries k) s *
        (mulLeft (PowerSeries k) (F D.a d i) * mulRight (PowerSeries k) kk) =
      ((q d i ^ (-2 : ℤ) : (PowerSeries k)ˣ) : PowerSeries k) •
        ((mulLeft (PowerSeries k) (F D.a d i) * mulRight (PowerSeries k) kk) *
          mulRight (PowerSeries k) s) := LinearMap.ext fun y => by
    simp only [Module.End.mul_apply, LinearMap.smul_apply, mulLeft_apply, mulRight_apply,
      mul_assoc, hks, mul_smul_comm]
  rw [dividedF, map_smul, map_pow, hsum, invFactorial_smul_add_pow hq, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(commute_mulLeft_right (F D.a d i) kk).mul_pow, LinearMap.pow_mulLeft,
    LinearMap.pow_mulRight, LinearMap.pow_mulRight]
  simp only [Module.End.mul_apply, LinearMap.smul_apply, mulLeft_apply, mulRight_apply, dividedF,
    smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]

/-- `K γ ▷ x = K γ x K (-γ)`. -/
theorem adjoint_K (γ : I →₀ ℤ) :
    h.adjoint (K D.a d γ) x = K D.a d γ * x * K D.a d (-γ) := by
  induction γ using Finsupp.induction_linear generalizing x with
  | zero => rw [K_zero_eq_one, map_one, Module.End.one_apply, neg_zero, K_zero_eq_one, one_mul,
      mul_one]
  | add γ δ hγ hδ =>
    rw [← K_mul_K, map_mul, Module.End.mul_apply, hδ, hγ, neg_add_rev, ← K_mul_K (-δ)]
    simp only [mul_assoc]
  | single i z =>
    induction z using Int.induction_on generalizing x with
    | zero => rw [Finsupp.single_zero, K_zero_eq_one, map_one, Module.End.one_apply, neg_zero,
        K_zero_eq_one, one_mul, mul_one]
    | succ m ih =>
      rw [Finsupp.single_add, ← K_mul_K, map_mul, Module.End.mul_apply, ih, K_single_one,
        (h.adjoint_kSeries i x).1, ← K_single_one, ← K_single_neg_one, neg_add_rev, ← K_mul_K,
        Finsupp.single_neg]
      simp only [mul_assoc]
    | pred m ih =>
      rw [sub_eq_add_neg, Finsupp.single_add, ← K_mul_K, map_mul, Module.End.mul_apply, ih,
        K_single_neg_one, (h.adjoint_kSeries i x).2, ← K_single_one, ← K_single_neg_one,
        neg_add_rev, ← K_mul_K]
      simp only [mul_assoc, ← Finsupp.single_neg, neg_neg]

end Canon.FormalQuantumGroup.IsStandardData

end
