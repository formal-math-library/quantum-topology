import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.Adjoint

/-!
# The antipode maps the integral form onto itself

The image of the integral form under the antipode is a subring, and it contains the generators:
`S (K γ) = K (-γ)`, and the divided powers are their images times powers of `K_i` and of `q_i`.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Section 5.2.

## Main statements

* `Canon.FormalQuantumGroup.IsStandardData.exists_antipode_eq_of_mem_integralForm`.
-/

open MulOpposite
open Finsupp (single)

noncomputable section

namespace Canon.FormalQuantumGroup.IsStandardData

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [CommRing k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I}

/-- Every element of the integral form is the antipode of one. -/
theorem exists_antipode_eq_of_mem_integralForm (h : IsStandardData D d w)
    {x : FormalQuantumGroup D.a d} (hx : x ∈ integralForm D.a d) :
    ∃ y ∈ integralForm D.a d, (h.antipode y).unop = x := by
  let S : Subring (FormalQuantumGroup D.a d) :=
    { carrier := {x | ∃ y ∈ integralForm D.a d, (h.antipode y).unop = x}
      zero_mem' := ⟨0, zero_mem _, by rw [map_zero, unop_zero]⟩
      one_mem' := ⟨1, one_mem _, by rw [map_one, unop_one]⟩
      add_mem' := by
        rintro _ _ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
        exact ⟨y + z, add_mem hy hz, by rw [map_add, unop_add]⟩
      neg_mem' := by
        rintro _ ⟨y, hy, rfl⟩
        exact ⟨-y, neg_mem hy, by rw [map_neg, unop_neg]⟩
      mul_mem' := by
        rintro _ _ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
        exact ⟨z * y, mul_mem hz hy, by rw [map_mul, unop_mul]⟩ }
  have hs : ∀ (i : I) (s : ℕ) (z : ℤ) {y : FormalQuantumGroup D.a d}, y ∈ S →
      ((-1 : PowerSeries k) ^ s * ((q d i ^ z : (PowerSeries k)ˣ) : PowerSeries k)) • y ∈ S := by
    rintro i s z _ ⟨y, hy, rfl⟩
    exact ⟨_, sign_q_zpow_smul_mem_integralForm (h.coe_scaling i) s z hy,
      by rw [map_smul, unop_smul]⟩
  have hK : ∀ γ, K D.a d γ ∈ S := fun γ ↦ ⟨_, K_mem_integralForm (-γ), by
    rw [IsStandardData.antipode, antipodeHom_K, neg_neg]⟩
  have hone : ∀ (i : I) (s : ℕ) (z : ℤ),
      ((-1 : PowerSeries k) ^ s * ((q d i ^ z : (PowerSeries k)ˣ) : PowerSeries k)) *
        ((-1 : PowerSeries k) ^ s * ((q d i ^ (-z) : (PowerSeries k)ˣ) : PowerSeries k)) = 1 := by
    intro i s z
    rw [mul_mul_mul_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, ← Units.val_mul,
      ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
  refine map_mem_of_mem_integralForm (RingHom.id _) S (fun i m ↦ ?_) (fun i m ↦ ?_) hK
    (fun z ↦ ⟨_, vParam_zpow_smul_mem_integralForm z (one_mem _),
      by rw [map_smul, map_one, unop_smul, unop_one]; rfl⟩) hx
  · change dividedE D.a d i m ∈ S
    set c : PowerSeries k :=
      (-1) ^ m * ((q d i ^ (2 * (m.choose 2 : ℤ)) : (PowerSeries k)ˣ) : PowerSeries k) with hc
    have hE : (h.antipode (dividedE D.a d i m)).unop =
        c • (K D.a d (-((m : ℤ) • single i (1 : ℤ))) * dividedE D.a d i m) := by
      rw [dividedE, map_smul, map_pow, unop_smul, unop_pow, IsStandardData.antipode, antipodeHom_E,
        ← K_single_neg_one, ← neg_one_smul (PowerSeries k) (_ * E D.a d i), smul_pow, smul_comm,
        invFactorial_smul_K_mul_E_pow h.coe_scaling, smul_smul, ← hc, dividedE, ← smul_neg,
        Finsupp.single_neg]
    have := S.mul_mem (hK ((m : ℤ) • single i (1 : ℤ))) (hs i m (-(2 * (m.choose 2 : ℤ)))
      (⟨_, dividedE_mem_integralForm i m, hE⟩ : _ ∈ S))
    rwa [smul_smul, mul_comm, hc, hone, one_smul, ← mul_assoc, K_mul_K, add_neg_cancel,
      K_zero_eq_one, one_mul] at this
  · change dividedF D.a d i m ∈ S
    set c : PowerSeries k :=
      (-1) ^ m * ((q d i ^ (-2 * (m.choose 2 : ℤ)) : (PowerSeries k)ˣ) : PowerSeries k) with hc
    have hF : (h.antipode (dividedF D.a d i m)).unop =
        c • (dividedF D.a d i m * K D.a d ((m : ℤ) • single i (1 : ℤ))) := by
      rw [dividedF, map_smul, map_pow, unop_smul, unop_pow, IsStandardData.antipode, antipodeHom_F,
        ← K_single_one, ← neg_one_smul (PowerSeries k) (F D.a d i * _), smul_pow, smul_comm,
        invFactorial_smul_F_mul_K_pow h.coe_scaling, smul_smul, ← hc, dividedF]
    have := S.mul_mem (hs i m (-(-2 * (m.choose 2 : ℤ)))
      (⟨_, dividedF_mem_integralForm i m, hF⟩ : _ ∈ S)) (hK (-((m : ℤ) • single i (1 : ℤ))))
    rwa [smul_smul, mul_comm, hc, hone, one_smul, mul_assoc, K_mul_K, add_neg_cancel,
      K_zero_eq_one, mul_one] at this

end Canon.FormalQuantumGroup.IsStandardData

end
