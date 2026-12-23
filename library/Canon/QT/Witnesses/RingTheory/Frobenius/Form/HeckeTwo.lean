import Canon.RingTheory.Frobenius.Form
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree

open Polynomial

noncomputable def heckeTwoQ : LaurentPolynomial ℤ := LaurentPolynomial.T 1

noncomputable def heckeTwoRel : (LaurentPolynomial ℤ)[X] :=
  X ^ 2 - C (heckeTwoQ - 1) * X - C heckeTwoQ

theorem heckeTwoRel_natDegree : heckeTwoRel.natDegree = 2 := by
  unfold heckeTwoRel
  compute_degree!

theorem heckeTwoRel_monic : heckeTwoRel.Monic := by
  unfold heckeTwoRel
  monicity!

noncomputable def heckeTwoTop :
    AdjoinRoot heckeTwoRel →ₗ[LaurentPolynomial ℤ] LaurentPolynomial ℤ :=
  (Polynomial.lcoeff _ 1).comp (AdjoinRoot.modByMonicHom heckeTwoRel_monic)

theorem heckeTwoTop_mk (α β : LaurentPolynomial ℤ) :
    heckeTwoTop (AdjoinRoot.mk heckeTwoRel (C β * X + C α)) = β := by
  have hdeg : (C β * X + C α).degree < heckeTwoRel.degree := by
    rw [Polynomial.degree_eq_natDegree heckeTwoRel_monic.ne_zero, heckeTwoRel_natDegree]
    exact lt_of_le_of_lt Polynomial.degree_linear_le (WithBot.coe_lt_coe.2 (by norm_num))
  rw [heckeTwoTop, LinearMap.comp_apply, AdjoinRoot.modByMonicHom_mk,
    (Polynomial.modByMonic_eq_self_iff heckeTwoRel_monic).2 hdeg]
  simp

theorem heckeTwo_eq_mk (x : AdjoinRoot heckeTwoRel) :
    ∃ α β : LaurentPolynomial ℤ, x = AdjoinRoot.mk heckeTwoRel (C β * X + C α) := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  have hne : heckeTwoRel ≠ 1 := fun h => by
    have := congrArg Polynomial.natDegree h
    rw [heckeTwoRel_natDegree, Polynomial.natDegree_one] at this
    exact absurd this (by norm_num)
  have hd : (p %ₘ heckeTwoRel).natDegree ≤ 1 := by
    have := Polynomial.natDegree_modByMonic_lt p heckeTwoRel_monic hne
    rw [heckeTwoRel_natDegree] at this
    omega
  refine ⟨(p %ₘ heckeTwoRel).coeff 0, (p %ₘ heckeTwoRel).coeff 1, ?_⟩
  rw [← Polynomial.eq_X_add_C_of_natDegree_le_one hd, AdjoinRoot.mk_eq_mk,
    Polynomial.modByMonic_eq_sub_mul_div, sub_sub_cancel]
  exact dvd_mul_right _ _

theorem heckeTwo_root_mul (α β : LaurentPolynomial ℤ) :
    AdjoinRoot.root heckeTwoRel * AdjoinRoot.mk heckeTwoRel (C β * X + C α) =
      AdjoinRoot.mk heckeTwoRel (C (β * (heckeTwoQ - 1) + α) * X + C (β * heckeTwoQ)) := by
  rw [← AdjoinRoot.mk_X, ← map_mul, AdjoinRoot.mk_eq_mk]
  refine ⟨C β, ?_⟩
  simp only [heckeTwoRel, Polynomial.C_add, Polynomial.C_mul, Polynomial.C_sub, Polynomial.C_1]
  ring

theorem heckeTwo_mk_eq_smul (α β : LaurentPolynomial ℤ) :
    AdjoinRoot.mk heckeTwoRel (C β * X + C α) =
      β • AdjoinRoot.root heckeTwoRel + α • (1 : AdjoinRoot heckeTwoRel) := by
  rw [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X, Algebra.smul_def,
    Algebra.smul_def, mul_one, AdjoinRoot.algebraMap_eq]

noncomputable def heckeTwoFrobeniusForm :
    FrobeniusForm (LaurentPolynomial ℤ) (AdjoinRoot heckeTwoRel) where
  toLinearMap := heckeTwoTop
  map_mul_smul_one a b := by rw [mul_smul_one, map_smul, smul_eq_mul, mul_comm]
  projective := Module.Projective.of_basis (AdjoinRoot.powerBasis' heckeTwoRel_monic).basis
  finite := (AdjoinRoot.powerBasis' heckeTwoRel_monic).finite
  bijective_frobeniusHat := by
    refine ⟨fun x y h => ?_, fun f => ⟨AdjoinRoot.mk heckeTwoRel
      (C (f 1) * X + C (f (AdjoinRoot.root heckeTwoRel) - f 1 * (heckeTwoQ - 1))), ?_⟩⟩
    · obtain ⟨α, β, hz⟩ := heckeTwo_eq_mk (x - y)
      have h1 := LinearMap.congr_fun h 1
      have h2 := LinearMap.congr_fun h (AdjoinRoot.root heckeTwoRel)
      simp only [LinearMap.frobeniusHat_apply, one_mul] at h1 h2
      have e1 : heckeTwoTop (x - y) = 0 := by rw [map_sub, h1, sub_self]
      have e2 : heckeTwoTop (AdjoinRoot.root heckeTwoRel * (x - y)) = 0 := by
        rw [mul_sub, map_sub, h2, sub_self]
      rw [hz, heckeTwoTop_mk] at e1
      rw [hz, heckeTwo_root_mul, heckeTwoTop_mk, e1, zero_mul, zero_add] at e2
      refine sub_eq_zero.1 ?_
      rw [hz, e1, e2]
      simp
    · refine LinearMap.ext fun y => ?_
      obtain ⟨α, β, rfl⟩ := heckeTwo_eq_mk y
      rw [heckeTwo_mk_eq_smul α β, LinearMap.frobeniusHat_apply, add_mul, smul_mul_assoc,
        smul_mul_assoc, one_mul, map_add, map_smul, map_smul, heckeTwo_root_mul, heckeTwoTop_mk,
        heckeTwoTop_mk, map_add, map_smul, map_smul]
      simp only [smul_eq_mul]
      ring

theorem heckeTwoFrobeniusForm_apply_root :
    heckeTwoFrobeniusForm.toLinearMap (AdjoinRoot.root heckeTwoRel) = 1 := by
  have h := heckeTwoTop_mk 0 1
  rw [Polynomial.C_1, one_mul, Polynomial.C_0, add_zero, AdjoinRoot.mk_X] at h
  exact h

theorem heckeTwoFrobeniusForm_nakayama_root :
    (heckeTwoFrobeniusForm.nakayama ⟨AdjoinRoot.root heckeTwoRel,
      Subring.mem_centralizer_iff.2 fun g _ => mul_comm g _⟩ : AdjoinRoot heckeTwoRel) =
      AdjoinRoot.root heckeTwoRel :=
  ((heckeTwoFrobeniusForm.eq_dualEquiv_symm_mulLeftForm_iff ⟨AdjoinRoot.root heckeTwoRel,
      Subring.mem_centralizer_iff.2 fun g _ => mul_comm g _⟩ (AdjoinRoot.root heckeTwoRel)).2
    fun y => by
      change heckeTwoTop (y * AdjoinRoot.root heckeTwoRel) =
        heckeTwoTop (AdjoinRoot.root heckeTwoRel * y)
      rw [mul_comm]).symm
