import Canon.RingTheory.Frobenius.Form
import Canon.QT.Witnesses.RingTheory.Frobenius.Form.HeckeTwo

open Polynomial

theorem heckeTwoQ_mul_inv : heckeTwoQ * LaurentPolynomial.T (-1) = 1 := by
  rw [heckeTwoQ, ← LaurentPolynomial.T_add]
  simp [LaurentPolynomial.T_zero]

noncomputable def heckeTwoTopClassical :
    AdjoinRoot heckeTwoRel →ₗ[LaurentPolynomial ℤ] LaurentPolynomial ℤ :=
  (Polynomial.lcoeff _ 0).comp (AdjoinRoot.modByMonicHom heckeTwoRel_monic)

theorem heckeTwoTopClassical_mk (α β : LaurentPolynomial ℤ) :
    heckeTwoTopClassical (AdjoinRoot.mk heckeTwoRel (C β * X + C α)) = α := by
  have hdeg : (C β * X + C α).degree < heckeTwoRel.degree := by
    rw [Polynomial.degree_eq_natDegree heckeTwoRel_monic.ne_zero, heckeTwoRel_natDegree]
    exact lt_of_le_of_lt Polynomial.degree_linear_le (WithBot.coe_lt_coe.2 (by norm_num))
  rw [heckeTwoTopClassical, LinearMap.comp_apply, AdjoinRoot.modByMonicHom_mk,
    (Polynomial.modByMonic_eq_self_iff heckeTwoRel_monic).2 hdeg]
  simp

noncomputable def heckeTwoClassicalForm :
    FrobeniusForm (LaurentPolynomial ℤ) (AdjoinRoot heckeTwoRel) where
  toLinearMap := heckeTwoTopClassical
  map_mul_smul_one a b := by rw [mul_smul_one, map_smul, smul_eq_mul, mul_comm]
  projective := Module.Projective.of_basis (AdjoinRoot.powerBasis' heckeTwoRel_monic).basis
  finite := (AdjoinRoot.powerBasis' heckeTwoRel_monic).finite
  bijective_frobeniusHat := by
    have hq : LaurentPolynomial.T (-1) * heckeTwoQ = 1 := by
      rw [mul_comm]
      exact heckeTwoQ_mul_inv
    refine ⟨fun x y h => ?_, fun f => ⟨AdjoinRoot.mk heckeTwoRel
      (C (f (AdjoinRoot.root heckeTwoRel) * LaurentPolynomial.T (-1)) * X + C (f 1)), ?_⟩⟩
    · obtain ⟨α, β, hz⟩ := heckeTwo_eq_mk (x - y)
      have h1 := LinearMap.congr_fun h 1
      have h2 := LinearMap.congr_fun h (AdjoinRoot.root heckeTwoRel)
      simp only [LinearMap.frobeniusHat_apply, one_mul] at h1 h2
      have e1 : heckeTwoTopClassical (x - y) = 0 := by rw [map_sub, h1, sub_self]
      have e2 : heckeTwoTopClassical (AdjoinRoot.root heckeTwoRel * (x - y)) = 0 := by
        rw [mul_sub, map_sub, h2, sub_self]
      rw [hz, heckeTwoTopClassical_mk] at e1
      rw [hz, heckeTwo_root_mul, heckeTwoTopClassical_mk] at e2
      have hβ : β = 0 := by
        have h3 := congrArg (· * LaurentPolynomial.T (-1)) e2
        simp only [mul_assoc, heckeTwoQ_mul_inv, mul_one, zero_mul] at h3
        exact h3
      refine sub_eq_zero.1 ?_
      rw [hz, e1, hβ]
      simp
    · refine LinearMap.ext fun y => ?_
      obtain ⟨α, β, rfl⟩ := heckeTwo_eq_mk y
      rw [heckeTwo_mk_eq_smul α β, LinearMap.frobeniusHat_apply, add_mul, smul_mul_assoc,
        smul_mul_assoc, one_mul, map_add, map_smul, map_smul, heckeTwo_root_mul,
        heckeTwoTopClassical_mk, heckeTwoTopClassical_mk, map_add, map_smul, map_smul]
      simp only [smul_eq_mul, mul_assoc, hq, mul_one]
      try ring

theorem heckeTwoClassicalForm_apply_one :
    heckeTwoClassicalForm.toLinearMap (1 : AdjoinRoot heckeTwoRel) = 1 := by
  have h := heckeTwoTopClassical_mk 1 0
  rw [Polynomial.C_0, zero_mul, zero_add, Polynomial.C_1, map_one] at h
  exact h

theorem heckeTwoClassical_isSymm : heckeTwoClassicalForm.IsSymmetric :=
  AlgEquiv.ext fun a => Subtype.ext
    ((heckeTwoClassicalForm.eq_dualEquiv_symm_mulLeftForm_iff a a).2 fun y => by
      rw [mul_comm]).symm
