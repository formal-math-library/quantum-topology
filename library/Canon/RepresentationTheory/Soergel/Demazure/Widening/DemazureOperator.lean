import Canon.RepresentationTheory.Soergel.Demazure
import Mathlib.Data.ZMod.Basic

open Module Polynomial

namespace DemazureOperatorWidening

local notation "𝓡₄" => SymmetricAlgebra (ZMod 4) (Dual (ZMod 4) (ZMod 4))

theorem not_isDomain_zmod_four : ¬ IsDomain (ZMod 4) := by
  intro h
  have h22 : (2 : ZMod 4) * 2 = 0 := by decide
  rcases mul_eq_zero.mp h22 with h2 | h2 <;> exact absurd h2 (by decide)

theorem divXLinear_zmod_four :
    divXLinear (ZMod 4) (X ^ 2 + C 2 * X) = X + C 2 ∧ ¬ IsDomain (ZMod 4) := by
  refine ⟨?_, not_isDomain_zmod_four⟩
  show divX (X ^ 2 + C 2 * X : (ZMod 4)[X]) = _
  rw [divX_add, divX_C_mul, divX_X_pow, if_neg (by decide), pow_one]
  have hX : divX (X : (ZMod 4)[X]) = 1 := by simpa using divX_X_pow (R := ZMod 4) (n := 1)
  rw [hX, mul_one]

theorem adjacentDemazure_zmod_four :
    MvPolynomial.adjacentDemazure (ZMod 4) 1 0 (MvPolynomial.C 2 * MvPolynomial.X 0) =
      MvPolynomial.C 2 ∧ (MvPolynomial.C 2 : MvPolynomial (Fin 2) (ZMod 4)) ≠ 0 ∧
      ¬ IsDomain (ZMod 4) := by
  refine ⟨?_, fun h ↦ absurd (MvPolynomial.C_injective (Fin 2) (ZMod 4) (h.trans
    MvPolynomial.C_0.symm)) (by decide), not_isDomain_zmod_four⟩
  have hX : divX (X : (MvPolynomial (Fin (1 + 1)) (ZMod 4))[X]) = 1 := by
    simpa using divX_X_pow (R := MvPolynomial (Fin (1 + 1)) (ZMod 4)) (n := 1)
  have hX0 : MvPolynomial.adjacentDemazure (ZMod 4) 1 0 (MvPolynomial.X 0) = 1 := by
    simp only [MvPolynomial.adjacentDemazure, LinearMap.coe_comp, Function.comp_apply,
      AlgHom.toLinearMap_apply, LinearMap.coe_restrictScalars, MvPolynomial.aeval_X]
    rw [if_pos (show (0 : Fin (1 + 1)) = Fin.castSucc 0 from rfl),
      if_neg (show (0 : Fin (1 + 1)) ≠ Fin.succ 0 by decide), sub_zero]
    show Polynomial.aeval _ (divX _) = _
    rw [divX_add, divX_C, hX, zero_add, map_one]
  rw [← MvPolynomial.smul_eq_C_mul, map_smul, hX0, MvPolynomial.smul_eq_C_mul, mul_one]

section General
variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h] [Module k h]
  [Module.Free k h] [Module.Finite k h]

local notation "𝓡" => SymmetricAlgebra k (Dual k h)

theorem demazureOperator_ι_apply (P : M.Realization k h) (s : B) (ξ : Dual k h) :
    P.demazureOperator s (SymmetricAlgebra.ι k _ ξ) = algebraMap k 𝓡 (ξ (P.coroot s)) := by
  have h1 : ξ (P.coroot s) • (X : 𝓡[X]) = C (algebraMap k 𝓡 (ξ (P.coroot s))) * X := by
    rw [← smul_eq_C_mul, algebraMap_smul]
  show aeval (-SymmetricAlgebra.ι k _ (P.root s)) (divX (SymmetricAlgebra.lift
    ((IsScalarTower.toAlgHom k 𝓡 𝓡[X]).toLinearMap ∘ₗ SymmetricAlgebra.ι k (Dual k h) +
      (Dual.eval k h (P.coroot s)).smulRight X) (SymmetricAlgebra.ι k _ ξ))) = _
  have hX : divX (X : 𝓡[X]) = 1 := by simpa using divX_X_pow (R := 𝓡) (n := 1)
  rw [SymmetricAlgebra.lift_ι_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.smulRight_apply, Dual.eval_apply, AlgHom.toLinearMap_apply,
    IsScalarTower.coe_toAlgHom', h1, divX_add, divX_C_mul, hX, mul_one,
    Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, divX_C, zero_add,
    aeval_C, Algebra.algebraMap_self, RingHom.id_apply]

end General

def modFourRealization : (CoxeterMatrix.A 1).Realization (ZMod 4) (ZMod 4) where
  coroot _ := 1
  root _ := (2 : ZMod 4) • LinearMap.id
  root_coroot _ := by
    simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one]
  isLiftable i i' := by
    rw [Subsingleton.elim i' i, (CoxeterMatrix.A 1).diagonal i, pow_one]
    ext
    simp only [Module.End.mul_apply, preReflection_apply, LinearMap.smul_apply, LinearMap.id_apply,
      smul_eq_mul, Module.End.one_apply]
    decide
  twoColorQuantum_eq_zero s t hst := absurd (Subsingleton.elim s t) hst

theorem algebraMap_two_ne_zero : algebraMap (ZMod 4) 𝓡₄ 2 ≠ 0 := fun h2 ↦
  absurd ((SymmetricAlgebra.algebraMap_leftInverse (R := ZMod 4)
    (M := Dual (ZMod 4) (ZMod 4))).injective (h2.trans (map_zero _).symm))
    (by decide : (2 : ZMod 4) ≠ 0)

theorem demazureOperator_modFour :
    modFourRealization.demazureOperator 0
        (SymmetricAlgebra.ι (ZMod 4) _ (modFourRealization.root 0)) = algebraMap (ZMod 4) 𝓡₄ 2 ∧
      algebraMap (ZMod 4) 𝓡₄ 2 ≠ 0 :=
  ⟨(demazureOperator_ι_apply _ _ _).trans (congr_arg _ (modFourRealization.root_coroot 0)),
    algebraMap_two_ne_zero⟩

theorem modFourRealization_not_hypotheses :
    ¬ modFourRealization.IsDemazureSurjective ∧
      SymmetricAlgebra.ι (ZMod 4) _ (modFourRealization.root 0) * algebraMap (ZMod 4) 𝓡₄ 2 = 0 ∧
      algebraMap (ZMod 4) 𝓡₄ 2 ≠ 0 ∧ ¬ IsDomain (ZMod 4) := by
  refine ⟨fun hP ↦ ?_, ?_, algebraMap_two_ne_zero, not_isDomain_zmod_four⟩
  · obtain ⟨v, hv⟩ := (hP 0).1 1
    simp only [modFourRealization, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul] at hv
    revert v
    decide
  · have h4 : (2 : ZMod 4) • modFourRealization.root 0 = 0 := by
      ext
      simp only [modFourRealization, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
        LinearMap.zero_apply]
      decide
    rw [← Algebra.commutes, ← Algebra.smul_def, ← map_smul, h4, map_zero]

end DemazureOperatorWidening
