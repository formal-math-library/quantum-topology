import Canon.RingTheory.OreLocalization.Domain
import Mathlib.Algebra.Quaternion

namespace QT.Witnesses.RingTheory.OreLocalization.Domain

open Quaternion

/-- The Lipschitz quaternions `ℍ[ℤ]` form a right Ore domain: for nonzero `a, b`,
`a (ā b) = N(a) b = b N(a) ≠ 0` is a nonzero common right multiple. -/
theorem lipOre : IsRightOreDomain ℍ[ℤ] where
  exists_mul_eq_mul_ne_zero a b ha hb := by
    have hN : ((normSq a : ℤ) : ℍ[ℤ]) ≠ 0 := by
      intro h
      apply normSq_ne_zero.2 ha
      simpa using congrArg QuaternionAlgebra.re h
    refine ⟨star a * b, a * star a, ?_, ?_⟩
    · rw [← mul_assoc, self_mul_star]
      exact Quaternion.coe_commutes _ _
    · rw [← mul_assoc, self_mul_star]
      exact mul_ne_zero hN hb

/-- The Lipschitz quaternion `1 + i`. -/
def onePlusI : ℍ[ℤ] := QuaternionAlgebra.mk 1 1 0 0

/-- The Lipschitz quaternion `j`. -/
def quatJ : ℍ[ℤ] := QuaternionAlgebra.mk 0 0 1 0

/-- Conjugation by `1 + i` on `ℍ[ℤ]`: `a + bi + cj + ek ↦ a + bi - ej + ck`. -/
def sigma (x : ℍ[ℤ]) : ℍ[ℤ] := QuaternionAlgebra.mk x.re x.imI (-x.imK) x.imJ

/-- The inverse of `sigma`: `a + bi + cj + ek ↦ a + bi + ej - ck`. -/
def sigmaInv (x : ℍ[ℤ]) : ℍ[ℤ] := QuaternionAlgebra.mk x.re x.imI x.imK (-x.imJ)

lemma onePlusI_mul (x : ℍ[ℤ]) : onePlusI * x = sigma x * onePlusI := by
  ext <;>
    simp only [re_mul, imI_mul, imJ_mul, imK_mul] <;>
    simp [onePlusI, sigma] <;> ring

lemma mul_onePlusI (x : ℍ[ℤ]) : x * onePlusI = onePlusI * sigmaInv x := by
  ext <;>
    simp only [re_mul, imI_mul, imJ_mul, imK_mul] <;>
    simp [onePlusI, sigmaInv] <;> ring

lemma onePlusI_pow_mul (n : ℕ) (x : ℍ[ℤ]) :
    onePlusI ^ n * x = sigma^[n] x * onePlusI ^ n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, onePlusI_mul, ← mul_assoc, ih, Function.iterate_succ_apply,
      mul_assoc]

lemma mul_onePlusI_pow (n : ℕ) (x : ℍ[ℤ]) :
    x * onePlusI ^ n = onePlusI ^ n * sigmaInv^[n] x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← mul_assoc, mul_onePlusI, mul_assoc, ih, Function.iterate_succ_apply,
      mul_assoc]

lemma onePlusI_ne_zero : onePlusI ≠ 0 := fun h =>
  one_ne_zero (congrArg QuaternionAlgebra.re h : (1 : ℤ) = 0)

/-- `1 + i` is not central in `ℍ[ℤ]`: `(1 + i) j = j + k` but `j (1 + i) = j - k`. -/
theorem onePlusI_mul_j_ne : onePlusI * quatJ ≠ quatJ * onePlusI := fun h => by
  have := congrArg QuaternionAlgebra.imK h
  simp only [Quaternion.imK_mul] at this
  norm_num [onePlusI, quatJ] at this

/-- The powers of the normal, non-central Lipschitz quaternion `1 + i` form an Ore set
(`0 ∉ D` and `dR = Rd` for every `d ∈ D`) in the right Ore domain `ℍ[ℤ]`. -/
theorem lipNormal : (Submonoid.powers onePlusI).IsNormalOreSet where
  zero_notMem h := by
    obtain ⟨n, hn⟩ := Submonoid.mem_powers_iff _ _ |>.1 h
    exact pow_ne_zero n onePlusI_ne_zero hn
  range_mul_left_eq d hd := by
    obtain ⟨n, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.1 hd
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨sigma^[n] x, (onePlusI_pow_mul n x).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨sigmaInv^[n] x, (mul_onePlusI_pow n x).symm⟩

end QT.Witnesses.RingTheory.OreLocalization.Domain
