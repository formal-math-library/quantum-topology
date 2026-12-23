import Canon.RepresentationTheory.FiniteGroup.PermutationModule
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.TensorProduct.Tower

noncomputable section

open Polynomial TensorProduct

/-- `K` as an `ℝ[X]`-module with `X` acting as multiplication by `c`. -/
def EvalModule (K : Type) [Field K] [Algebra ℝ K] (_c : K) : Type := K

namespace EvalModule

variable (K : Type) [Field K] [Algebra ℝ K] (c : K)

instance : AddCommGroup (EvalModule K c) := inferInstanceAs (AddCommGroup K)
instance : Module K (EvalModule K c) := inferInstanceAs (Module K K)
instance : Module ℝ (EvalModule K c) := inferInstanceAs (Module ℝ K)
instance : IsScalarTower ℝ K (EvalModule K c) := inferInstanceAs (IsScalarTower ℝ K K)
instance : Module ℝ[X] (EvalModule K c) := Module.compHom K (aeval c).toRingHom

instance : IsScalarTower ℝ ℝ[X] (EvalModule K c) where
  smul_assoc r p v :=
    (fun w : K => show aeval c (r • p) * w = r • (aeval c p * w) by
      rw [map_smul, smul_mul_assoc]) v

instance : SMulCommClass K ℝ[X] (EvalModule K c) where
  smul_comm k p v :=
    (fun w : K => show k * (aeval c p * w) = aeval c p * (k * w) from mul_left_comm _ _ _) v

end EvalModule

/-- `ℂ ⊗_ℝ ℝ ≅ ℂ`, between the test modules `ℂ ⊗_ℝ EvalModule ℝ c` and
`EvalModule ℂ c`. -/
def ridEval (c : ℝ) : ℂ ⊗[ℝ] EvalModule ℝ c ≃ₗ[ℂ] EvalModule ℂ (algebraMap ℝ ℂ c) :=
  TensorProduct.AlgebraTensorModule.rid ℝ ℂ ℂ

/-- Agreement: `ℂ` with `X` acting by a REAL scalar `c` can be written in `ℝ`: it is
`ℂ ⊗_ℝ U` for the `ℝ[X]`-module `U = ℝ` with `X` acting as `c`.
Catalogue: rt-def-module-can-written-subring. -/
theorem Module.isDefinedOver_evalModule_real (c : ℝ) :
    Module.IsDefinedOver ℝ ℂ ℝ[X] (EvalModule ℂ (algebraMap ℝ ℂ c)) := by
  refine ⟨EvalModule ℝ c, inferInstance, inferInstance, inferInstance, inferInstance,
    ridEval c, ?_⟩
  intro a x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, smul_zero]
  | tmul z u =>
    change (aeval c a * (show ℝ from u)) • z =
      aeval (algebraMap ℝ ℂ c) a * ((show ℝ from u) • z)
    rw [aeval_algebraMap_apply_eq_algebraMap_eval, ← coe_aeval_eq_eval, Algebra.smul_def,
      Algebra.smul_def, map_mul, mul_assoc]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, smul_add]

/-- Non-instance: `ℂ` with `X` acting as `i` can NOT be written in `ℝ`: in any `ℂ ⊗_ℝ U ≅ ℂ`,
`U` is a line, so `X` acts on it, hence on `ℂ`, by a real scalar.
Catalogue: rt-def-module-can-written-subring. -/
theorem Module.not_isDefinedOver_evalModule_I :
    ¬ Module.IsDefinedOver ℝ ℂ ℝ[X] (EvalModule ℂ Complex.I) := by
  rintro ⟨U, _, _, _, _, e, he⟩
  have h1 : Module.finrank ℝ U = 1 := by
    have hb := Module.finrank_baseChange (R := ℂ) (S := ℝ) (M' := U)
    rw [e.finrank_eq] at hb
    rw [← hb]
    exact Module.finrank_self ℂ
  obtain ⟨v, -, hspan⟩ := (finrank_eq_one_iff' (K := ℝ) (V := U)).1 h1
  obtain ⟨c, hc⟩ := hspan ((X : ℝ[X]) • v)
  have hX : ∀ w : U, (X : ℝ[X]) • w = c • w := by
    intro w
    obtain ⟨d, rfl⟩ := hspan w
    rw [smul_comm (X : ℝ[X]) d v, ← hc, smul_comm d c v]
  have hT : ∀ y : ℂ ⊗[ℝ] U, LinearMap.lTensor ℂ (Algebra.lsmul ℝ ℝ U (X : ℝ[X])) y = c • y := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero, smul_zero]
    | tmul z w => rw [LinearMap.lTensor_tmul, Algebra.lsmul_apply, hX, TensorProduct.tmul_smul]
    | add y y' hy hy' => rw [map_add, hy, hy', smul_add]
  have key := he X (e.symm (show EvalModule ℂ Complex.I from (1 : ℂ)))
  rw [hT, ← algebraMap_smul ℂ c, LinearEquiv.map_smul, e.apply_symm_apply] at key
  change algebraMap ℝ ℂ c * (1 : ℂ) = aeval Complex.I (X : ℝ[X]) * (1 : ℂ) at key
  rw [aeval_X, mul_one, mul_one] at key
  have him := congrArg Complex.im key
  simp only [Complex.coe_algebraMap, Complex.ofReal_im, Complex.I_im, zero_ne_one] at him

/-- Degenerate: the zero module `PUnit` is defined over `R`, for any ring map `R → R'` and any
`R`-algebra `A` (`U = 0`, and `R' ⊗_R 0 = 0`).
Catalogue: rt-def-module-can-written-subring. -/
theorem Module.isDefinedOver_punit (R R' A : Type) [CommRing R] [CommRing R'] [Algebra R R']
    [Ring A] [Algebra R A] : Module.IsDefinedOver R R' A PUnit := by
  have : Subsingleton (R' ⊗[R] PUnit) := by
    refine ⟨fun x y => ?_⟩
    have h : ∀ z : R' ⊗[R] PUnit, z = 0 := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => rfl
      | tmul r u => rw [Subsingleton.elim u 0, tmul_zero]
      | add x y hx hy => rw [hx, hy, add_zero]
    rw [h x, h y]
  exact ⟨PUnit, inferInstance, inferInstance, inferInstance, inferInstance,
    LinearEquiv.ofSubsingleton _ _, fun _ _ => Subsingleton.elim _ _⟩

/-- `ℤ[1/2]` is a quasifinite domain over `ℤ` (`R' = ℤ`, `f = 2`).
Catalogue: rt-def-quasifinite-domain-commutative-ring. -/
theorem Algebra.isQuasifiniteDomain_localizationAway_two :
    Algebra.IsQuasifiniteDomain ℤ (Localization.Away (2 : ℤ)) :=
  ⟨ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _), fun _ _ h => h, inferInstance, 2,
    two_ne_zero, Localization.isLocalization⟩

/-- Degenerate: the zero ring is not a quasifinite domain over `ℤ` (although it is the
localization `ℤ[1/0]` of the finite domain `ℤ`).
Catalogue: rt-def-quasifinite-domain-commutative-ring. -/
theorem Algebra.not_isQuasifiniteDomain_zmod_one : ¬ Algebra.IsQuasifiniteDomain ℤ (ZMod 1) := by
  rintro ⟨R', _, _, _, _, _, -, -, f, hf, _⟩
  have hinj := IsLocalization.injective (M := Submonoid.powers f) (ZMod 1)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
  exact zero_ne_one (hinj (Subsingleton.elim _ _))

/-- Non-instance: `𝔽₂` is not a quasifinite domain over `ℤ` (although it is a finite domain over
`ℤ`, and its own localization at `1`): `ℤ` does not embed in it.
Catalogue: rt-def-quasifinite-domain-commutative-ring. -/
theorem Algebra.not_isQuasifiniteDomain_zmod_two : ¬ Algebra.IsQuasifiniteDomain ℤ (ZMod 2) := by
  rintro ⟨R', _, _, _, _, _, hR, -, f, hf, _⟩
  have hinj := IsLocalization.injective (M := Submonoid.powers f) (ZMod 2)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
  have hZ : Function.Injective (algebraMap ℤ (ZMod 2)) := by
    rw [IsScalarTower.algebraMap_eq ℤ R' (ZMod 2)]
    exact hinj.comp hR
  have h20 : algebraMap ℤ (ZMod 2) 2 = algebraMap ℤ (ZMod 2) 0 := by
    rw [map_zero, map_ofNat]
    decide
  exact absurd (hZ h20) (by decide)

end
