import Canon.RepresentationTheory.Soergel.PolynomialRing
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace PolynomialRing.Widening.NonFreeModule

open SymmetricAlgebra

/-- The generator `ι 1` of `S(ZMod 2)` over `ℤ` lies in degree two of `doubledIntGrading`.
See more: Elias–Williamson, *Soergel calculus*, p. 21, prose (end of §3.1).
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
theorem ι_one_mem_doubledIntGrading_two :
    ι ℤ (ZMod 2) 1 ∈ doubledIntGrading ℤ (ZMod 2) 2 :=
  Submodule.mem_iSup_of_mem 1 <| Submodule.mem_iSup_of_mem (by norm_num) <| by
    rw [pow_one]
    exact LinearMap.mem_range_self _ _

/-- The `GradedAlgebra` decomposition of `S(ZMod 2)` over `ℤ` puts `ι 1` in degree two alone.
See more: Elias–Williamson, *Soergel calculus*, p. 21, prose (end of §3.1).
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
theorem decompose_ι_one :
    DirectSum.decompose (doubledIntGrading ℤ (ZMod 2)) (ι ℤ (ZMod 2) 1) =
      DirectSum.of (fun i => doubledIntGrading ℤ (ZMod 2) i) 2
        ⟨ι ℤ (ZMod 2) 1, ι_one_mem_doubledIntGrading_two⟩ :=
  DirectSum.decompose_of_mem _ ι_one_mem_doubledIntGrading_two

/-- The generator `ι 1` of `S(ZMod 2)` over `ℤ` is not zero: the algebra map to `(ZMod 2)[X]`
sending `m` to `m X` takes it to `X`. So degree two of the grading is not the zero piece.
See more: Elias–Williamson, *Soergel calculus*, p. 21, prose (end of §3.1).
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
theorem ι_one_ne_zero : ι ℤ (ZMod 2) 1 ≠ 0 := by
  intro h
  let f : ZMod 2 →ₗ[ℤ] Polynomial (ZMod 2) :=
    (Polynomial.monomial 1 : ZMod 2 →ₗ[ZMod 2] Polynomial (ZMod 2)).toAddMonoidHom.toIntLinearMap
  have h' := congrArg (SymmetricAlgebra.lift f) h
  rw [lift_ι_apply, map_zero] at h'
  exact Polynomial.X_ne_zero (R := ZMod 2) h'

/-- `ZMod 2` is not a free `ℤ`-module: `2 • 1 = 0` while neither `2` nor `1` is zero.
See more: Elias–Williamson, *Soergel calculus*, p. 18, Definition 3.1 (a realization is a free,
finite rank `k`-module `𝔥`).
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
theorem not_free : ¬ Module.Free ℤ (ZMod 2) := by
  intro hF
  have h2 : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
  rcases smul_eq_zero.1 h2 with h | h
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- The source's standing assumption fails of `ZMod 2`: it is linearly equivalent to the dual
`𝔥^*` of no free, finite rank `ℤ`-module `𝔥`, since such a dual is free.
See more: Elias–Williamson, *Soergel calculus*, p. 18, Definition 3.1, and p. 21, prose (end of
§3.1).
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
theorem isEmpty_linearEquiv_dual (h : Type*) [AddCommGroup h] [Module ℤ h] [Module.Free ℤ h]
    [Module.Finite ℤ h] : IsEmpty (ZMod 2 ≃ₗ[ℤ] Module.Dual ℤ h) :=
  ⟨fun e => not_free (Module.Free.of_equiv e.symm)⟩

/-- The printed case: for `𝔥 = ℤ²`, free of finite rank, the dual `𝔥^*` is a free `ℤ`-module.
See more: Elias–Williamson, *Soergel calculus*, p. 18, Definition 3.1, and p. 21, prose (end of
§3.1).
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
theorem free_dual_int_two : Module.Free ℤ (Module.Dual ℤ (Fin 2 → ℤ)) :=
  inferInstance

/-- Outside the print the graded ring is no domain: `2 * ι 1 = 0` in `S(ZMod 2)` over `ℤ`,
while `2 ≠ 0` and `ι 1 ≠ 0` there.
See more: Elias–Williamson, *Soergel calculus*, p. 21, prose (end of §3.1).
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
theorem two_mul_ι_one :
    (2 : SymmetricAlgebra ℤ (ZMod 2)) * ι ℤ (ZMod 2) 1 = 0 ∧
      (2 : SymmetricAlgebra ℤ (ZMod 2)) ≠ 0 ∧ ι ℤ (ZMod 2) 1 ≠ 0 := by
  refine ⟨?_, ?_, ι_one_ne_zero⟩
  · have h2 : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
    rw [← map_ofNat (algebraMap ℤ (SymmetricAlgebra ℤ (ZMod 2))) 2, ← Algebra.smul_def,
      ← map_smul, h2, map_zero]
  · rw [← map_ofNat (algebraMap ℤ (SymmetricAlgebra ℤ (ZMod 2))) 2, Ne,
      algebraMap_eq_zero_iff]
    norm_num

end PolynomialRing.Widening.NonFreeModule
