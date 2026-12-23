import Canon.RingTheory.Flat.Prufer
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PrincipalIdealDomain

namespace PruferSanity

/-- Every ideal of the zero ring is a flat module (it is free, being the zero module). -/
theorem flat_ideal_punit (I : Ideal PUnit.{1}) : Module.Flat PUnit.{1} I :=
  haveI : Module.Free PUnit.{1} I := Module.Free.of_subsingleton' PUnit.{1} I
  Module.Flat.of_free

/-- Agreement and examples of `ht-def-flat-module` on Mathlib's `Module.Flat`: `ℚ` is a flat
`ℤ`-module (a localisation of `ℤ`), while `ℤ/2` is not (over a PID flat modules are
torsion-free, and `2` kills `ℤ/2`). -/
theorem flat_int_rat_and_not_flat_zmod_two :
    Module.Flat ℤ ℚ ∧ ¬ Module.Flat ℤ (ZMod 2) := by
  refine ⟨IsLocalization.flat ℚ (nonZeroDivisors ℤ), fun h => ?_⟩
  have h2 : IsSMulRegular (ZMod 2) (2 : ℤ) :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero (by norm_num))
  have h1 : (1 : ZMod 2) = 0 := h2 (by
    show (2 : ℤ) • (1 : ZMod 2) = (2 : ℤ) • (0 : ZMod 2)
    rw [smul_zero, zsmul_eq_mul, mul_one, Int.cast_ofNat]
    decide)
  exact absurd h1 (by decide)

/-- Every principal ideal domain is a Prüfer ring (its ideals
are torsion-free, and over a Bézout domain torsion-free modules are flat). -/
theorem isPruferDomain_of_isPrincipalIdealRing (R : Type*) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] : IsPruferDomain R where
  toIsDomain := inferInstance
  flat_ideal I := by
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout,
      ← Submodule.isTorsionFree_iff_torsion_eq_bot]
    infer_instance

/-- Test of `ht-def-pr-fer-ring` at a concrete ring: `ℤ` is a Prüfer ring. -/
theorem isPruferDomain_int : IsPruferDomain ℤ :=
  isPruferDomain_of_isPrincipalIdealRing ℤ

/-- Degenerate case of `ht-def-pr-fer-ring`: every ideal of the zero ring is flat, yet the zero
ring is not a Prüfer ring, because the definition requires an integral domain. -/
theorem not_isPruferDomain_punit :
    (∀ I : Ideal PUnit.{1}, Module.Flat PUnit.{1} I) ∧ ¬ IsPruferDomain PUnit.{1} := by
  refine ⟨flat_ideal_punit, fun h => ?_⟩
  exact not_nontrivial PUnit.{1} h.toIsDomain.toNontrivial

end PruferSanity

