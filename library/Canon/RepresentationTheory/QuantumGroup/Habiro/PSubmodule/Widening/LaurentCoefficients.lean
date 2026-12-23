import Canon.RepresentationTheory.QuantumGroup.Habiro.PSubmodule
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Algebra.Field.ZMod

namespace PSubmoduleWidening.LaurentCoefficients

open Polynomial QuantumSl2

/-- `5` is prime, so that `ZMod 5` is a field. -/
local instance fact_prime_five : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- The instance: over `ZMod 5` with `v = 2`, `ℤ[q, q⁻¹]` is the whole field, since every
element of `ZMod 5` is the image of an integer. -/
theorem qLaurentSubalgebra_zmod_five_eq_top :
    qLaurentSubalgebra (Units.mk0 (2 : ZMod 5) (by decide)) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  rw [← ZMod.intCast_zmod_cast x]
  exact intCast_mem _ _

/-- The instance, for `P`: over `ZMod 5` with `v = 2`, every constant `c` lies in `P`, as the
multiple `c · P̃_0'` of the generator `P̃_0' = 1`. -/
theorem C_mem_pSubmodule_zmod_five (c : ZMod 5) :
    C c ∈ pSubmodule (Units.mk0 (2 : ZMod 5) (by decide)) := by
  have hc : c ∈ qLaurentSubalgebra (Units.mk0 (2 : ZMod 5) (by decide)) := by
    rw [qLaurentSubalgebra_zmod_five_eq_top]
    trivial
  have h0 : habiroPTilde (Units.mk0 (2 : ZMod 5) (by decide)) 0 = 1 := by
    simp [habiroPTilde, habiroPPrime, habiroP, balancedFallingProd]
  have hm := Submodule.smul_mem (pSubmodule (Units.mk0 (2 : ZMod 5) (by decide)))
    (⟨c, hc⟩ : qLaurentSubalgebra (Units.mk0 (2 : ZMod 5) (by decide)))
    (Submodule.subset_span ⟨0, rfl⟩ : habiroPTilde (Units.mk0 (2 : ZMod 5) (by decide)) 0 ∈
      pSubmodule (Units.mk0 (2 : ZMod 5) (by decide)))
  rw [h0] at hm
  convert hm using 1
  simp [Subalgebra.smul_def, Polynomial.smul_eq_C_mul]

/-- The source's assumption, as we formalise it, fails in Lean over `ZMod 5` with `v = 2`: the characteristic is not `0`,
and `q = v² = 4` is algebraic over `ℤ` (a root of `T - 4`), so `ℤ[q, q⁻¹]` is not the Laurent
polynomial ring in `q`. -/
theorem not_regime_zmod_five :
    ringChar (ZMod 5) ≠ 0 ∧
      ¬ Transcendental ℤ (((Units.mk0 (2 : ZMod 5) (by decide) : (ZMod 5)ˣ) : ZMod 5) ^ 2) := by
  refine ⟨by rw [ZMod.ringChar_zmod_n]; norm_num, fun h => ?_⟩
  have he : ((Units.mk0 (2 : ZMod 5) (by decide) : (ZMod 5)ˣ) : ZMod 5) ^ 2 =
      algebraMap ℤ (ZMod 5) 4 := by
    simp only [algebraMap_int_eq, eq_intCast]
    decide
  rw [he] at h
  exact h (isAlgebraic_algebraMap 4)

end PSubmoduleWidening.LaurentCoefficients
