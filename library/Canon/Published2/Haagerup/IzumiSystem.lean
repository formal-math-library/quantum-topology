/-
The Izumi system of the Haagerup subfactor.
-/
import Canon.Published2.Haagerup.CuntzEndomorphism
import Canon.Published2.Izumi.System

/-!
# The Izumi system of the Haagerup subfactor

## Main definition

* `Published2.Haagerup.izumiSystem`: the Cuntz algebra `O_4` with Izumi's endomorphism and the
  action of the group of order three.
-/

noncomputable section

namespace Published2.Haagerup

/-- Izumi's system for the **Haagerup subfactor**: the Cuntz algebra `O_4` with its generators `s`
and `t g`, for `g` in the group of order three, the endomorphism `ρ` and the action `α`.

Original citation: Izumi, The structure of sectors associated with Longo-Rehren inclusions II.
See more: Izumi, The classification of 3^n subfactors and related fusion categories, arXiv:1609.07604,
Section 4, Theorem 4.1 (after Izumi, 2001) -/
def izumiSystem : IzumiSystem (ZMod 3) (CuntzAlgebra (Option (ZMod 3))) where
  s := CuntzAlgebra.gen none
  t g := CuntzAlgebra.gen (some g)
  isCuntzFamily := by
    convert CuntzAlgebra.isCuntzFamily_gen (ι := Option (ZMod 3)) with i
    cases i <;> rfl
  rho := rho
  alpha := alpha
  alpha_zero x := DFunLike.congr_fun Izumi.action_zero x
  alpha_add g h x := DFunLike.congr_fun (Izumi.action_add g h) x
  alpha_s g := Izumi.action_gen g none
  alpha_t g h := Izumi.action_gen g (some h)
  alpha_rho g x := DFunLike.congr_fun (Izumi.action_endo isSolution_structureConstant g) x
  rho_rho x := by
    have h := DFunLike.congr_fun (Izumi.endo_endo isSolution_structureConstant (by decide)) x
    rw [IsCuntzFamily.sumHom_apply, Fintype.sum_option] at h
    exact h
  rho_s := Izumi.endo_gen isSolution_structureConstant none

end Published2.Haagerup
