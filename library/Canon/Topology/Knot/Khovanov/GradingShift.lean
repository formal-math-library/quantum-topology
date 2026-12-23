/-
The grading shifts of graded modules over the ring `ℤ[c]`.
-/
import Canon.GradedModule.Shift
import Canon.Topology.Knot.Khovanov.GradedRing

/-!
# The category of graded modules over `ℤ[c]` and its grading shifts

Let `R = ℤ[c]` be the ring of integer polynomials in one variable `c`, graded by `deg c = 2`.
The category `R-mod0` has as objects the `ℤ`-graded `R`-modules and as morphisms the `R`-linear
maps which preserve the grading. For an integer `n`, the automorphism `{n}` of `R-mod0` lowers
degrees by `n`: the component of degree `i` of `N{n}` is the component of degree `i + n` of `N`.

## Main definitions

* `Khovanov.GradedModuleCat`: the category `R-mod0`.
* `Khovanov.gradingShift n`: the automorphism `{n}` of `R-mod0`.
-/

open CategoryTheory

namespace Khovanov

/-- The category `R-mod0` of graded modules over the graded ring `R = ℤ[c]`, `deg c = 2`: its
objects are the `ℤ`-graded `R`-modules and its morphisms are the `R`-linear maps which preserve
the grading. -/
abbrev GradedModuleCat : Type 1 :=
  GradedModuleCatB GroundRing.grading

/-- The automorphism `{n}` of the category `R-mod0` of graded modules over `R = ℤ[c]` which
lowers degrees by the integer `n`: for a graded `R`-module `N`, the module `N{n}` is `N` with the
grading for which the component of degree `i` of `N{n}` is the component of degree `i + n` of
`N`, and a morphism is sent to the same linear map. Its inverse is `{-n}`.

See more: standard textbooks
Convention: the automorphism is given as an equivalence of categories with functor `{n}` and inverse `{-n}`; in terms of the shift `M⟦a⟧` of `GradedModuleCatB`, which raises degrees by `a`, the module `N{n}` is `N⟦-n⟧`. -/
noncomputable def gradingShift (n : ℤ) : GradedModuleCat ≌ GradedModuleCat :=
  shiftEquiv' GradedModuleCat (-n) n (neg_add_cancel n)

end Khovanov
