import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Systems of local coefficients

A system of local coefficients on a space `X`, or local system on `X`, attaches to each point of
`X` a module, and to each homotopy class of paths an isomorphism between the modules at its two
ends, so that the composite of two paths acts by the composite isomorphism.  In other words it is
a functor from the fundamental groupoid of `X` to the modules over a commutative ring.

## Main definitions

* `Published2.LocalCoefficients.LocalSystem R X`: the systems of local coefficients on `X` with
  values in `R`-modules.
* `Published2.LocalCoefficients.pullback f L`: the pullback of a system along a continuous map.
* `Published2.LocalCoefficients.constant X A`: the constant system with fibre `A`.
* `Published2.LocalCoefficients.dual L`: the dual system.
* `Published2.LocalCoefficients.ofUnits χ`: the system of rank one given by units of `R`.
-/

universe u u' v w

open CategoryTheory

noncomputable section

namespace Published2.LocalCoefficients

/-- A **system of local coefficients** on a space `X`, also called a local system on `X`, with
values in the modules over a commutative ring `R`: a functor `L` from the fundamental groupoid of
`X` to `R`-modules.  The fibre over a point `x` is the module `L.obj ⟨x⟩`, and a homotopy class `γ`
of paths from `x` to `y` gives the isomorphism `L.map γ` from the fibre over `x` to the fibre over
`y`.

See more: lurie-classification-tft-cobordism-hypothesis p.80
Convention: modules over a commutative ring `R`; the abelian groups of the source are the case `R = ℤ`. -/
abbrev LocalSystem (R : Type v) [CommRing R] (X : Type u) [TopologicalSpace X] :=
  FundamentalGroupoid X ⥤ ModuleCat.{w} R

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X]

/-- The **pullback** `f*L` of a system of local coefficients `L` on `Y` along a continuous map
`f : X → Y`: its fibre over `x` is the fibre of `L` over `f x`, and a path of `X` acts in the way
its image under `f` does.

See more: lurie-classification-tft-cobordism-hypothesis p.80 -/
def pullback {Y : Type u'} [TopologicalSpace Y] (f : C(X, Y)) (L : LocalSystem.{u', v, w} R Y) :
    LocalSystem.{u, v, w} R X :=
  FundamentalGroupoid.map f ⋙ L

variable (X) in
/-- The **constant system** of local coefficients on `X` with value the `R`-module `A`: every
fibre is `A`, and every path acts by the identity.

See more: standard textbooks
Convention: systems of modules over a commutative ring `R`, as functors on the fundamental groupoid; the source has local systems with values in any ∞-category. -/
def constant (A : ModuleCat.{w} R) : LocalSystem.{u, v, w} R X :=
  (Functor.const (FundamentalGroupoid X)).obj A

/-- The **dual** of a system of local coefficients `L`: its fibre over `x` is the module of linear
forms on the fibre of `L` over `x`, and a path `γ` carries a linear form `φ` to `φ ∘ L(γ)⁻¹`.

See more: standard textbooks
Convention: any system over any commutative ring; the source has free abelian groups of finite rank. -/
def dual (L : LocalSystem.{u, v, w} R X) : LocalSystem.{u, v, max v w} R X where
  obj x := ModuleCat.of R (Module.Dual R (L.obj x))
  map γ := ModuleCat.ofHom (L.map (Groupoid.inv γ)).hom.dualMap
  map_id x := by
    rw [Groupoid.inv_eq_inv, IsIso.inv_id, L.map_id]
    rfl
  map_comp γ δ := by
    rw [Groupoid.inv_eq_inv, IsIso.inv_comp, L.map_comp, ← Groupoid.inv_eq_inv,
      ← Groupoid.inv_eq_inv]
    rfl

/-- The **system of rank one** given by units of `R`: a functor `χ` from the fundamental groupoid
of `X` to the group of units of `R` attaches a unit to each homotopy class of paths,
multiplicatively.  Every fibre of the system is `R`, and a path `γ` acts by the multiplication by
the unit `χ γ`.

See more: ben-zvi-sakellaridis-venkatesh-relative p.270
Convention: the source's character of the fundamental group is replaced by a functor from the fundamental groupoid to the group of units, so that no base point is chosen. -/
def ofUnits (χ : FundamentalGroupoid X ⥤ SingleObj Rˣ) : LocalSystem.{u, v, v} R X where
  obj _ := ModuleCat.of R R
  map γ := ModuleCat.ofHom (Units.val (χ.map γ) • LinearMap.id)
  map_id x := by
    rw [χ.map_id, SingleObj.id_as_one, Units.val_one, one_smul]
    rfl
  map_comp γ δ := by
    rw [χ.map_comp, SingleObj.comp_as_mul, Units.val_mul, mul_smul]
    rfl

end Published2.LocalCoefficients
