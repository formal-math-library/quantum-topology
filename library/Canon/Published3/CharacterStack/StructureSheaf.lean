/-
The structure sheaf of a stack given by its category of points, and its quasi-coherent modules.
-/
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Presheaf
import Mathlib.CategoryTheory.FiberedCategory.BasedCategory

/-!
# The structure sheaf of a stack and quasi-coherent modules over it

A stack over a commutative ring `k` is used through its category of points `𝒳`, a category over
the category of commutative `k`-algebras.  A point `x` over the algebra `A` is a map from
`Spec A` to the stack, so the opposite of `𝒳` is the category of affine schemes over the stack.

## Main definitions

* `Published3.structureSheaf 𝒳`: the sheaf of rings on this category that sends a map from
  `Spec A` to `A`.
* `Published3.IsQuasicoherent`: the modules over the structure sheaf that are cartesian.
-/

open CategoryTheory Opposite

universe u v w

namespace Published3

variable {k : Type u} [CommRing k]

/-- The **structure sheaf** of a stack over `k` with the category of points `𝒳`: the sheaf of
rings on the category of affine schemes over the stack, the opposite of `𝒳`, that sends a point
with values in an algebra `A`, which is a map from `Spec A` to the stack, to the ring `A`, and an
arrow of points to the algebra map under it.

See more: goerss-quasi-coherent-sheaves p.44 Definition 2.35
Convention: the functor is given on affine schemes over the stack; `𝒳` may be any category over the commutative `k`-algebras. -/
def structureSheaf (𝒳 : BasedCategory.{v, w} (CommAlgCat.{u} k)) : (𝒳.objᵒᵖ)ᵒᵖ ⥤ RingCat.{u} :=
  unopUnop 𝒳.obj ⋙ 𝒳.p ⋙ forget₂ (CommAlgCat.{u} k) CommRingCat.{u} ⋙
    forget₂ CommRingCat.{u} RingCat.{u}

/-- A module `F` over the structure sheaf of a stack is **quasi-coherent** if it is cartesian: for
every arrow from a point `x` with values in `A` to a point `y` with values in `B`, the restriction
map `F(x) → F(y)` induces an isomorphism from the extension of scalars `B ⊗ F(x)` over `A` to
`F(y)`.

See more: goerss-quasi-coherent-sheaves p.45 Definition 2.36
Convention: `F` is a presheaf of modules on the affine schemes over the stack; a cartesian one is a sheaf by faithfully flat descent. -/
def IsQuasicoherent {𝒳 : BasedCategory.{v, w} (CommAlgCat.{u} k)}
    (F : PresheafOfModules.{u} (structureSheaf 𝒳)) : Prop :=
  ∀ ⦃x y : 𝒳.obj⦄ (φ : x ⟶ y),
    IsIso (((ModuleCat.extendRestrictScalarsAdj (𝒳.p.map φ).hom.toRingHom).homEquiv
      (F.obj (op (op x))) (F.obj (op (op y)))).symm (F.map φ.op.op))

end Published3
