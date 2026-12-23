/-
The internal hom of modules over a Hopf algebra.
-/
import Canon.Lemmas.Links3.Hopf.HomRep
import Canon.RingTheory.Bialgebra.ExtAlgebra

/-!
# The internal hom of modules over a Hopf algebra

For modules `M` and `N` over a Hopf algebra `H` over a field `k` the linear maps `M → N` form an
`H`-module `Hom(M, N)`.

## Main definitions

* `Published3.moduleHom k M`: the functor `Hom(M, -)`.
-/

noncomputable section

universe u

namespace Published3

open Bialgebra CategoryTheory
open scoped ModuleCat

variable (k : Type u) {H : Type u} [Field k] [Ring H] [HopfAlgebra k H]

/-- The linear maps between two modules over a Hopf algebra. -/
def ModuleHom (M N : ModuleCat.{u} H) : Type u :=
  M →ₗ[k] N

instance (M N : ModuleCat.{u} H) : AddCommGroup (ModuleHom k M N) :=
  inferInstanceAs (AddCommGroup (M →ₗ[k] N))

/-- The Hopf algebra acts by `(a • f) m = ∑ a₁ • f (S a₂ • m)`. -/
instance (M N : ModuleCat.{u} H) : Module H (ModuleHom k M N) :=
  Module.compHom (M →ₗ[k] N) (homRep (moduleRep (k := k) M) (moduleRep N)).toRingHom

/-- The scalars act on the linear maps by multiplication. -/
theorem algebraMap_smul_moduleHom (M N : ModuleCat.{u} H) (r : k) (f : M →ₗ[k] N) :
    algebraMap k H r • (show ModuleHom k M N from f) = r • f :=
  LinearMap.congr_fun (AlgHom.commutes (homRep (moduleRep (k := k) M) (moduleRep N)) r) f

/-- The **internal hom** of modules over a Hopf algebra `H` over the field `k`, as a functor of its
second argument: it sends `N` to the space of linear maps `f : M → N`, on which `H` acts by
`(a • f) m = ∑ a₁ • f (S a₂ • m)`.

See more: mpsw-cohomology-finite-dimensional p.14
Convention: `k` is a field, where the source also allows commutative rings. -/
def moduleHom (M : ModuleCat.{u} H) : ModuleCat.{u} H ⥤ ModuleCat.{u} H where
  obj N := ModuleCat.of H (ModuleHom k M N)
  map {N N'} g := ModuleCat.ofHom (X := ModuleHom k M N) (Y := ModuleHom k M N')
    { toFun := fun f => g.hom.restrictScalars k ∘ₗ f
      map_add' := fun f f' => LinearMap.comp_add f f' _
      map_smul' := comp_homRep _ fun a => LinearMap.ext (g.hom.map_smul a) }

variable {k}

/-- The linear maps between two modules are the elements of their internal hom. -/
def moduleHomEquiv (M N : ModuleCat.{u} H) : (moduleHom k M).obj N ≃ₗ[k] M →ₗ[k] N where
  toFun f := f
  invFun f := f
  map_add' _ _ := rfl
  map_smul' := algebraMap_smul_moduleHom k M N

end Published3
