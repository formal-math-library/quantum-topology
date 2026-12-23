/-
Tensoring a cohomology class of a bialgebra with a module.
-/
import Canon.RingTheory.Bialgebra.ExtAlgebra

/-!
# Tensoring a cohomology class with a module

Let `H` be a bialgebra over a field `k`. The tensor product with a fixed `H`-module `V` is exact, so
it sends a class in `Ext^n(k, N)` to a class in `Ext^n(k ⊗ V, N ⊗ V)`, and `k ⊗ V ≅ V`.

## Main definitions

* `Published3.classTensor V N n`: the map `Ext^n(k, N) → Ext^n(V, N ⊗ V)`.
-/

noncomputable section

universe u

open CategoryTheory Abelian Bialgebra
open scoped ModuleCat

namespace Published3

variable {k H : Type u} [Field k] [Ring H] [Bialgebra k H]

/-- The map `Ext^n_H(k, N) → Ext^n_H(V, N ⊗ V)`, `x ↦ x ⊗ id_V`, for modules `V` and `N` over a
bialgebra `H`: a class is mapped by the exact functor `- ⊗ V`, and `k ⊗ V` is identified with `V`.

See more: standard textbooks
Convention: `V` is the right factor of the tensor product, on which `H` acts through its comultiplication; the modules may have any dimension. -/
def classTensor (V N : ModuleCat.{u} H) (n : ℕ) :
    Ext (trivialModule k H) N n →ₗ[k] Ext V ((tensorRightFunctor k V).obj N) n where
  toFun x := (Ext.mk₀ (trivialTensorIso k V).inv).comp
    (x.mapExactFunctor (tensorRightFunctor k V)) (zero_add n)
  map_add' x y := by rw [Ext.mapExactFunctor_add, Ext.comp_add]
  map_smul' c x := by rw [Functor.mapExactFunctor_smul, Ext.comp_smul, RingHom.id_apply]

end Published3

end
