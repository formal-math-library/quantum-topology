/-
Extensions of tensor products of modules over a Hopf algebra and their internal homs.
-/
import Canon.Lemmas.Links3.Homology.ExtAdjunction
import Canon.Lemmas.Links3.Hopf.ModuleHomExact
import Mathlib.Algebra.Category.ModuleCat.Projective

/-!
# Extensions, tensor products and internal homs

For modules `X`, `M` and `N` over a Hopf algebra the extensions of `X ⊗ M` by `N` correspond to
those of `X` by the module `Hom(M, N)` of linear maps.  For the trivial module `X = k` this writes
the groups `Ext^n(M, N)` as the cohomology of `Hom(M, N)`.

## Main definitions

* `Published3.extTensorHomEquiv X M N n`: the isomorphism `Ext^n(X, Hom(M, N)) ≅ Ext^n(X ⊗ M, N)`.
* `Published3.extHomEquiv M N n`: the isomorphism `Ext^n(k, Hom(M, N)) ≅ Ext^n(M, N)`.
-/

noncomputable section

universe u

namespace Published3

open Bialgebra CategoryTheory Abelian
open scoped ModuleCat

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]

/-- The **adjunction of tensor products and homs for extensions** of modules over a Hopf algebra:
the isomorphism `Ext^n(X, Hom(M, N)) ≅ Ext^n(X ⊗ M, N)`.  A class is tensored with `M` and then
composed with the evaluation `Hom(M, N) ⊗ M ⟶ N`.

See more: standard notion (D. J. Benson, Representations and Cohomology I) -/
def extTensorHomEquiv (X M N : ModuleCat.{u} H) (n : ℕ) :
    Ext X ((moduleHom k M).obj N) n ≃ₗ[k] Ext ((tensorRightFunctor k M).obj X) N n :=
  LinearEquiv.ofBijective
    { toFun := fun y => (y.mapExactFunctor (tensorRightFunctor k M)).comp
        (Ext.mk₀ ((tensorHomAdjunction k M).counit.app N)) (add_zero n)
      map_add' := by simp
      map_smul' := by simp }
    (bijective_mapExactFunctor_comp_counit (tensorHomAdjunction k M) X N n)

/-- The isomorphism `Ext^n(k, Hom(M, N)) ≅ Ext^n(M, N)` for modules over a Hopf algebra: a class is
tensored with `M` and composed with the evaluation `Hom(M, N) ⊗ M ⟶ N`, and `k ⊗ M` is identified
with `M`.

See more: standard notion (D. J. Benson, Representations and Cohomology I) -/
def extHomEquiv (M N : ModuleCat.{u} H) (n : ℕ) :
    Ext (trivialModule k H) ((moduleHom k M).obj N) n ≃ₗ[k] Ext M N n :=
  let e : Ext ((tensorRightFunctor k M).obj (trivialModule k H)) N n ≃ₗ[k] Ext M N n :=
    .ofLinearMap (Ext.precompOfLinear (Ext.mk₀ (trivialTensorIso k M).inv) k N (zero_add n))
      (Ext.precompOfLinear (Ext.mk₀ (trivialTensorIso k M).hom) k N (zero_add n))
      (by ext z; simp) (by ext z; simp)
  (extTensorHomEquiv (trivialModule k H) M N n).trans e

end Published3
