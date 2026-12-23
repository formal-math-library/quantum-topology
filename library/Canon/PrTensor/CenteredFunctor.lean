/-
Morphisms of centered bimodule categories, as a condition on a bimodule functor.
-/
import Canon.PrTensor.Centered

/-!
# Morphisms of centered bimodules

For `A`–`B`-central algebras `C` and `D`, Brochier, Jordan and Snyder call a bimodule functor
between two centered `C`–`D`-bimodule categories a morphism of centered bimodules when it
carries the centered structure of the source to that of the target, through its two
lineators. `PrTensor.CenteredBimod.Hom` bundles a bimodule functor with this property; this
file has the property of a given bimodule functor.

* `PrTensor.CenteredBimod.IsCenteredFunctor M N F`: the bimodule functor `F` is a morphism of
  centered bimodules from `M` to `N`.
-/

namespace PrTensor

open CategoryTheory MonoidalCategory

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D : CentralAlg A B}

namespace CenteredBimod

/-- The bimodule functor `F` is a morphism of centered bimodules from `M` to `N`, where `M`
and `N` are centered bimodule categories between the `A`–`B`-central algebras `C` and `D`,
with centered structures `η^M_{p,m} : F_C (p) ⊙ₗ m ≅ m ⊙ᵣ F_D (p)` and `η^N`, and `F` is a
cocontinuous bimodule functor between the underlying `C`–`D`-bimodule categories, with left
lineator `s_{c,m} : F (c ⊙ₗ m) ≅ c ⊙ₗ F m` and right lineator
`t_{m,d} : F (m ⊙ᵣ d) ≅ F m ⊙ᵣ d`: for every acting pair `p` and every object `m` of `M`
the two morphisms from `F (F_C (p) ⊙ₗ m)` to `F m ⊙ᵣ F_D (p)` coincide,
`t_{m, F_D (p)} ∘ F (η^M_{p,m}) = η^N_{p, F m} ∘ s_{F_C (p), m}`.
Nothing else is asked of `F`. The bimodule functors with this property are the 3-morphisms
of the Morita theory of braided tensor categories.

Convention: the braided tensor category over which the bimodules are centered is `A ⊠ Bᵇᵒᵖ`, given on the pairs `(a, b)`, on which the central functors `F_C` and `F_D` are given.

See more: brochier-jordan-snyder-dualizability p.43
See more: brochier-jordan-snyder-dualizability p.43 -/
def IsCenteredFunctor (M N : CenteredBimod C D) (F : M.toBimodCatB ⟶ N.toBimodCatB) : Prop :=
  ∀ (p : A.carrier × B.bop.carrier) (m : M.carrier),
    F.toBimoduleFunctor.toFunctor.map (M.centering p m).hom ≫
        δᵣ F.toBimoduleFunctor.toFunctor m (D.functor.obj p).1 =
      δₗ F.toBimoduleFunctor.toFunctor (C.functor.obj p).1 m ≫
        (N.centering p (F.toBimoduleFunctor.toFunctor.obj m)).hom

end CenteredBimod

end PrTensor
