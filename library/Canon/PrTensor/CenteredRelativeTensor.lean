/-
The centered structure on the relative tensor product of two centered bimodule categories.
-/
import Canon.PrTensor.CenteredComposite

/-!
# The centered structure on a relative tensor product of centered bimodules

Let `M` be a centered bimodule category between central algebras `C` and `D`, and `N` one
between `D` and `E`. Brochier, Jordan and Snyder give the relative tensor product `M ⊠_D N`,
a `C`–`E`-bimodule category, a centered structure: on the objects `m ⊠ n` it is the composite
of the centered structure of `M`, the balancing and the centered structure of `N`, and this
determines it on all objects. `PrTensor.CenteredBimod.Composite M N Q` says of a centered
bimodule category `Q` that it is such a product; this file has the centered bimodule category
that a relative tensor product of the underlying bimodule categories becomes.

* `PrTensor.CenteredBimod.relativeTensor M N c`: the bimodule category presented by `c` as
  `M ⊠_D N`, with its centered structure.
-/

namespace PrTensor

open CategoryTheory MonoidalCategory

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D E : CentralAlg A B}

namespace CenteredBimod

/-- The relative tensor product of two centered bimodule categories with its centered
structure. Let `M` be a centered bimodule category between the `A`–`B`-central algebras `C`
and `D`, let `N` be one between `D` and `E`, and let `c` present a `C`–`E`-bimodule category
`P` as the composite of the underlying bimodule categories: their relative Deligne–Kelly
tensor product `M ⊠_D N` over `D`, with the balanced functor `(m, n) ↦ m ⊠ n` and with the
actions of `C` and of `E` that come from those on `M` and on `N`. The value is the centered
bimodule category between `C` and `E` on the bimodule category `P` whose centered structure
at an object `m ⊠ n` is the composite of the left lineator, the centered structure of `M` at
`m`, the balancing, the centered structure of `N` at `n` and the right lineator, for every pair
`(a, b)` of objects of `A` and `B`. There is such a centered bimodule category, the one built
from `c` by the universal property, and only one.

Convention: the relative tensor product is taken through a presentation `c`, and the braided tensor category over which the bimodules are centered is `A ⊠ Bᵇᵒᵖ`, given on the pairs `(a, b)`; the value is fixed by the stated property, which exactly one centered bimodule category has.

See more: brochier-jordan-snyder-dualizability p.42
See more: brochier-jordan-snyder-dualizability p.41
See more: brochier-jordan-snyder-dualizability p.42 -/
noncomputable def relativeTensor (M : CenteredBimod C D) (N : CenteredBimod D E)
    {P : BimodCatB C.toTensCat E.toTensCat}
    (c : BimodCatB.Composite M.toBimodCatB N.toBimodCatB P) : CenteredBimod C E :=
  Classical.choose (show ∃! Q : CenteredBimod C E,
      ∃ T : BimodCatB.Composite M.toBimodCatB N.toBimodCatB Q.toBimodCatB,
        Q.toBimodCatB = P ∧ HEq T c ∧
          ∀ (p : A.carrier × B.bop.carrier) (m : M.carrier) (n : N.carrier),
            (Q.centering p ((T.functor.functor.obj m).obj n)).hom =
              μₗ (T.functor.functor.flip.obj n) (C.functor.obj p).1 m ≫
                (T.functor.functor.map (M.centering p m).hom).app n ≫
                  (T.functor.balancing m (D.functor.obj p).1 n).hom ≫
                    (T.functor.functor.obj m).map (N.centering p n).hom ≫
                      δᵣ (T.functor.functor.obj m) n (E.functor.obj p).1 from
    ⟨ofBimodComposite M N c,
      ⟨c, rfl, HEq.rfl, Composite.centeringOfBimodComposite_pure M N c⟩,
      fun Q ⟨T, hP, hT, h⟩ => by
        obtain rfl := hP
        obtain rfl := eq_of_heq hT
        exact (Composite.ofCenteringEq T h).eq_ofBimodComposite⟩)

end CenteredBimod

end PrTensor
