/-
Balanced functors that carry centered structures to centered structures.
-/
import Canon.PrTensor.Centered

/-!
# Centered balanced functors

Let `M` be a centered bimodule category between central algebras `C` and `D`, and `N` one between
`D` and `E`.  On an object `F (m, n)`, where `F` is a `D`-balanced functor of bimodule categories,
the centered structures of `M` and `N` can be joined through the balancing of `F`.  The functor is
centered when its target has this centered structure there.

## Main definition

* `Published3.IsCenteredBalanced M N Q F S`: the balanced functor `F` is centered.
-/

namespace Published3

universe u

open CategoryTheory MonoidalCategory PrTensor
open Functor.LaxLeftLinear Functor.OplaxRightLinear

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D E : CentralAlg A B}

/-- The `D`-balanced functor `F : M × N → Q`, with its lineators `S` for the outer actions of `C`
and `E`, is **centered**: for every acting pair `p` the centered structure `F_C(p) ⊙ F(m, n) ≅ F(m,
n) ⊙ F_E(p)` of `Q` is the composite `F_C(p) ⊙ F(m, n) ≅ F(F_C(p) ⊙ m, n) ≅ F(m ⊙ F_D(p), n) ≅ F(m,
F_D(p) ⊙ n) ≅ F(m, n ⊙ F_E(p)) ≅ F(m, n) ⊙ F_E(p)` of a lineator, the centered structure of `M`, the
balancing, the centered structure of `N` and a lineator.

See more: brochier-jordan-snyder-dualizability p.42
Convention: any balanced functor of bimodule categories; for the universal one this is the centered structure of the relative tensor product. -/
def IsCenteredBalanced (M : CenteredBimod C D) (N : CenteredBimod D E) (Q : CenteredBimod C E)
    (F : TensorCat.BalancedFunctor k D.carrier M.carrier N.carrier Q.carrier)
    (S : F.BimoduleStructure C.carrier E.carrier) : Prop :=
  letI := S.1.1
  letI := S.1.2
  ∀ (p : A.carrier × B.bop.carrier) (m : M.carrier) (n : N.carrier),
    (Q.centering p ((F.functor.obj m).obj n)).hom =
      μₗ (F.functor.flip.obj n) (C.functor.obj p).1 m ≫
        (F.functor.map (M.centering p m).hom).app n ≫
          (F.balancing m (D.functor.obj p).1 n).hom ≫
            (F.functor.obj m).map (N.centering p n).hom ≫
              δᵣ (F.functor.obj m) n (E.functor.obj p).1

end Published3
