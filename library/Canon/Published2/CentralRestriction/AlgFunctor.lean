import Canon.PrTensor.Central
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Monoidal functors of central algebras

For braided tensor categories `A` and `B`, the monoidal functors between `A`–`B`-central algebras
that respect the central functors.

## Main definitions

* `Published2.CentralRestriction.CentralAlgFunctor C' C`: monoidal functors of central algebras.
-/

namespace Published2.CentralRestriction

open CategoryTheory MonoidalCategory PrTensor
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

variable {k : Type u} [Field k] {A B : BrTensCat k}

/-- A **monoidal functor of `A`–`B`-central algebras** from `C'` to `C`: a linear and cocontinuous
monoidal functor `H : C' ⥤ C` with a natural isomorphism `H (F' p) ≅ F p` between the image of the
central functor `F'` of `C'` and the central functor `F` of `C`. The isomorphism is monoidal and
carries the half-braiding `F' p ⊗ c ≅ c ⊗ F' p` to the half-braiding of `F p` with `H c`. So `H`
extends the central functor of `C`.

See more: dno-structure-witt-group p.8
Convention: for central algebras over `A` and `B` in the presentable setting, the source's case being fusion categories over one symmetric category. -/
structure CentralAlgFunctor (C' C : CentralAlg A B) where
  /-- The functor `H` from `C'` to `C`. -/
  functor : C'.carrier ⥤ C.carrier
  /-- It is `k`-linear and preserves colimits. -/
  isCocontinuousLinear : IsCocontinuousLinear k functor
  /-- It is monoidal. -/
  [monoidal : functor.Monoidal]
  /-- The isomorphism `H (F' p) ≅ F p`, natural in the acting pair `p = (a, b)`. -/
  iso : C'.functor ⋙ Center.forget C'.carrier ⋙ functor ≅ C.functor ⋙ Center.forget C.carrier
  /-- It respects the tensor structures. -/
  iso_tensor (p q : A.carrier × B.bop.carrier) :
    iso.hom.app (p ⊗ q) ≫ (δ C.functor p q).f =
      (functor.map (δ C'.functor p q).f ≫ δ functor (C'.functor.obj p).1 (C'.functor.obj q).1) ≫
        (iso.hom.app p ⊗ₘ iso.hom.app q)
  /-- It carries the half-braidings of `C'` to those of `C`. -/
  iso_halfBraiding (p : A.carrier × B.bop.carrier) (c : C'.carrier) :
    (μ functor (C'.functor.obj p).1 c ≫ functor.map ((C'.functor.obj p).2.β c).hom ≫
        δ functor c (C'.functor.obj p).1) ≫ functor.obj c ◁ iso.hom.app p =
      iso.hom.app p ▷ functor.obj c ≫ ((C.functor.obj p).2.β (functor.obj c)).hom

instance (C' C : CentralAlg A B) (H : CentralAlgFunctor C' C) : H.functor.Monoidal :=
  H.monoidal

end Published2.CentralRestriction
