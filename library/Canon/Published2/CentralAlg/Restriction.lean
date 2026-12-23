/-
Restriction of central algebras along braided tensor functors.
-/
import Canon.Lemmas.PrTensor.CentralFunctor
import Canon.Lemmas.TensorCat.ProdBraided
import Canon.PrTensor.Central

/-!
# Restriction of central algebras

An algebra over a commutative ring is an algebra over every commutative ring that maps to it. In
the same way an algebra over a braided tensor category `A`, a tensor category with a braided functor
from `A` to its Drinfeld centre, is an algebra over every braided tensor category with a braided
functor to `A`.

## Main definitions

* `Published2.CentralAlg.restrictLeft C F hF`: an `A`–`B`-central algebra `C` as an
  `A'`–`B`-central algebra, for a braided tensor functor `F` from `A'` to `A`.
-/

namespace Published2.CentralAlg

open CategoryTheory MonoidalCategory PrTensor

universe u

variable {k : Type u} [Field k] {A A' B : BrTensCat k}

/-- The **restriction** of an `A`–`B`-central algebra `C` along a braided tensor functor `F` from
`A'` to `A`, a cocontinuous linear functor: the same tensor category as an `A'`–`B`-central algebra,
with the central functor that sends `a' ⊠ b` to the value of that of `C` at `F a' ⊠ b`.

See more: standard notion (restriction of scalars, for algebras over braided tensor categories) -/
@[reducible]
noncomputable def restrictLeft (C : PrTensor.CentralAlg A B) (F : A'.carrier ⥤ A.carrier)
    [F.Braided] (hF : IsCocontinuousLinear k F) : PrTensor.CentralAlg A' B where
  toTensCat := C.toTensCat
  functor := F.prod (𝟭 B.bop.carrier) ⋙ C.functor
  isProdBraided :=
    TensorCat.prod_braided_comp_braiding F (𝟭 B.bop.carrier) C.functor C.isProdBraided
  isCocontinuousBilinear := by
    obtain ⟨h₁, h₂⟩ := C.isCocontinuousBilinear
    refine ⟨fun X => PrTensorLemmas.isCocontinuousLinear_of_iso k ?_ (h₁ (F.obj X)),
      fun Y => PrTensorLemmas.isCocontinuousLinear_of_iso k ?_ (hF.comp k (h₂ Y))⟩
    · refine NatIso.ofComponents (fun _ => Iso.refl _) fun g =>
        (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact congrArg (fun f => (C.functor.map (Prod.mkHom f g)).f) (F.map_id X).symm
    · exact NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm

end Published2.CentralAlg
