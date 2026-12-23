/-
Left modules over a composite as bimodules through a pairing.
-/
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.MopPairing
import Canon.Other.Proofs.Lemmas.Category.Action.Transport
import Mathlib.CategoryTheory.Monoidal.Action.Opposites
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Restrict.PairLinear

/-!
# Left modules over a composite restricted to bimodules

Let `G` be paired with `C`, so that `G` acts from the left wherever `C` acts from the right, and
let `K` be a composite of `G` and `D`. A centred bimodule `J` from `D` to `C` is a restriction of a
left module category `N` over `K` when an equivalence from `J` to `N` commutes with the actions of
the two factors, compatibly with the exchange of the factors and with the middle isomorphism,
which is read on `J` by the centred structure.

* `BraidedDualizability.AdjointOne.Restriction`: the equivalence and its comparisons.
* `BraidedDualizability.AdjointOne.factorExchange`: the exchange of the factors in a composite.
-/

noncomputable section

open CategoryTheory MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.LaxLeftLinear
open scoped CategoryTheory.Prod

namespace BraidedDualizability.AdjointOne

open Canon

universe w v u

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, v, u} k}
  {C D : CentralAlgebra A B} {G : CentralAlgebra B A} {K : CentralAlgebra B B}

/-- The images of the two factors of a composite, exchanged. -/
def factorExchange {E : BraidedTensorCat.{w, v, u} k} {G : CentralAlgebra A B}
    {D : CentralAlgebra B E} {K : CentralAlgebra A E} (γ : CentralAlgebraComposition G D K)
    (g : G.carrier) (d : D.carrier) :
    γ.proj.obj (g, 𝟙_ D.carrier) ⊗ γ.proj.obj (𝟙_ G.carrier, d) ≅
      γ.proj.obj (𝟙_ G.carrier, d) ⊗ γ.proj.obj (g, 𝟙_ D.carrier) :=
  Functor.Monoidal.μIso γ.proj (g, 𝟙_ D.carrier) (𝟙_ G.carrier, d) ≪≫
    γ.proj.mapIso (pairSwap g d).symm ≪≫
      (Functor.Monoidal.μIso γ.proj (𝟙_ G.carrier, d) (g, 𝟙_ D.carrier)).symm

/-- A centred bimodule from `D` to `C` as a restriction of a left module category over a composite
of `G` and `D`, for a pairing of `C` with `G`. -/
structure Restriction (h : CentralAlgebra.MopPairing C G)
    (γ : CentralAlgebraComposition G D K) (J : CenteredBimodule D C)
    (N : Type u) [Category.{v} N] [Preadditive N] [Linear k N]
    [MonoidalLeftAction K.carrier N] where
  /-- The underlying equivalence. -/
  functor : J.carrier ⥤ N
  [isEquivalence : functor.IsEquivalence]
  cocontinuous : IsCocontinuousLinear k functor
  /-- It commutes with `G`, acting on the bimodule through the pairing. -/
  fstLinear :
    letI := restrictLeftAction h.functor J.carrier
    letI := restrictLeftAction (inclLeft G.carrier D.carrier ⋙ γ.proj) N
    functor.LeftLinear G.carrier
  /-- It commutes with `D`. -/
  sndLinear :
    letI := restrictLeftAction (inclRight G.carrier D.carrier ⋙ γ.proj) N
    functor.LeftLinear D.carrier
  /-- The two factors are exchanged as the actions on the bimodule commute. -/
  exchange (g : G.carrier) (d : D.carrier) (x : J.carrier) :
    letI := restrictLeftAction h.functor J.carrier
    letI := restrictLeftAction (inclLeft G.carrier D.carrier ⋙ γ.proj) N
    letI := restrictLeftAction (inclRight G.carrier D.carrier ⋙ γ.proj) N
    letI := fstLinear
    letI := sndLinear
    MonoidalLeftAction.actionHomRight (C := K.carrier) (γ.proj.obj (g, 𝟙_ D.carrier))
          (μₗ functor d x) ≫
        μₗ functor g (d ⊙ₗ x) ≫
          functor.map (BimoduleCategory.middle k d x (h.functor.obj g).unmop).hom =
      (MonoidalLeftAction.actionAssocIso (C := K.carrier) _ _ (functor.obj x)).inv ≫
        MonoidalLeftAction.actionHomLeft (C := K.carrier) (factorExchange γ g d).hom
            (functor.obj x) ≫
          (MonoidalLeftAction.actionAssocIso (C := K.carrier) _ _ (functor.obj x)).hom ≫
            MonoidalLeftAction.actionHomRight (C := K.carrier) (γ.proj.obj (𝟙_ G.carrier, d))
                (μₗ functor g x) ≫
              μₗ functor d (x ⊙ᵣ (h.functor.obj g).unmop)
  /-- The middle isomorphism is read as the centred structure. -/
  middle (a : A.carrier) (x : J.carrier) :
    letI := restrictLeftAction h.functor J.carrier
    letI := restrictLeftAction (inclLeft G.carrier D.carrier ⋙ γ.proj) N
    letI := restrictLeftAction (inclRight G.carrier D.carrier ⋙ γ.proj) N
    letI := fstLinear
    letI := sndLinear
    MonoidalLeftAction.actionHomLeft (C := K.carrier) (γ.middle.hom.app a) (functor.obj x) ≫
        μₗ functor (D.leftFunctor.obj a) x =
      μₗ functor (G.rightFunctor.obj a) x ≫
        functor.map (x ⊴ᵣ (h.rightIso.hom.app a).unmop ≫ (J.centeredLeft.iso a x).inv)

instance Restriction.instIsEquivalence {h : CentralAlgebra.MopPairing C G}
    {γ : CentralAlgebraComposition G D K} {J : CenteredBimodule D C} {N : Type u} [Category.{v} N]
    [Preadditive N] [Linear k N] [MonoidalLeftAction K.carrier N] (r : Restriction h γ J N) :
    r.functor.IsEquivalence :=
  r.isEquivalence

end BraidedDualizability.AdjointOne

end
