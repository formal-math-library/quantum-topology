/-
A whiskered module followed by the counit of a pairing restricts to the module.
-/
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Counit.Composite
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Counit.Translation

/-!
# A whiskering followed by the counit

The counit bimodule of a pairing of `C` with `G` is `C`, free through `C` on its unit, on which the
images of `G` are exchanged with those of their pairings. So a composite of the identity bimodule
of `G` with a bimodule `J`, followed by the counit, restricts to `J`.

* `BraidedDualizability.AdjointOne.counitExchange`: the exchange on the unit.
* `BraidedDualizability.AdjointOne.nonempty_restriction_counitComposite`: the restriction.
-/

noncomputable section

open CategoryTheory MonoidalCategory MonoidalOpposite
open MonoidalLeftAction
open scoped CategoryTheory.Prod

namespace BraidedDualizability.AdjointOne

open Canon CentralAlgebra.MopPairing

universe w v u

attribute [local instance] endofunctorMonoidalCategory

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, v, u} k}
  {C D : CentralAlgebra A B} {G : CentralAlgebra B A} (h : CentralAlgebra.MopPairing C G)
  {Q K : CentralAlgebra B B} {γ₀ : CentralAlgebraComposition G C Q}
  {γ : CentralAlgebraComposition G D K}
  (E : Q.carrier ⥤ (CocontinuousLinearFunctor k C.carrier C.carrier)ᴹᵒᵖ) [E.Monoidal]
  (α : γ₀.proj ⋙ E ≅ h.copairAction) [NatTrans.IsMonoidal α.hom]
  (hE : ∀ m, IsCocontinuousLinear k ((E ⋙ unmopFunctor _ ⋙ ObjectProperty.ι _).flip.obj m))

/-- In the counit, images of `G` are exchanged with those of their pairings on the unit. -/
def counitExchange
    (hmid : ∀ a,
      E.map (γ₀.middle.hom.app a) ≫ α.hom.app (𝟙_ G.carrier, (C.central.left.obj a).1) =
        α.hom.app ((G.central.right.obj a).1, 𝟙_ C.carrier) ≫ h.comiddle.hom.app a) :
    letI := extensionAction E
    ElementExchange h γ₀ (𝟙_ C.carrier) :=
  letI := extensionAction E
  { iso := unitExchange h E α
    naturality := unitExchange_naturality h E α
    unit := unitExchange_unit h E α
    tensor := unitExchange_tensor h E α
    middle := unitExchange_middle h E α hmid }

omit [NatTrans.IsMonoidal α.hom] in
include h α in
/-- The counit is free on its unit through the second factor. -/
theorem isEquivalence_extensionAction_unit :
    letI := extensionAction E
    ((inclRight G.carrier C.carrier ⋙ γ₀.proj) ⋙
      (MonoidalLeftAction.curriedAction Q.carrier C.carrier).flip.obj
        (𝟙_ C.carrier)).IsEquivalence :=
  letI := extensionAction E
  Functor.isEquivalence_of_iso (F := 𝟭 C.carrier)
    (NatIso.ofComponents (fun c ↦ sndTranslate h E α c (𝟙_ C.carrier) ≪≫ ρ_ c) fun f ↦
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (sndTranslate_naturality_left h E α f _)).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (rightUnitor_naturality f)).trans
            (Category.assoc _ _ _).symm)))).symm

include hE in
/-- A whiskering by the identity bimodule of `G` followed by the counit restricts to the whiskered
bimodule. -/
theorem nonempty_restriction_counitComposite
    (hmid : ∀ a,
      E.map (γ₀.middle.hom.app a) ≫ α.hom.app (𝟙_ G.carrier, (C.central.left.obj a).1) =
        α.hom.app ((G.central.right.obj a).1, 𝟙_ C.carrier) ≫ h.comiddle.hom.app a)
    {J : CenteredBimodule D C} {W : CenteredBimodule K Q}
    {Z : CenteredBimodule K (CentralAlgebra.id B)}
    (nW : HorizontalComposition γ γ₀ G.identityBimodule J W)
    (V : VerticalComposition W (h.counit E α hE) Z) :
    Nonempty (Restriction h γ J Z.carrier) := by
  let := extensionAction E
  let M := h.counit E α hE
  have := M.toPresentableLinearCategory.isLocallyPresentable
  exact nonempty_restriction_of_exchange nW V.toBimoduleBalancedFunctor
    (v₀ := (𝟙_ C.carrier : M.carrier)) (counitExchange h E α hmid)
    (fun m ↦ M.toTensorCatBimodule.isCocontinuousLinear_left' m)
    (fun q ↦ M.toTensorCatBimodule.isCocontinuousLinear_left q) V.universal
    (isEquivalence_extensionAction_unit h E α)

end BraidedDualizability.AdjointOne

end
