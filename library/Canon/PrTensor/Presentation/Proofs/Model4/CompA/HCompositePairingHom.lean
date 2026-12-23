import Canon.PrTensor.HInducedDiagram
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.CenteredHom
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.HCompositePairing
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.HCompositeSquare
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.PairingHom

/-!
# Induced functors of horizontal composites as morphisms of pairings

A centered bimodule functor induced on horizontal composites gives a morphism between the
pairings of the two composites, whose three morphisms of centred collages are those of the
functors; a diagram of induced functors and transformations gives a diagram of morphisms of
pairings and icons.

## Main definitions

* `BraidedDualizability.BrTensModel.hcompositePairingHom`: the morphism of pairings.
* `BraidedDualizability.BrTensModel.hinducedPairingFunctor`: the diagram of morphisms of pairings.

## Main results

* `BraidedDualizability.BrTensModel.exists_hinducedIso_diagram`: comparisons of induced functors.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Prod MonoidalLeftAction MonoidalRightAction
open Canon Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel

open TensModel

universe w u

attribute [local instance] PrTensor.CentralAlg.leftAction PrTensor.CentralAlg.rightAction
  PrTensor.CenteredBimod.leftAction PrTensor.CenteredBimod.rightAction
  PrTensor.CentralAlg.Composite.monoidal bimoduleCategory Canon.prodLeftAction
  Canon.prodRightAction PrTensor.sectLMonoidal PrTensor.sectRMonoidal
  decodedLeftAct decodedRightAct decodedBimod

variable {k : Type u} [Field k] {A₁ A₂ A₃ : PrTensor.BrTensCat k}
  {C₁ D₁ : PrTensor.CentralAlg A₁ A₂} {C₂ D₂ : PrTensor.CentralAlg A₂ A₃}
  {CC DD : PrTensor.CentralAlg A₁ A₃} {M M' : PrTensor.CenteredBimod C₁ D₁}
  {N N' : PrTensor.CenteredBimod C₂ D₂} {cC : PrTensor.CentralAlg.Composite C₁ C₂ CC}
  {cD : PrTensor.CentralAlg.Composite D₁ D₂ DD} {Q Q' : PrTensor.CenteredBimod CC DD}
  {c : PrTensor.CenteredBimod.HComposite M N cC cD Q}
  {c' : PrTensor.CenteredBimod.HComposite M' N' cC cD Q'}
  {F : M ⟶ M'} {G : N ⟶ N'} {H : Q ⟶ Q'}

section Hom

variable (e : HInducedIso c c' F G H) (hl : HInducedLeft e) (hr : HInducedRight e)

/-- The comparison of an induced functor compares the products of collages. -/
def hcompositeProductHom :
    CollageProductHom (hcompositeProduct c) (hcompositeProduct c')
      ((centeredHomFunctor M M').obj F).hom ((centeredHomFunctor N N').obj G).hom
      ((centeredHomFunctor Q Q').obj H).hom :=
  Collage.edgeProductHom (compositeCode cC) _ (compositeCode cD) _ _ (hcompositeCodeMap c) _
    (hcompositeCodeMap c') (hcompositeCodeSquare e hl hr)

/-- The morphism of pairings of an induced functor. -/
def hcompositePairingHom :
    CentredPairing.Hom (hcompositePairing c) (hcompositePairing c') where
  fst := (centeredHomFunctor M M').obj F
  snd := (centeredHomFunctor N N').obj G
  target := (centeredHomFunctor Q Q').obj H
  prod := hcompositeProductHom e hl hr
  left_comm q a := by
    fin_cases q
    · exact (CentredPairing.Hom.id (compositePairing cC)).left_comm 0 a
    · exact (CentredPairing.Hom.id (compositePairing cD)).left_comm 0 a
  right_comm q a := by
    fin_cases q
    · exact (CentredPairing.Hom.id (compositePairing cC)).right_comm 0 a
    · exact (CentredPairing.Hom.id (compositePairing cD)).right_comm 0 a
  middle_comm q b := by
    fin_cases q
    · exact (CentredPairing.Hom.id (compositePairing cC)).middle_comm 0 b
    · exact (CentredPairing.Hom.id (compositePairing cD)).middle_comm 0 b

variable {F' : M ⟶ M'} {G' : N ⟶ N'} {H' : Q ⟶ Q'} (e' : HInducedIso c c' F' G' H')
  (hl' : HInducedLeft e') (hr' : HInducedRight e') (α : F ⟶ F') (β : G ⟶ G') (γ : H ⟶ H')

/-- Transformations commuting with the comparisons give an icon of morphisms of pairings. -/
def hcompositePairingIcon
    (h : ∀ m : M.carrier × N.carrier,
      (toBimHomTransformation (f := H.toHom) (g := H'.toHom) γ).hom.toNatTrans.app
          ((hcompositePair c).obj m) ≫ e'.hom.app m =
        e.hom.app m ≫ (hcompositePair c').map
          ((toBimHomTransformation (f := F.toHom) (g := F'.toHom) α).hom.toNatTrans.app m.1 ×ₘ
            (toBimHomTransformation (f := G.toHom) (g := G'.toHom) β).hom.toNatTrans.app m.2)) :
    CentredPairing.Hom.Icon (hcompositePairingHom e hl hr) (hcompositePairingHom e' hl' hr') where
  fst := (centeredHomFunctor M M').map α
  snd := (centeredHomFunctor N N').map β
  target := (centeredHomFunctor Q Q').map γ
  comm l X Y :=
    (Collage.edgeProductHom_iso_comm (compositeCode cC)
      (isCocontinuousBilinear_codedPair (compositeProj_bilinear cC)) (compositeCode cD)
      (isCocontinuousBilinear_codedPair (compositeProj_bilinear cD))
      (isCocontinuousBilinear_hcompositeCode c) (hcompositeCodeMap c)
      (isCocontinuousBilinear_hcompositeCode c') (hcompositeCodeMap c')
      (hcompositeCodeSquare e hl hr) (hcompositeCodeSquare e' hl' hr')
      (hcompositeCodeSquare_comm e hl hr e' hl' hr' h) l X Y).symm

end Hom

section Diagram

variable {J : Type w} [Category J] {Φ₁ : J ⥤ (M ⟶ M')} {Φ₂ : J ⥤ (N ⟶ N')}
  {Φ₃ : J ⥤ (Q ⟶ Q')} (h : PrTensor.CenteredBimod.IsHInducedDiagram c c' Φ₁ Φ₂ Φ₃)

include h in
/-- The comparisons of a diagram of induced functors. -/
theorem exists_hinducedIso_diagram :
    ∃ e : ∀ j, HInducedIso c c' (Φ₁.obj j) (Φ₂.obj j) (Φ₃.obj j),
      (∀ j, HInducedLeft (e j)) ∧ (∀ j, HInducedRight (e j)) ∧
        ∀ {i j : J} (s : i ⟶ j) (m : M.carrier × N.carrier),
          (toBimHomTransformation (f := (Φ₃.obj i).toHom) (g := (Φ₃.obj j).toHom)
              (Φ₃.map s)).hom.toNatTrans.app ((hcompositePair c).obj m) ≫ (e j).hom.app m =
            (e i).hom.app m ≫ (hcompositePair c').map
              ((toBimHomTransformation (f := (Φ₁.obj i).toHom) (g := (Φ₁.obj j).toHom)
                  (Φ₁.map s)).hom.toNatTrans.app m.1 ×ₘ
                (toBimHomTransformation (f := (Φ₂.obj i).toHom) (g := (Φ₂.obj j).toHom)
                  (Φ₂.map s)).hom.toNatTrans.app m.2) := by
  obtain ⟨e, hn, -, hl, hr, hs⟩ := h
  exact ⟨fun j ↦ NatIso.ofComponents (fun m ↦ e j m.1 m.2) fun f ↦ hn j f.1 f.2,
    fun j x m ↦ (hl j x.1 x.2 m.1 m.2).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm),
    fun j m y ↦ (hr j m.1 m.2 y.1 y.2).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm),
    fun s m ↦ hs s m.1 m.2⟩

/-- A diagram of induced functors as a diagram of morphisms of pairings. -/
def hinducedPairingFunctor :
    J ⥤ CentredPairing.Hom (hcompositePairing c) (hcompositePairing c') where
  obj j := hcompositePairingHom ((exists_hinducedIso_diagram h).choose j)
    ((exists_hinducedIso_diagram h).choose_spec.1 j)
    ((exists_hinducedIso_diagram h).choose_spec.2.1 j)
  map s := hcompositePairingIcon _ _ _ _ _ _ (Φ₁.map s) (Φ₂.map s) (Φ₃.map s)
    ((exists_hinducedIso_diagram h).choose_spec.2.2 s)
  map_id j := CentredPairing.Hom.hom_ext
    (congrArg CentredCollage.Hom.Icon.icon ((Φ₁ ⋙ centeredHomFunctor M M').map_id j))
    (congrArg CentredCollage.Hom.Icon.icon ((Φ₂ ⋙ centeredHomFunctor N N').map_id j))
    (congrArg CentredCollage.Hom.Icon.icon ((Φ₃ ⋙ centeredHomFunctor Q Q').map_id j))
  map_comp s t := CentredPairing.Hom.hom_ext
    (congrArg CentredCollage.Hom.Icon.icon ((Φ₁ ⋙ centeredHomFunctor M M').map_comp s t))
    (congrArg CentredCollage.Hom.Icon.icon ((Φ₂ ⋙ centeredHomFunctor N N').map_comp s t))
    (congrArg CentredCollage.Hom.Icon.icon ((Φ₃ ⋙ centeredHomFunctor Q Q').map_comp s t))

end Diagram

end BraidedDualizability.BrTensModel

end
