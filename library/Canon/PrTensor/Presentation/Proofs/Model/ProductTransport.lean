import Canon.PrTensor.Presentation.Proofs.Model.ProductEquivalence

/-!
# Deligne–Kelly products along equivalences

A functor of pairs which is a Deligne–Kelly product stays one after linear equivalences of the
two factors and of the target.

* `BraidedDualizability.TensModel.isDeligneKellyProduct_prod_comp`: change of the factors.
* `BraidedDualizability.TensModel.isDeligneKellyProduct_transport`: change of all three
  categories.
-/

noncomputable section

open CategoryTheory Limits
open Canon (IsCocontinuousLinear IsCocontinuousBilinear IsDeligneKellyProduct)
open scoped CategoryTheory.Prod

namespace BraidedDualizability.TensModel

universe u

variable {k : Type u} [Field k]
  {C C' D D' P P' : Type (u + 1)}
  [Category.{u} C] [Preadditive C] [Linear k C] [Category.{u} C'] [Preadditive C'] [Linear k C']
  [Category.{u} D] [Preadditive D] [Linear k D] [Category.{u} D'] [Preadditive D'] [Linear k D']
  [Category.{u} P] [Preadditive P] [Linear k P] [Category.{u} P'] [Preadditive P'] [Linear k P']

/-- A Deligne–Kelly product precomposed with equivalences of its factors is one. -/
theorem isDeligneKellyProduct_prod_comp {box : C × D ⥤ P}
    (h : IsDeligneKellyProduct k (Functor.curry.obj box)) (F : C' ⥤ C) [F.IsEquivalence]
    (G : D' ⥤ D) [G.IsEquivalence] (hF : IsCocontinuousLinear k F)
    (hG : IsCocontinuousLinear k G) :
    IsDeligneKellyProduct k (Functor.curry.obj (F.prod G ⋙ box)) := by
  let B := Functor.curry.obj box
  let Φ (L : Type (u + 1)) [Category.{u} L] : (C ⥤ D ⥤ L) ⥤ C' ⥤ D' ⥤ L :=
    (Functor.whiskeringLeft C' C (D ⥤ L)).obj F ⋙
      (Functor.whiskeringRight C' (D ⥤ L) (D' ⥤ L)).obj ((Functor.whiskeringLeft D' D L).obj G)
  have map_bilinear : ∀ {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]
      (T : C ⥤ D ⥤ L), IsCocontinuousBilinear k T → IsCocontinuousBilinear k ((Φ L).obj T) :=
    fun T hT ↦ ⟨fun X ↦ hG.comp (hT.cocontinuousLinear_left (F.obj X)),
      fun Y ↦ hF.comp (hT.cocontinuousLinear_right (G.obj Y))⟩
  have hB' : IsDeligneKellyProduct k ((Φ P).obj B) := by
    refine ⟨h.isLocallyPresentable, map_bilinear B h.isCocontinuousBilinear, fun L _ _ _ _ ↦ ?_⟩
    have := h.isEquivalence L
    let Ψ : Canon.CocontinuousBilinearFunctor k C D L ⥤
        Canon.CocontinuousBilinearFunctor k C' D' L :=
      ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ Φ L) fun T ↦ map_bilinear T.obj T.property
    have : (Φ L).IsEquivalence :=
      @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ inferInstance
        ((G.asEquivalence.symm.congrLeft (E := L)).congrRight (E := C')).isEquivalence_functor
    have : Ψ.IsEquivalence := isEquivalence_lift (Φ L)
      (fun T : C ⥤ D ⥤ L ↦ IsCocontinuousBilinear k T)
      (fun T : C' ⥤ D' ⥤ L ↦ IsCocontinuousBilinear k T)
      map_bilinear fun T T' hT' e ↦ by
        have hT := IsCocontinuousBilinear.of_iso hT' e.symm
        refine ⟨fun X ↦ ?_, fun Y ↦ ?_⟩
        · exact (isCocontinuousLinear_of_equivalence_comp hG
            (hT.cocontinuousLinear_left (F.objPreimage X))).of_iso
              (T.mapIso (F.objObjPreimageIso X))
        · exact (isCocontinuousLinear_of_equivalence_comp hF
            (H := T.flip.obj (G.obj (G.objPreimage Y)))
            (hT.cocontinuousLinear_right (G.objPreimage Y))).of_iso
              (T.flip.mapIso (G.objObjPreimageIso Y))
    have : Ψ.core.IsEquivalence := inferInstanceAs Ψ.asEquivalence.core.functor.IsEquivalence
    exact Functor.isEquivalence_of_iso
      (Iso.refl ((h.isCocontinuousBilinear.postcomp k L).core ⋙ Ψ.core))
  exact hB'.of_iso (NatIso.ofComponents (fun X ↦ NatIso.ofComponents (fun Y ↦ Iso.refl _)
    fun g ↦ by simp [Φ, B]) fun f ↦ NatTrans.ext (funext fun Y ↦ by simp [Φ, B]))

/-- A functor of pairs which corresponds to a Deligne–Kelly product under linear equivalences of
the three categories is one. -/
theorem isDeligneKellyProduct_transport {box : C × D ⥤ P}
    (h : IsDeligneKellyProduct k (Functor.curry.obj box)) (eC : C' ≌ C) (eD : D' ≌ D)
    (eP : P' ≌ P) (hC : IsCocontinuousLinear k eC.functor)
    (hD : IsCocontinuousLinear k eD.functor) (hP : IsCocontinuousLinear k eP.functor)
    {box' : C' × D' ⥤ P'} (i : box' ⋙ eP.functor ≅ eC.functor.prod eD.functor ⋙ box) :
    IsDeligneKellyProduct k (Functor.curry.obj box') := by
  have h₀ := isDeligneKellyProduct_prod_comp h eC.functor eD.functor hC hD
  have := hP.additive
  have := hP.linear
  have hP' : IsCocontinuousLinear k eP.inverse :=
    ⟨eP.inverse_additive, inferInstance, inferInstance⟩
  let j : (eC.functor.prod eD.functor ⋙ box) ⋙ eP.inverse ≅ box' :=
    Functor.isoWhiskerRight i.symm eP.inverse ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft box' eP.unitIso.symm ≪≫ box'.rightUnitor
  exact (isDeligneKellyProduct_comp_equivalence h₀ eP.inverse hP').of_iso
    (NatIso.ofComponents (fun X ↦ NatIso.ofComponents (fun Y ↦ j.app (X, Y))
      fun g ↦ j.hom.naturality _) fun f ↦ NatTrans.ext (funext fun Y ↦ j.hom.naturality _))

end BraidedDualizability.TensModel

end
