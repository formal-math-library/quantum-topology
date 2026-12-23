import Canon.PrTensor.InducedDiagram
import Canon.PrTensor.Presentation.Proofs.Model.Bridge.Composite
import Canon.PrTensor.Presentation.Proofs.Model.CellHorizontal
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CompositeCollage
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.HomOfFaces

/-!
# Morphisms induced on centred collages of composites

Bimodule functors induced on composites of centered bimodule categories give a morphism of the
centred collages of the composites whose three faces are those of the functors, since the laws
that respect the centred structures lie on the faces. Transformations induced through the same
comparisons give icons between these morphisms.

## Main results

* `BraidedDualizability.BrTensModel.exists_inducedHom`: the morphism of induced functors.
* `BraidedDualizability.BrTensModel.exists_inducedIcon`: the icon of induced transformations.
-/

noncomputable section

open CategoryTheory MonoidalCategory Simplicial
open Canon Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

attribute [local instance] bimoduleCategory

namespace CentredCollage.Hom

variable {k : Type u} [Field k] {A A' : Type (u + 1)} [Category.{u} A] [MonoidalCategory A]
  [BraidedCategory A] [Preadditive A] [Linear k A] [Category.{u} A'] [MonoidalCategory A']
  [BraidedCategory A'] [Preadditive A'] [Linear k A'] {Q Q' : Type} [Preorder Q] [Preorder Q']
  {M M' N N' : CentredCollage k Q A A'}

/-- Restrictions of the same morphism between equal centred collages are the same. -/
theorem restrict_heq (hM : M = M') (hN : N = N') {L : Hom M N} {L' : Hom M' N'} (h : HEq L L')
    (f : Q' →o Q) : HEq (L.restrict f) (L'.restrict f) := by
  subst hM hN
  cases h
  rfl

/-- An icon of morphisms between equal centred collages. -/
theorem exists_icon_heq (hM : M = M') (hN : N = N') {L L₁ : Hom M N} {K K₁ : Hom M' N'}
    (h : HEq L K) (h₁ : HEq L₁ K₁) (η : K ⟶ K₁) (w : L.hom ⟶ L₁.hom) (hw : HEq w η.icon) :
    ∃ v : L ⟶ L₁, v.icon = w ∧ HEq v η := by
  subst hM hN
  cases h
  cases h₁
  exact ⟨η, (eq_of_heq hw).symm, HEq.rfl⟩

end CentredCollage.Hom

variable {k : Type u} [Field k] {A B : PrTensor.BrTensCat k} {C D E : PrTensor.CentralAlg A B}
  {M M' : PrTensor.CenteredBimod C D} {N N' : PrTensor.CenteredBimod D E}
  {Q Q' : PrTensor.CenteredBimod C E} (c : PrTensor.CenteredBimod.Composite M N Q)
  (c' : PrTensor.CenteredBimod.Composite M' N' Q')

/-- The morphism of collages of bimodule functors induced on composites. -/
abbrev inducedCollageMap {f : M.toBimodCatB ⟶ M'.toBimodCatB}
    {g : N.toBimodCatB ⟶ N'.toBimodCatB} {q : Q.toBimodCatB ⟶ Q'.toBimodCatB}
    (e : ∀ (m : M.carrier) (n : N.carrier),
      q.toBimoduleFunctor.toFunctor.obj ((c.toComposite.functor.functor.obj m).obj n) ≅
        (c'.toComposite.functor.functor.obj (f.toBimoduleFunctor.toFunctor.obj m)).obj
          (g.toBimoduleFunctor.toFunctor.obj n))
    (he : TensorCat.IsInducedFunctorIso c.toComposite.functor c'.toComposite.functor
      f.toBimoduleFunctor g.toBimoduleFunctor q.toBimoduleFunctor e) :
    CollageHom (compositeCollage c).collage (compositeCollage c').collage :=
  (toHorizontalComposite c.toComposite c'.toComposite e he).collageMap
    (hc := isCocontinuousBilinear_bimodComposite c)
    (hc' := isCocontinuousBilinear_bimodComposite c')

section Functors

variable {f : M.toBimodCatB ⟶ M'.toBimodCatB} {g : N.toBimodCatB ⟶ N'.toBimodCatB}
  {q : Q.toBimodCatB ⟶ Q'.toBimodCatB}
  (e : ∀ (m : M.carrier) (n : N.carrier),
    q.toBimoduleFunctor.toFunctor.obj ((c.toComposite.functor.functor.obj m).obj n) ≅
      (c'.toComposite.functor.functor.obj (f.toBimoduleFunctor.toFunctor.obj m)).obj
        (g.toBimoduleFunctor.toFunctor.obj n))
  (he : TensorCat.IsInducedFunctorIso c.toComposite.functor c'.toComposite.functor
    f.toBimoduleFunctor g.toBimoduleFunctor q.toBimoduleFunctor e)

/-- Induced functors give a morphism of the centred collages of the composites with the morphisms
of the three functors as faces. -/
theorem exists_inducedHom
    (Km : CentredCollage.Hom (centeredCollage M) (centeredCollage M'))
    (Kn : CentredCollage.Hom (centeredCollage N) (centeredCollage N'))
    (Kq : CentredCollage.Hom (centeredCollage Q) (centeredCollage Q'))
    (hm : Km.hom = (TensModel.TensorCatBimodule.collageMap (bimod M.toBimodCatB)
      (bimod M'.toBimodCatB)).obj (toBimHom f))
    (hn : Kn.hom = (TensModel.TensorCatBimodule.collageMap (bimod N.toBimodCatB)
      (bimod N'.toBimodCatB)).obj (toBimHom g))
    (hq : Kq.hom = (TensModel.TensorCatBimodule.collageMap (bimod Q.toBimodCatB)
      (bimod Q'.toBimodCatB)).obj (toBimHom q))
    (hm₀ : HEq (Km.restrict sourcePoint) (CentredCollage.Hom.id (centralCollage C)))
    (hm₁ : HEq (Km.restrict targetPoint) (CentredCollage.Hom.id (centralCollage D)))
    (hn₀ : HEq (Kn.restrict sourcePoint) (CentredCollage.Hom.id (centralCollage D)))
    (hn₁ : HEq (Kn.restrict targetPoint) (CentredCollage.Hom.id (centralCollage E)))
    (hq₀ : HEq (Kq.restrict sourcePoint) (CentredCollage.Hom.id (centralCollage C)))
    (hq₁ : HEq (Kq.restrict targetPoint) (CentredCollage.Hom.id (centralCollage E))) :
    ∃ L : CentredCollage.Hom (compositeCollage c) (compositeCollage c'),
      L.hom = inducedCollageMap c c' e he ∧ HEq (L.restrict (faceMap 2)) Km ∧
        HEq (L.restrict (faceMap 0)) Kn ∧ HEq (L.restrict (faceMap 1)) Kq := by
  let F := inducedCollageMap c c' e he
  obtain ⟨L₂, e₂, k₂⟩ := CentredCollage.Hom.exists_heq (compositeCollage_first c)
    (compositeCollage_first c') (F.restrict (faceMap 2)) Km
    (((toHorizontalComposite c.toComposite c'.toComposite e he).collageMap_first).trans
      (heq_of_eq hm.symm))
  obtain ⟨L₀, e₀, k₀⟩ := CentredCollage.Hom.exists_heq (compositeCollage_second c)
    (compositeCollage_second c') (F.restrict (faceMap 0)) Kn
    (((toHorizontalComposite c.toComposite c'.toComposite e he).collageMap_second).trans
      (heq_of_eq hn.symm))
  obtain ⟨L₁, e₁, k₁⟩ := CentredCollage.Hom.exists_heq (compositeCollage_composed c)
    (compositeCollage_composed c') (F.restrict (faceMap 1)) Kq
    (((toHorizontalComposite c.toComposite c'.toComposite e he).collageMap_composed).trans
      (heq_of_eq hq.symm))
  have r₂ := fun p : Fin 1 →o Fin 2 ↦ CentredCollage.Hom.restrict_heq (compositeCollage_first c)
    (compositeCollage_first c') k₂ p
  have r₀ := fun p : Fin 1 →o Fin 2 ↦ CentredCollage.Hom.restrict_heq (compositeCollage_second c)
    (compositeCollage_second c') k₀ p
  have r₁ := fun p : Fin 1 →o Fin 2 ↦ CentredCollage.Hom.restrict_heq
    (compositeCollage_composed c)
    (compositeCollage_composed c') k₁ p
  obtain ⟨L, hL, l₂, l₀, l₁⟩ := CentredCollage.Hom.exists_of_faces F L₂ L₀ L₁ e₂ e₀ e₁
    (((r₁ _).trans hq₀).trans ((r₂ _).trans hm₀).symm)
    (((r₀ _).trans hn₀).trans ((r₂ _).trans hm₁).symm)
    (((r₁ _).trans hq₁).trans ((r₀ _).trans hn₁).symm)
  exact ⟨L, hL, l₂ ▸ k₂, l₀ ▸ k₀, l₁ ▸ k₁⟩

variable {f₁ : M.toBimodCatB ⟶ M'.toBimodCatB} {g₁ : N.toBimodCatB ⟶ N'.toBimodCatB}
  {q₁ : Q.toBimodCatB ⟶ Q'.toBimodCatB}
  (e' : ∀ (m : M.carrier) (n : N.carrier),
    q₁.toBimoduleFunctor.toFunctor.obj ((c.toComposite.functor.functor.obj m).obj n) ≅
      (c'.toComposite.functor.functor.obj (f₁.toBimoduleFunctor.toFunctor.obj m)).obj
        (g₁.toBimoduleFunctor.toFunctor.obj n))
  (he' : TensorCat.IsInducedFunctorIso c.toComposite.functor c'.toComposite.functor
    f₁.toBimoduleFunctor g₁.toBimoduleFunctor q₁.toBimoduleFunctor e')

/-- Transformations induced through the comparisons give an icon of the induced morphisms with the
three icons as faces and invertible components on the diagonal. -/
theorem exists_inducedIcon {α : f ⟶ f₁} {β : g ⟶ g₁} {γ : q ⟶ q₁}
    (hγ : ∀ (m : M.carrier) (n : N.carrier),
      γ.1.app ((c.toComposite.functor.functor.obj m).obj n) ≫ (e' m n).hom =
        (e m n).hom ≫
          (c'.toComposite.functor.functor.map (α.1.app m)).app
              (g.toBimoduleFunctor.toFunctor.obj n) ≫
            (c'.toComposite.functor.functor.obj (f₁.toBimoduleFunctor.toFunctor.obj m)).map
              (β.1.app n))
    {L L' : CentredCollage.Hom (compositeCollage c) (compositeCollage c')}
    (hL : L.hom = inducedCollageMap c c' e he) (hL' : L'.hom = inducedCollageMap c c' e' he')
    {Km Km' : CentredCollage.Hom (centeredCollage M) (centeredCollage M')}
    {Kn Kn' : CentredCollage.Hom (centeredCollage N) (centeredCollage N')}
    {Kq Kq' : CentredCollage.Hom (centeredCollage Q) (centeredCollage Q')}
    (lm : HEq (L.restrict (faceMap 2)) Km) (lm' : HEq (L'.restrict (faceMap 2)) Km')
    (ln : HEq (L.restrict (faceMap 0)) Kn) (ln' : HEq (L'.restrict (faceMap 0)) Kn')
    (lq : HEq (L.restrict (faceMap 1)) Kq) (lq' : HEq (L'.restrict (faceMap 1)) Kq')
    (ηm : Km ⟶ Km') (ηn : Kn ⟶ Kn') (ηq : Kq ⟶ Kq')
    (hm : HEq ηm.icon ((TensModel.TensorCatBimodule.collageMap (bimod M.toBimodCatB)
      (bimod M'.toBimodCatB)).map (toBimHomTransformation α)))
    (hn : HEq ηn.icon ((TensModel.TensorCatBimodule.collageMap (bimod N.toBimodCatB)
      (bimod N'.toBimodCatB)).map (toBimHomTransformation β)))
    (hq : HEq ηq.icon ((TensModel.TensorCatBimodule.collageMap (bimod Q.toBimodCatB)
      (bimod Q'.toBimodCatB)).map (toBimHomTransformation γ))) :
    ∃ v : L ⟶ L',
      HEq ((CentredCollage.Hom.restrictFunctor (faceMap 2)).map v) ηm ∧
        HEq ((CentredCollage.Hom.restrictFunctor (faceMap 0)).map v) ηn ∧
          HEq ((CentredCollage.Hom.restrictFunctor (faceMap 1)).map v) ηq ∧
            ∀ i X, IsIso ((v.icon.app i i le_rfl).app X) := by
  obtain ⟨_, l, r⟩ := L
  obtain ⟨_, l', r'⟩ := L'
  subst hL hL'
  obtain ⟨w, w₂, w₀, w₁, wd⟩ := TensModel.HorizontalComposite.exists_icon
    (hc := isCocontinuousBilinear_bimodComposite c)
    (hc' := isCocontinuousBilinear_bimodComposite c')
    (toHorizontalComposite c.toComposite c'.toComposite e he)
    (isHorizontalTransformation_of_comp_eq c.toComposite c'.toComposite e e' he he' hγ)
  obtain ⟨v₂, i₂, j₂⟩ := CentredCollage.Hom.exists_icon_heq (compositeCollage_first c)
    (compositeCollage_first c') lm lm' ηm ((CollageHom.restrictFunctor (faceMap 2)).map w)
    (w₂.trans hm.symm)
  obtain ⟨v₀, i₀, j₀⟩ := CentredCollage.Hom.exists_icon_heq (compositeCollage_second c)
    (compositeCollage_second c') ln ln' ηn ((CollageHom.restrictFunctor (faceMap 0)).map w)
    (w₀.trans hn.symm)
  obtain ⟨v₁, i₁, j₁⟩ := CentredCollage.Hom.exists_icon_heq (compositeCollage_composed c)
    (compositeCollage_composed c') lq lq' ηq ((CollageHom.restrictFunctor (faceMap 1)).map w)
    (w₁.trans hq.symm)
  obtain ⟨v, rfl⟩ := CentredCollage.Hom.exists_icon_of_faces w v₂ v₀ i₂ i₀
  exact ⟨v, (heq_of_eq (CentredCollage.Hom.hom_ext i₂.symm)).trans j₂,
    (heq_of_eq (CentredCollage.Hom.hom_ext i₀.symm)).trans j₀,
    (heq_of_eq (CentredCollage.Hom.hom_ext i₁.symm)).trans j₁, wd⟩

end Functors

end BraidedDualizability.BrTensModel

end
