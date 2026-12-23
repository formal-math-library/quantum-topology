import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.Existence
import Canon.PrTensor.Presentation.Proofs.Model.BalancedTransport
import Canon.PrTensor.Presentation.Proofs.Model.Base
import Canon.PrTensor.Presentation.Proofs.Model.Code

/-!
# Coded Deligne–Kelly products

A Deligne–Kelly product followed by a linear equivalence is a Deligne–Kelly product, so the
categories of two codes have one whose target is again the category of a code.

## Main results

* `BraidedDualizability.TensModel.isDeligneKellyProduct_comp_equivalence`: transport of products;
* `BraidedDualizability.TensModel.exists_codedProduct`: coded products exist.
-/

noncomputable section

open CategoryTheory Limits

namespace BraidedDualizability.TensModel

open Canon

universe u u₁ u₂

variable {k : Type u} [Field k]

/-- A Deligne–Kelly product followed by a linear equivalence is a Deligne–Kelly product. -/
theorem isDeligneKellyProduct_comp_equivalence {C : Type u₁} [Category.{u} C] [Preadditive C]
    [Linear k C] {D : Type u₂} [Category.{u} D] [Preadditive D] [Linear k D]
    {P P' : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P] [Category.{u} P']
    [Preadditive P'] [Linear k P'] {T : C ⥤ D ⥤ P} (h : IsDeligneKellyProduct k T)
    (G : P ⥤ P') [G.IsEquivalence] (hG : IsCocontinuousLinear k G) :
    IsDeligneKellyProduct k (T ⋙ (Functor.whiskeringRight D P P').obj G) where
  isLocallyPresentable := by
    have := h.isLocallyPresentable
    exact G.asEquivalence.isLocallyPresentable
  isCocontinuousBilinear := h.isCocontinuousBilinear.comp k hG
  isEquivalence L _ _ _ _ := by
    have := h.isEquivalence L
    let Φ : CocontinuousLinearFunctor k P' L ⥤ CocontinuousLinearFunctor k P L :=
      ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ (Functor.whiskeringLeft P P' L).obj G)
        fun H ↦ hG.comp H.property
    have : Φ.IsEquivalence := isEquivalence_lift ((Functor.whiskeringLeft P P' L).obj G)
      (cocontinuousLinearFunctors k P' L) (cocontinuousLinearFunctors k P L)
      (fun _ hH ↦ hG.comp hH) fun H K hK e ↦
        isCocontinuousLinear_of_equivalence_comp hG (IsCocontinuousLinear.of_iso hK e.symm)
    have : Φ.core.IsEquivalence := inferInstanceAs Φ.asEquivalence.core.functor.IsEquivalence
    let φ : (Φ ⋙ h.isCocontinuousBilinear.postcomp k L) ≅
        (h.isCocontinuousBilinear.comp k hG).postcomp k L :=
      NatIso.ofComponents (fun _ ↦ Iso.refl _)
        fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm
    exact Functor.isEquivalence_of_iso
      (NatIso.ofComponents (fun H ↦ Groupoid.isoEquivHom _ _ |>.symm ⟨φ.app H.of⟩)
        (fun {H H'} f ↦ CoreHom.ext (Iso.ext (φ.hom.naturality f.iso.hom))) :
        Φ.core ⋙ (h.isCocontinuousBilinear.postcomp k L).core ≅
          ((h.isCocontinuousBilinear.comp k hG).postcomp k L).core)

/-- The categories of two codes have a coded Deligne–Kelly product, whose pure tensors form a
base. -/
theorem exists_codedProduct (A B : PrCode k) :
    ∃ (C : PrCode k) (p : A.Obj × B.Obj ⥤ C.Obj),
      IsDeligneKellyProduct k (Functor.curry.obj p) ∧ IsBase k p := by
  obtain ⟨P, _, _, _, _, T, hT, -⟩ :=
    exists_isDeligneKellyProduct.{u, u + 1, u + 1, u + 1} k A.Obj B.Obj
  obtain ⟨C, e, he⟩ := PrCode.exists_equivalence k P
  have := he.additive
  have := he.linear
  have he' : IsCocontinuousLinear k e.inverse :=
    ⟨e.inverse_additive, inferInstance, inferInstance⟩
  let T' := T ⋙ (Functor.whiskeringRight B.Obj P C.Obj).obj e.inverse
  have h' : IsDeligneKellyProduct k (Functor.curry.obj (Functor.uncurry.obj T')) :=
    (isDeligneKellyProduct_comp_equivalence hT e.inverse he').of_iso
      (Functor.currying.unitIso.app T')
  exact ⟨C, Functor.uncurry.obj T', h', isBase_pairs h'⟩

end BraidedDualizability.TensModel
