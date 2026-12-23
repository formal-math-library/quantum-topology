import Canon.PrTensor.Presentation.Proofs.Model.Interchange
import Canon.PrTensor.Presentation.Proofs.Model.Level

/-!
# Bifunctors on two bases indexed by the whole of a splitting

When the pairs of objects of two bases are indexed by a third category, as tuples on a splitting
of colours are pairs of tuples on its parts, transformations of cocontinuous bifunctors are known
there and isomorphisms may be given there.

## Main results

* `BraidedDualizability.TensModel.IsBase.pair_app_eq`: natural families are known there.
* `BraidedDualizability.TensModel.IsBase.exists_pairIso`: isomorphisms extend from there.
-/

open CategoryTheory
open scoped CategoryTheory.Prod

namespace BraidedDualizability.TensModel

open Canon

universe u v v₁ v₂ w u₁ u₂

variable {k : Type u} [Field k] {E : Type w} [Category.{v} E] {E₁ : Type u₁} [Category.{v₁} E₁]
  {E₂ : Type u₂} [Category.{v₂} E₂] {X₁ X₂ L : Type (u + 1)}
  [Category.{u} X₁] [Preadditive X₁] [Linear k X₁] [Category.{u} X₂] [Preadditive X₂] [Linear k X₂]
  [Category.{u} L] [Preadditive L] [Linear k L] [IsLocallyPresentable.{u} L]
  {b₁ : E₁ ⥤ X₁} {b₂ : E₂ ⥤ X₂}

namespace IsBase

/-- Natural families between two cocontinuous functors of a pair agree if they agree on the pairs
of two bases indexed along an essentially surjective functor. -/
theorem pair_app_eq (h₁ : IsBase k b₁) (h₂ : IsBase k b₂) (R : E ⥤ E₁ × E₂) [R.EssSurj]
    {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] {Φ : X₁ ⥤ X₂ ⥤ M}
    (hΦ : IsCocontinuousBilinear k Φ) {G : M ⥤ L} (hG : IsCocontinuousLinear k G)
    {Y₁ Y₂ : Type (u + 1)} [Category.{u} Y₁] [Preadditive Y₁] [Linear k Y₁] [Category.{u} Y₂]
    [Preadditive Y₂] [Linear k Y₂] {F₁ : X₁ ⥤ Y₁} (hF₁ : IsCocontinuousLinear k F₁)
    {F₂ : X₂ ⥤ Y₂} (hF₂ : IsCocontinuousLinear k F₂) {V : Y₁ ⥤ Y₂ ⥤ L}
    (hV : IsCocontinuousBilinear k V)
    (a a' : ∀ X Y, G.obj ((Φ.obj X).obj Y) ⟶ (V.obj (F₁.obj X)).obj (F₂.obj Y))
    (ha : ∀ {X X'} (f : X ⟶ X') {Y Y'} (g : Y ⟶ Y'),
      G.map (bimap Φ f g) ≫ a X' Y' = a X Y ≫ bimap V (F₁.map f) (F₂.map g))
    (ha' : ∀ {X X'} (f : X ⟶ X') {Y Y'} (g : Y ⟶ Y'),
      G.map (bimap Φ f g) ≫ a' X' Y' = a' X Y ≫ bimap V (F₁.map f) (F₂.map g))
    (h : ∀ e, a (b₁.obj (R.obj e).1) (b₂.obj (R.obj e).2) =
      a' (b₁.obj (R.obj e).1) (b₂.obj (R.obj e).2)) (X : X₁) (Y : X₂) : a X Y = a' X Y := by
  have hpairs : ∀ x y, a (b₁.obj x) (b₂.obj y) = a' (b₁.obj x) (b₂.obj y) := fun x y ↦ by
    let r := R.objObjPreimageIso (x, y)
    have : IsIso r.hom.1 := ((CategoryTheory.Prod.fst _ _).mapIso r).isIso_hom
    have : IsIso r.hom.2 := ((CategoryTheory.Prod.snd _ _).mapIso r).isIso_hom
    have : IsIso (bimap Φ (b₁.map r.hom.1) (b₂.map r.hom.2)) := by
      unfold bimap
      infer_instance
    rw [← cancel_epi (G.map (bimap Φ (b₁.map r.hom.1) (b₂.map r.hom.2))), ha, ha', h]
  refine h₁.app_eq ((hΦ.cocontinuousLinear_right Y).comp hG)
    (hF₁.comp (hV.cocontinuousLinear_right _)) (a · Y) (a' · Y) (fun f ↦ ?_) (fun f ↦ ?_)
    (fun x ↦ ?_) X
  · simpa [bimap] using ha f (𝟙 Y)
  · simpa [bimap] using ha' f (𝟙 Y)
  refine h₂.app_eq ((hΦ.cocontinuousLinear_left _).comp hG)
    (hF₂.comp (hV.cocontinuousLinear_left _)) (a _) (a' _) (fun g ↦ ?_) (fun g ↦ ?_) (hpairs x) Y
  · simpa [bimap] using ha (𝟙 (b₁.obj x)) g
  · simpa [bimap] using ha' (𝟙 (b₁.obj x)) g

/-- An isomorphism between the values of two cocontinuous bifunctors on the pairs of two bases
indexed along an equivalence extends. -/
theorem exists_pairIso (h₁ : IsBase k b₁) (h₂ : IsBase k b₂) (R : E ⥤ E₁ × E₂) [R.IsEquivalence]
    {T T' : X₁ ⥤ X₂ ⥤ L} (hT : IsCocontinuousBilinear k T) (hT' : IsCocontinuousBilinear k T')
    (η : ∀ e, (T.obj (b₁.obj (R.obj e).1)).obj (b₂.obj (R.obj e).2) ≅
      (T'.obj (b₁.obj (R.obj e).1)).obj (b₂.obj (R.obj e).2))
    (hη : ∀ {e e'} (f : e ⟶ e'),
      bimap T (b₁.map (R.map f).1) (b₂.map (R.map f).2) ≫ (η e').hom =
        (η e).hom ≫ bimap T' (b₁.map (R.map f).1) (b₂.map (R.map f).2)) :
    ∃ φ : T ≅ T', ∀ e,
      (φ.hom.app (b₁.obj (R.obj e).1)).app (b₂.obj (R.obj e).2) = (η e).hom := by
  let i : R ⋙ (b₁.prod b₂ ⋙ Functor.uncurry.obj T) ≅
      R ⋙ (b₁.prod b₂ ⋙ Functor.uncurry.obj T') :=
    NatIso.ofComponents η fun f ↦ hη f
  let j := ((Functor.whiskeringLeft E (E₁ × E₂) L).obj R).preimageIso i
  have hj : ∀ e, j.hom.app (R.obj e) = (η e).hom := fun e ↦
    congr_app (((Functor.whiskeringLeft E (E₁ × E₂) L).obj R).map_preimage i.hom) e
  let t : restrictBoth T b₁ b₂ ≅ restrictBoth T' b₁ b₂ :=
    NatIso.ofComponents (fun x ↦ NatIso.ofComponents (fun y ↦ j.app (x, y)) fun {y y'} g ↦ by
        simpa [bimap] using j.hom.naturality ((𝟙 x, g) : (x, y) ⟶ (x, y')))
      fun {x x'} f ↦ NatTrans.ext (funext fun y ↦ by
        simpa [bimap] using j.hom.naturality ((f, 𝟙 y) : (x, y) ⟶ (x', y)))
  obtain ⟨φ, hφ⟩ := exists_restrictBoth_natIso h₁ h₂ hT hT' t
  exact ⟨φ, fun e ↦ (hφ _ _).trans (hj e)⟩

end IsBase

end BraidedDualizability.TensModel
