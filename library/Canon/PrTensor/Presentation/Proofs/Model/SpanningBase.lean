import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.Existence
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.Extension
import Canon.Other.Proofs.Lemmas.Category.CocontinuousLinear

/-!
# Spanning functors into presentable linear categories

The values of a functor span a presentable linear category when, through every cocontinuous linear
functor, morphisms out of an object are detected by the morphisms into that object from the values.
The pure tensors of a Deligne–Kelly product span, as do their composites with spanning functors.

## Main definitions

* `BraidedDualizability.TensModel.IsSpanningBase`: the values of a functor span.

## Main results

* `BraidedDualizability.TensModel.IsSpanningBase.hom_ext₂`: detection in two variables;
* `BraidedDualizability.TensModel.isSpanningBase_uncurry`: pure tensors span.
-/

universe v₁ v₂ u₁ u₂ u

open CategoryTheory Limits

namespace BraidedDualizability.TensModel

open Canon

variable (k : Type u) [Field k] {E : Type u₁} [Category.{v₁} E] {P : Type (u + 1)}
  [Category.{u} P] [Preadditive P] [Linear k P]

/-- The values of `b` span: through every cocontinuous linear functor, morphisms out of an object
are known on the morphisms into it from the values. -/
def IsSpanningBase (b : E ⥤ P) : Prop :=
  ∀ (A : Type (u + 1)) [Category.{u} A] [Preadditive A] [Linear k A] (G : P ⥤ A),
    IsCocontinuousLinear k G → ∀ {Z : P} {W : A} (f g : G.obj Z ⟶ W),
      (∀ (x : E) (a : b.obj x ⟶ Z), G.map a ≫ f = G.map a ≫ g) → f = g

variable {k} {b : E ⥤ P}

/-- Morphisms out of an object in the image of a cocontinuous linear functor are known on the
values of a spanning functor. -/
theorem IsSpanningBase.hom_ext (hb : IsSpanningBase k b) {A : Type (u + 1)} [Category.{u} A]
    [Preadditive A] [Linear k A] {G : P ⥤ A} (hG : IsCocontinuousLinear k G) {Z : P} {W : A}
    {f g : G.obj Z ⟶ W} (h : ∀ (x : E) (a : b.obj x ⟶ Z), G.map a ≫ f = G.map a ≫ g) : f = g :=
  hb A G hG f g h

/-- Morphisms out of a value of a bifunctor are known on the values of two spanning functors. -/
theorem IsSpanningBase.hom_ext₂ (hb : IsSpanningBase k b) {E' : Type u₂} [Category.{v₂} E']
    {P' : Type (u + 1)} [Category.{u} P'] [Preadditive P'] [Linear k P'] {b' : E' ⥤ P'}
    (hb' : IsSpanningBase k b') {A : Type (u + 1)} [Category.{u} A] [Preadditive A] [Linear k A]
    {T : P ⥤ P' ⥤ A} (hT : ∀ Z, IsCocontinuousLinear k (T.obj Z))
    (hT' : ∀ Z', IsCocontinuousLinear k (T.flip.obj Z')) {Z : P} {Z' : P'} {W : A}
    {f g : (T.obj Z).obj Z' ⟶ W}
    (h : ∀ (x : E) (a : b.obj x ⟶ Z) (y : E') (a' : b'.obj y ⟶ Z'),
      (T.map a).app (b'.obj y) ≫ (T.obj Z).map a' ≫ f =
        (T.map a).app (b'.obj y) ≫ (T.obj Z).map a' ≫ g) : f = g :=
  hb'.hom_ext (hT Z) fun y a' ↦ hb.hom_ext (hT' (b'.obj y)) fun x a ↦ h x a y a'

/-- An essentially surjective functor spans. -/
theorem isSpanningBase_of_essSurj [b.EssSurj] : IsSpanningBase k b := fun _ _ _ _ G _ Z _ _ _ h ↦
  (cancel_epi (G.map (b.objObjPreimageIso Z).hom)).1 (h _ _)

omit [Preadditive P] in
/-- Morphisms out of an object in the image of a cocontinuous functor are known on a small dense
subcategory. -/
theorem hom_ext_of_isDense {ℬ : Type u} [SmallCategory ℬ] (K : ℬ ⥤ P) [K.IsDense]
    {A : Type u₂} [Category.{v₂} A] (F : P ⥤ A) [PreservesColimitsOfSize.{u, u} F] {Z : P} {W : A}
    {f g : F.obj Z ⟶ W} (h : ∀ (x : ℬ) (p : K.obj x ⟶ Z), F.map p ≫ f = F.map p ≫ g) : f = g :=
  (isColimitOfPreserves F (K.denseAt Z)).hom_ext fun a ↦ h a.left _

variable {C D : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C]
  [IsLocallyPresentable.{u} C] [Category.{u} D] [Preadditive D] [Linear k D]
  [IsLocallyPresentable.{u} D]

/-- The pure tensors of a Deligne–Kelly product span. -/
theorem isSpanningBase_uncurry {T : C ⥤ D ⥤ P} (h : IsDeligneKellyProduct k T) :
    IsSpanningBase k (Functor.uncurry.obj T) := fun A _ _ _ F hF Z W f g hfg ↦ by
  have := h.isLocallyPresentable
  have := hasColimitsOfSize_of_isLocallyPresentable C
  have := hasColimitsOfSize_of_isLocallyPresentable D
  have := hasColimitsOfSize_of_isLocallyPresentable P
  obtain ⟨κ, _, _, ℬ, _, j, _, _, _, hj⟩ := exists_dense_generator D
  obtain ⟨_, _, _, 𝒜, _, i, _, _, _, -⟩ := exists_dense_generator C
  have := ContinuousLinear.isRightAdjoint_ι k j (C := C) hj
  have := ContinuousLinear.isLocallyPresentable k j (C := C) hj
  have := hasColimitsOfSize_of_isLocallyPresentable (ContinuousLinear.Product k j C)
  have := ContinuousLinear.isDense_generators k j i
  obtain ⟨G, hG, ⟨e'⟩⟩ :=
    h.exists_functor _ (ContinuousLinear.isCocontinuousBilinear_pureTensor k j (C := C))
  obtain ⟨H, hH, ⟨e⟩⟩ :=
    ContinuousLinear.exists_factorization (j := j) (i := i) h.isCocontinuousBilinear
  obtain ⟨u, -, -⟩ := h.existsUnique_natIso (G' := 𝟭 P) (hG.comp hH)
    ⟨inferInstance, inferInstance, inferInstance⟩
    (Functor.isoWhiskerRight e' ((Functor.whiskeringRight D _ P).obj H) ≪≫ e)
  have := hF.preservesColimits
  have := hH.preservesColimits
  refine (cancel_epi (F.map (u.hom.app Z))).1
    (hom_ext_of_isDense (ContinuousLinear.generators k j i) (H ⋙ F) fun x p ↦ ?_)
  have q := hfg (i.obj x.1, j.obj x.2)
    ((e.inv.app (i.obj x.1)).app (j.obj x.2) ≫ H.map p ≫ u.hom.app Z)
  simp only [Functor.map_comp, Category.assoc] at q
  exact (cancel_epi (F.map ((e.app (i.obj x.1)).app (j.obj x.2)).inv)).1 q

end BraidedDualizability.TensModel
