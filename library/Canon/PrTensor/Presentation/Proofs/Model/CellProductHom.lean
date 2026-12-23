import Canon.PrTensor.Presentation.Proofs.Model.CellFunctorEnds
import Canon.PrTensor.Presentation.Proofs.Model.CellProduct
import Canon.PrTensor.Presentation.Proofs.Model.HomString
import Canon.PrTensor.Presentation.Proofs.Model.LevelHomProduct

/-!
# Pairs from products of bimodule functors

A product of cocontinuous bimodule functors is a string of length one over two points, running
between the edges of the two products of bimodule categories; on each colour it is the string of
the corresponding functor, and over both vertices it is degenerate. Products of transformations
are morphisms of these strings, identities on every end.

## Main definitions

* `BraidedDualizability.TensModel.FunctorProduct.moritaPair`: the string of a product of functors.
* `BraidedDualizability.TensModel.FunctorProduct.moritaPairMap`: its morphism for a product of
  transformations.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.TensModel

open BrTensModel.Universe

open Canon LevelCondition BrTensModel.Universe.TensorMoritaDiagram UnitVect

variable {k : Type u} [Field k]

namespace moritaCondition

variable {P : Type} [Preorder P] {A B C A' B' C' : Collage k P} {Φ : CollageProduct A B C}
  {Ψ : CollageProduct A' B' C'} {F : CollageHom A A'} {G : CollageHom B B'} {H : CollageHom C C'}
  (e : CollageProductHom Φ Ψ F G H) (hA : A.IsMoritaDiagram) (hB : B.IsMoritaDiagram)
  (hC : C.IsMoritaDiagram) (hΦ : ∀ i j h, IsDeligneKellyProduct k (Φ.functor i j h))
  (hA' : A'.IsMoritaDiagram) (hB' : B'.IsMoritaDiagram)
  (hC' : C'.IsMoritaDiagram) (hΨ : ∀ i j h, IsDeligneKellyProduct k (Ψ.functor i j h))
  (φ : ColourMap 1 2) (p : TwoPart) (hc : twoColour (φ.toFun (fullColour 1)) = some p)
  (hp : (partCollage A B C p).IsMoritaDiagram) (hp' : (partCollage A' B' C' p).IsMoritaDiagram)

include hc in
/-- The string of a product of morphisms, seen at one colour, is that of the morphism there. -/
theorem restrictStrings_homString_ofProductHom :
    (restrictStrings φ OrderHom.id OrderHom.id).obj
        (homString (ofProduct Φ hA hB hC hΦ) (ofProduct Ψ hA' hB' hC' hΨ)
          (LevelHom.ofProductHom e)) =
      homString (ofCollage _ hp) (ofCollage _ hp')
        (LevelHom.ofCollageHom (partHom F G H p)) :=
  (restrictStrings_homString (C := moritaCondition k) (L := ofProduct Φ hA hB hC hΦ)
    (L' := ofProduct Ψ hA' hB' hC' hΨ) _ φ OrderHom.id).trans
    (homString_congr (Subtype.ext (LevelHom.pullback_ofProduct φ p hc))
      (Subtype.ext (LevelHom.pullback_ofProduct φ p hc))
      (LevelHom.pullback_ofProductHom e φ p hc))

include hc in
/-- The string of a product of icons, seen at one colour, is that of the icon there. -/
theorem restrictStrings_map_ofProductIcon {F' : CollageHom A A'} {G' : CollageHom B B'}
    {H' : CollageHom C C'} {η : F ⟶ F'} {η' : G ⟶ G'} {ζ : H ⟶ H'}
    (e' : CollageProductHom Φ Ψ F' G' H')
    (he : ∀ {i j : P} (h : i ≤ j) (X : A.Cell i j h) (Y : B.Cell i j h),
      (e.iso h X Y).hom ≫ (ζ.app i j h).app (Φ.obj h X Y) =
        Ψ.map h ((η.app i j h).app X) ((η'.app i j h).app Y) ≫ (e'.iso h X Y).hom)
    (hη : LevelHom.IsIsoDiag (LevelHom.ofProductIcon e e' he))
    (hη' : LevelHom.IsIsoDiag (LevelHom.ofCollageHomFunctor.map (partIcon η η' ζ p))) :
    HEq ((restrictStrings φ OrderHom.id OrderHom.id).map
        (homStringMap (L := ofProduct Φ hA hB hC hΦ) (L' := ofProduct Ψ hA' hB' hC' hΨ)
          (LevelHom.ofProductIcon e e' he) hη))
      (homStringMap (L := ofCollage _ hp) (L' := ofCollage _ hp')
        (LevelHom.ofCollageHomFunctor.map (partIcon η η' ζ p)) hη') :=
  (restrictStrings_homStringMap (C := moritaCondition k) (L := ofProduct Φ hA hB hC hΦ)
    (L' := ofProduct Ψ hA' hB' hC' hΨ) (LevelHom.ofProductIcon e e' he) hη φ OrderHom.id).trans
    (homStringMap_congr (Subtype.ext (LevelHom.pullback_ofProduct φ p hc))
      (Subtype.ext (LevelHom.pullback_ofProduct φ p hc))
      (LevelHom.pullback_ofProductHom e φ p hc) (LevelHom.pullback_ofProductHom e' φ p hc)
      (LevelHom.pullback_ofProductIcon e φ p e' he hc) _ hη')

end moritaCondition

namespace FunctorProduct

open TensorCatBimodule (moritaFunctor isMoritaDiagram_collage collage_source collage_target
  collageMap collageMap_source collageMap_target isIsoDiag_collageMap)

variable {C C' P D D' Q : Canon.TensorCat.{u, u, u + 1} k}
  {eC : TensorCatProduct C C' P} {eD : TensorCatProduct D D' Q}
  {M N : Canon.TensorCatBimodule C D} {M' N' : Canon.TensorCatBimodule C' D'}
  {R S : Canon.TensorCatBimodule P Q}
  {eM : BimoduleProduct eC eD M M' R} {eN : BimoduleProduct eC eD N N' S}
  {F G : BimHom k C.carrier D.carrier M.carrier N.carrier}
  {F' G' : BimHom k C'.carrier D'.carrier M'.carrier N'.carrier}
  {H K : BimHom k P.carrier Q.carrier R.carrier S.carrier}
  (h : FunctorProduct eM eN F.obj F'.obj H.obj) (h' : FunctorProduct eM eN G.obj G'.obj K.obj)

/-- A product of bimodule functors as a string of length one over two points. -/
def moritaPair : (moritaStrings k).cat 2 1 1 :=
  homString eM.moritaPairLevel eN.moritaPairLevel (LevelHom.ofProductHom h.collageProductHom)

/-- On the first colour it is the string of the first functor. -/
theorem moritaPair_fst :
    ((moritaStrings k).restrGamma fstMap 1 1).obj h.moritaPair = (moritaFunctor M N).obj F :=
  moritaCondition.restrictStrings_homString_ofProductHom h.collageProductHom _ _ _ _ _ _ _ _
    (SegalGamma.colour fstMap) .fst twoColour_fstMap (isMoritaDiagram_collage M)
    (isMoritaDiagram_collage N)

/-- On the second colour it is the string of the second functor. -/
theorem moritaPair_snd :
    ((moritaStrings k).restrGamma sndMap 1 1).obj h.moritaPair = (moritaFunctor M' N').obj F' :=
  moritaCondition.restrictStrings_homString_ofProductHom h.collageProductHom _ _ _ _ _ _ _ _
    (SegalGamma.colour sndMap) .snd twoColour_sndMap (isMoritaDiagram_collage M')
    (isMoritaDiagram_collage N')

/-- On both colours together it is the string of the product functor. -/
theorem moritaPair_mul :
    ((moritaStrings k).restrGamma mulMap 1 1).obj h.moritaPair = (moritaFunctor R S).obj H :=
  moritaCondition.restrictStrings_homString_ofProductHom h.collageProductHom _ _ _ _ _ _ _ _
    (SegalGamma.colour mulMap) .both twoColour_mulMap (isMoritaDiagram_collage R)
    (isMoritaDiagram_collage S)

/-- It starts at the edge of the product of the source bimodules. -/
theorem moritaPair_source :
    ((moritaStrings k).restrB 2 1 (SimplexCategory.δ 1)).obj h.moritaPair = eM.moritaPair :=
  homString_source _

/-- It ends at the edge of the product of the target bimodules. -/
theorem moritaPair_target :
    ((moritaStrings k).restrB 2 1 (SimplexCategory.δ 0)).obj h.moritaPair = eN.moritaPair :=
  homString_target _

/-- Over the vertex `0` it is degenerate. -/
theorem moritaPair_left :
    ((moritaStrings k).restrA 2 (SimplexCategory.δ 1) 1).obj h.moritaPair =
      ((moritaStrings k).restrB 2 0 (SimplexCategory.σ 0)).obj
        (TensorCatProduct.moritaPair eC) := by
  refine (restrictStrings_homString (C := moritaCondition k) (L := eM.moritaPairLevel)
    (L' := eN.moritaPairLevel) _ (ColourMap.id 2) (SimplexCategory.δ 1).toOrderHom).trans ?_
  refine (homString_congr (L₀' := TensorCatProduct.moritaPairLevel eC)
    (L₁' := TensorCatProduct.moritaPairLevel eC) (F' := LevelHom.id _) ?_ ?_ ?_).trans
      ((homString_id _).trans (restrB_constString _ _).symm)
  · exact moritaCondition.pullback_ofProduct_id eM.collageProduct _ _ _ _ _ _ _ _ _
      (collage_source M) (collage_source M') (collage_source R) eM.collageProduct_source
  · exact moritaCondition.pullback_ofProduct_id eN.collageProduct _ _ _ _ _ _ _ _ _
      (collage_source N) (collage_source N') (collage_source S) eN.collageProduct_source
  · refine (LevelHom.pullback_id_ofProductHom _ _).trans
      (LevelHom.heq_ofProductHom_id (h.collageProductHom.restrict _) (collage_source M)
        (collage_source M') (collage_source R) (collage_source N) (collage_source N')
        (collage_source S) eM.collageProduct_source eN.collageProduct_source
        (collageMap_source M N F) (collageMap_source M' N' F') (collageMap_source R S H) ?_)
    intro i j hij X Y
    fin_cases i; fin_cases j
    exact heq_of_eq (h.collageProductHom_source X Y)

/-- Over the vertex `1` it is degenerate. -/
theorem moritaPair_right :
    ((moritaStrings k).restrA 2 (SimplexCategory.δ 0) 1).obj h.moritaPair =
      ((moritaStrings k).restrB 2 0 (SimplexCategory.σ 0)).obj
        (TensorCatProduct.moritaPair eD) := by
  refine (restrictStrings_homString (C := moritaCondition k) (L := eM.moritaPairLevel)
    (L' := eN.moritaPairLevel) _ (ColourMap.id 2) (SimplexCategory.δ 0).toOrderHom).trans ?_
  refine (homString_congr (L₀' := TensorCatProduct.moritaPairLevel eD)
    (L₁' := TensorCatProduct.moritaPairLevel eD) (F' := LevelHom.id _) ?_ ?_ ?_).trans
      ((homString_id _).trans (restrB_constString _ _).symm)
  · exact moritaCondition.pullback_ofProduct_id eM.collageProduct _ _ _ _ _ _ _ _ _
      (collage_target M) (collage_target M') (collage_target R) eM.collageProduct_target
  · exact moritaCondition.pullback_ofProduct_id eN.collageProduct _ _ _ _ _ _ _ _ _
      (collage_target N) (collage_target N') (collage_target S) eN.collageProduct_target
  · refine (LevelHom.pullback_id_ofProductHom _ _).trans
      (LevelHom.heq_ofProductHom_id (h.collageProductHom.restrict _) (collage_target M)
        (collage_target M') (collage_target R) (collage_target N) (collage_target N')
        (collage_target S) eM.collageProduct_target eN.collageProduct_target
        (collageMap_target M N F) (collageMap_target M' N' F') (collageMap_target R S H) ?_)
    intro i j hij X Y
    fin_cases i; fin_cases j
    exact heq_of_eq (h.collageProductHom_target X Y)

variable {η : F ⟶ G} {η' : F' ⟶ G'} {ζ : H ⟶ K}
  (hζ : h.IsExternalTransformation h' η.hom η'.hom ζ.hom)

/-- The icon of level diagrams of a product of transformations. -/
abbrev productIcon :
    LevelHom.ofProductHom h.collageProductHom ⟶ LevelHom.ofProductHom h'.collageProductHom :=
  LevelHom.ofProductIcon h.collageProductHom h'.collageProductHom
    fun l X Y ↦ h.collageProductHom_iso_comm h' hζ l X Y

/-- The diagonal components of `productIcon` are identities. -/
theorem cellApp_productIcon (U : Fin 2 → Bool) (i : Fin ((⦋1⦌ : SimplexCategory).len + 1))
    (hi : i ≤ i)
    (X : ((LevelData.ofProduct eM.collageProduct).collage U).Cell i i hi) :
    HEq (LevelHom.Icon.cellApp (h.productIcon h' hζ) U hi X)
      (𝟙 ((((LevelHom.ofProductHom h.collageProductHom).hom U).app i i hi).obj X)) := by
  revert X
  change ∀ X, HEq (((twoIcon ((collageMap M N).map η) ((collageMap M' N').map η')
      ((collageMap R S).map ζ) (twoColour U)).app i i hi).app X)
    (𝟙 (((twoHom ((collageMap M N).obj F) ((collageMap M' N').obj F') ((collageMap R S).obj H)
      (twoColour U)).app i i hi).obj X))
  generalize twoColour U = c
  obtain _ | _ | _ | _ := c
  · exact fun X ↦ HEq.rfl
  all_goals
    intro X
    fin_cases i <;> exact HEq.rfl

/-- So the icon is invertible on the diagonal. -/
theorem isIsoDiag_productIcon : LevelHom.IsIsoDiag (h.productIcon h' hζ) := fun U i X ↦ by
  revert X
  change ∀ X, IsIso (((twoIcon ((collageMap M N).map η) ((collageMap M' N').map η')
    ((collageMap R S).map ζ) (twoColour U)).app i i le_rfl).app X)
  generalize twoColour U = c
  obtain _ | _ | _ | _ := c
  · exact fun X ↦ inferInstanceAs (IsIso (𝟙 _))
  all_goals
    intro X
    fin_cases i <;> exact inferInstanceAs (IsIso (𝟙 _))

/-- A product of transformations as a morphism between the strings of two products of functors. -/
def moritaPairMap : h.moritaPair ⟶ h'.moritaPair :=
  homStringMap (L := eM.moritaPairLevel) (L' := eN.moritaPairLevel) (h.productIcon h' hζ)
    (h.isIsoDiag_productIcon h' hζ)

/-- On the first colour it is the first transformation. -/
theorem moritaPairMap_fst :
    HEq (((moritaStrings k).restrGamma fstMap 1 1).map (h.moritaPairMap h' hζ))
      ((moritaFunctor M N).map η) :=
  moritaCondition.restrictStrings_map_ofProductIcon h.collageProductHom _ _ _ _ _ _ _ _
    (SegalGamma.colour fstMap) .fst twoColour_fstMap (isMoritaDiagram_collage M)
    (isMoritaDiagram_collage N) h'.collageProductHom _ _ (isIsoDiag_collageMap M N η)

/-- On the second colour it is the second transformation. -/
theorem moritaPairMap_snd :
    HEq (((moritaStrings k).restrGamma sndMap 1 1).map (h.moritaPairMap h' hζ))
      ((moritaFunctor M' N').map η') :=
  moritaCondition.restrictStrings_map_ofProductIcon h.collageProductHom _ _ _ _ _ _ _ _
    (SegalGamma.colour sndMap) .snd twoColour_sndMap (isMoritaDiagram_collage M')
    (isMoritaDiagram_collage N') h'.collageProductHom _ _ (isIsoDiag_collageMap M' N' η')

/-- On both colours together it is the product transformation. -/
theorem moritaPairMap_mul :
    HEq (((moritaStrings k).restrGamma mulMap 1 1).map (h.moritaPairMap h' hζ))
      ((moritaFunctor R S).map ζ) :=
  moritaCondition.restrictStrings_map_ofProductIcon h.collageProductHom _ _ _ _ _ _ _ _
    (SegalGamma.colour mulMap) .both twoColour_mulMap (isMoritaDiagram_collage R)
    (isMoritaDiagram_collage S) h'.collageProductHom _ _ (isIsoDiag_collageMap R S ζ)

/-- It is the identity on all four ends. -/
theorem moritaPairMap_fixesEnds (i : Fin 2) :
    HEq (((moritaStrings k).restrA 2 (SimplexCategory.δ i) 1).map (h.moritaPairMap h' hζ))
        (𝟙 (((moritaStrings k).restrA 2 (SimplexCategory.δ i) 1).obj h.moritaPair)) ∧
      HEq (((moritaStrings k).restrB 2 1 (SimplexCategory.δ i)).map (h.moritaPairMap h' hζ))
        (𝟙 (((moritaStrings k).restrB 2 1 (SimplexCategory.δ i)).obj h.moritaPair)) := by
  fin_cases i <;> refine ⟨?_, ?_⟩
  · refine heq_stringIncl_map (C := moritaCondition k) _
      (h.moritaPair_right.trans h'.moritaPair_right.symm) ?_
    intro β γ l U a b hab X
    fin_cases β <;> fin_cases γ <;> (try exact absurd l (by decide))
    · exact HEq.rfl
    · fin_cases a; fin_cases b
      exact h.cellApp_productIcon h' hζ U _ _ X
    · exact HEq.rfl
  · refine heq_stringIncl_map (C := moritaCondition k) _
      (h.moritaPair_target.trans h'.moritaPair_target.symm) ?_
    intro β γ l U a b hab X
    fin_cases β; fin_cases γ
    exact HEq.rfl
  · refine heq_stringIncl_map (C := moritaCondition k) _
      (h.moritaPair_left.trans h'.moritaPair_left.symm) ?_
    intro β γ l U a b hab X
    fin_cases β <;> fin_cases γ <;> (try exact absurd l (by decide))
    · exact HEq.rfl
    · fin_cases a; fin_cases b
      exact h.cellApp_productIcon h' hζ U _ _ X
    · exact HEq.rfl
  · refine heq_stringIncl_map (C := moritaCondition k) _
      (h.moritaPair_source.trans h'.moritaPair_source.symm) ?_
    intro β γ l U a b hab X
    fin_cases β; fin_cases γ
    exact HEq.rfl

end FunctorProduct

end BraidedDualizability.TensModel

end
