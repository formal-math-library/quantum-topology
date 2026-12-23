import Canon.PrTensor.Presentation.Proofs.Model.CellFunctor
import Canon.PrTensor.Presentation.Proofs.Model.CellHorizontal
import Canon.PrTensor.Presentation.Proofs.Model.HomString
import Canon.PrTensor.Presentation.Proofs.Model.StringEdge

/-!
# Triangles and squares of the model

A balanced Deligne–Kelly product of presentable bimodule categories is the constant string at its
triangle collage; a horizontal composite of cocontinuous bimodule functors is the string of length
one of the map of triangle collages, and a horizontal transformation a morphism of these strings
fixing both triangles. The faces are the edges, strings and morphisms of the three inputs.

## Main definitions

* `BraidedDualizability.TensModel.BimoduleBalancedFunctor.moritaTriangle`: the triangle.
* `BraidedDualizability.TensModel.HorizontalComposite.moritaSquare`: the square.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.TensModel

open BrTensModel.Universe

open Canon

variable {k : Type u} [Field k]

namespace LevelHom

variable {P Q : Type} [Preorder P] [Preorder Q]

/-- Extensions of equal icons between equal collages are equal. -/
theorem heq_map_ofCollageHomFunctor {B₀ B₁ B₀' B₁' : Collage k P} (h₀ : B₀ = B₀') (h₁ : B₁ = B₁')
    {F G : CollageHom B₀ B₁} {F' G' : CollageHom B₀' B₁'} (hF : HEq F F') (hG : HEq G G')
    {η : F ⟶ G} {η' : F' ⟶ G'} (h : HEq η η') :
    HEq (ofCollageHomFunctor.map η) (ofCollageHomFunctor.map η') := by
  subst h₀ h₁
  cases eq_of_heq hF
  cases eq_of_heq hG
  cases eq_of_heq h
  rfl

/-- The extension of an icon restricts to that of the restricted icon. -/
theorem pullback_map_ofCollageHomFunctor {B B' : Collage k P} {F G : CollageHom B B'}
    (η : F ⟶ G) (f : Q →o P) :
    HEq ((pullbackFunctor (ColourMap.id 1) f).map (ofCollageHomFunctor.map η))
      (ofCollageHomFunctor.map ((CollageHom.restrictFunctor f).map η)) := by
  refine Icon.heq_of_app (LevelData.pullback_id_ofCollage B f)
    (LevelData.pullback_id_ofCollage B' f) (pullback_ofCollageHom F f) (pullback_ofCollageHom G f)
    fun S ↦ ?_
  change HEq ((CollageHom.restrictFunctor f).map (UnitVect.colourIcon η (S 0)))
    (UnitVect.colourIcon ((CollageHom.restrictFunctor f).map η) (S 0))
  cases S 0 <;> rfl

end LevelHom

namespace LevelCondition

variable {C : LevelCondition k} {m : ℕ} {P : Type} [Preorder P] {L L' : C.Obj m P}

/-- The morphism of strings of an icon is the identity at both ends. -/
theorem homStringMap_ends {F F' : LevelHom L.1 L'.1} (η : F ⟶ F') (hη : LevelHom.IsIsoDiag η)
    (i : Fin 2) :
    HEq ((restrictStrings (ColourMap.id m) OrderHom.id (SimplexCategory.δ i).toOrderHom).map
        (homStringMap η hη))
      (𝟙 ((restrictStrings (ColourMap.id m) OrderHom.id (SimplexCategory.δ i).toOrderHom).obj
        (homString L L' F))) := by
  fin_cases i
  · refine heq_stringIncl_map _ ((homString_target F).trans (homString_target F').symm) ?_
    intro β γ le S a b hab X
    fin_cases β; fin_cases γ
    exact HEq.rfl
  · refine heq_stringIncl_map _ ((homString_source F).trans (homString_source F').symm) ?_
    intro β γ le S a b hab X
    fin_cases β; fin_cases γ
    exact HEq.rfl

end LevelCondition

namespace moritaCondition

open LevelCondition

variable {P Q : Type} [Preorder P] [Preorder Q] {B B' : Collage k P} {X X' : Collage k Q}
  (hB : B.IsMoritaDiagram) (hB' : B'.IsMoritaDiagram) (hX : X.IsMoritaDiagram)
  (hX' : X'.IsMoritaDiagram) {f : Q →o P} (e : B.restrict f = X) (e' : B'.restrict f = X')

/-- The diagram of a collage restricts to that of a face. -/
theorem pullback_eq_of_restrict {B : Collage k P} {X : Collage k Q} (hB : B.IsMoritaDiagram)
    (hX : X.IsMoritaDiagram) {f : Q →o P} (e : B.restrict f = X) :
    (ofCollage B hB).pullback (ColourMap.id 1) f = ofCollage X hX := by
  subst e
  exact pullback_ofCollage B hB f hX

include e e'

/-- The string of a morphism of collages restricts to that of a face. -/
theorem restrict_homString {F : CollageHom B B'} {K : CollageHom X X'}
    (hK : HEq (F.restrict f) K) :
    (restrictStrings (C := moritaCondition k) (ColourMap.id 1) f OrderHom.id).obj
        (homString (ofCollage B hB) (ofCollage B' hB') (LevelHom.ofCollageHom F)) =
      homString (ofCollage X hX) (ofCollage X' hX') (LevelHom.ofCollageHom K) := by
  have hF : HEq ((LevelHom.ofCollageHom F).pullback (ColourMap.id 1) f)
      (LevelHom.ofCollageHom K) :=
    (LevelHom.pullback_ofCollageHom F f).trans (LevelHom.heq_ofCollageHom e e' hK)
  refine (restrictStrings_homString (C := moritaCondition k) (L := ofCollage B hB)
    (L' := ofCollage B' hB') (LevelHom.ofCollageHom F) (ColourMap.id 1) f).trans ?_
  exact homString_congr (L₀' := ofCollage X hX) (L₁' := ofCollage X' hX')
    (pullback_eq_of_restrict hB hX e) (pullback_eq_of_restrict hB' hX' e')
    (F' := LevelHom.ofCollageHom K) hF

/-- The morphism of strings of an icon of collages restricts to that of a face. -/
theorem restrict_map_homString {F G : CollageHom B B'} {K K₁ : CollageHom X X'}
    (hK : HEq (F.restrict f) K) (hK₁ : HEq (G.restrict f) K₁) {v : F ⟶ G} {w : K ⟶ K₁}
    (hw : HEq ((CollageHom.restrictFunctor f).map v) w)
    (hη : LevelHom.IsIsoDiag (LevelHom.ofCollageHomFunctor.map v))
    (hη' : LevelHom.IsIsoDiag (LevelHom.ofCollageHomFunctor.map w)) :
    HEq ((restrictStrings (C := moritaCondition k) (ColourMap.id 1) f OrderHom.id).map
        (homStringMap (L := ofCollage B hB) (L' := ofCollage B' hB')
          (LevelHom.ofCollageHomFunctor.map v) hη))
      (homStringMap (L := ofCollage X hX) (L' := ofCollage X' hX')
        (LevelHom.ofCollageHomFunctor.map w) hη') := by
  have hv : HEq ((LevelHom.pullbackFunctor (ColourMap.id 1) f).map
      (LevelHom.ofCollageHomFunctor.map v)) (LevelHom.ofCollageHomFunctor.map w) :=
    (LevelHom.pullback_map_ofCollageHomFunctor v f).trans
      (LevelHom.heq_map_ofCollageHomFunctor e e' hK hK₁ hw)
  refine (restrictStrings_homStringMap (C := moritaCondition k) (L := ofCollage B hB)
    (L' := ofCollage B' hB') (F := LevelHom.ofCollageHom F) (G := LevelHom.ofCollageHom G)
    (LevelHom.ofCollageHomFunctor.map v) hη (ColourMap.id 1) f).trans ?_
  exact homStringMap_congr (L₀' := ofCollage X hX) (L₁' := ofCollage X' hX')
    (pullback_eq_of_restrict hB hX e) (pullback_eq_of_restrict hB' hX' e')
    (F' := LevelHom.ofCollageHom K) (G' := LevelHom.ofCollageHom K₁)
    ((LevelHom.pullback_ofCollageHom F f).trans (LevelHom.heq_ofCollageHom e e' hK))
    ((LevelHom.pullback_ofCollageHom G f).trans (LevelHom.heq_ofCollageHom e e' hK₁))
    (η' := LevelHom.ofCollageHomFunctor.map w) hv (hη.pullback _ f) hη'

end moritaCondition

open LevelCondition

namespace BimoduleBalancedFunctor

variable {C D E : Canon.TensorCat.{u, u, u + 1} k}
  {M : Canon.TensorCatBimodule C D} {N : Canon.TensorCatBimodule D E}
  {R : Canon.TensorCatBimodule C E}
  (B : Canon.BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier R.carrier)
  (hB : B.toBalancedFunctor.IsBalancedDeligneKellyProduct)

/-- The diagram on a triangle of a balanced Deligne–Kelly product of bimodule categories. -/
def moritaLevel : (moritaCondition k).Obj 1 (Fin ((⦋2⦌ : SimplexCategory).len + 1)) :=
  moritaCondition.ofCollage (collage B hB.isCocontinuousBilinear)
    (isMoritaDiagram_collage B _ hB)

/-- The triangle of a balanced Deligne–Kelly product of bimodule categories. -/
def moritaTriangle : (moritaStrings k).cat 1 2 0 :=
  constString (moritaLevel B hB)

/-- The faces of the triangle are the edges of the three bimodule categories. -/
theorem moritaTriangle_faces :
    ((moritaStrings k).restrA 1 (SimplexCategory.δ 2) 0).obj (moritaTriangle B hB) =
        TensorCatBimodule.moritaEdge M ∧
      ((moritaStrings k).restrA 1 (SimplexCategory.δ 0) 0).obj (moritaTriangle B hB) =
        TensorCatBimodule.moritaEdge N ∧
      ((moritaStrings k).restrA 1 (SimplexCategory.δ 1) 0).obj (moritaTriangle B hB) =
        TensorCatBimodule.moritaEdge R :=
  ⟨(restrA_constString (SimplexCategory.δ 2) _).trans (congrArg constString
      (moritaCondition.pullback_eq_of_restrict (f := (SimplexCategory.δ 2).toOrderHom)
        (isMoritaDiagram_collage B _ hB) (TensorCatBimodule.isMoritaDiagram_collage M)
        (collage_first B _))),
    (restrA_constString (SimplexCategory.δ 0) _).trans (congrArg constString
      (moritaCondition.pullback_eq_of_restrict (f := (SimplexCategory.δ 0).toOrderHom)
        (isMoritaDiagram_collage B _ hB) (TensorCatBimodule.isMoritaDiagram_collage N)
        (collage_second B _))),
    (restrA_constString (SimplexCategory.δ 1) _).trans (congrArg constString
      (moritaCondition.pullback_eq_of_restrict (f := (SimplexCategory.δ 1).toOrderHom)
        (isMoritaDiagram_collage B _ hB) (TensorCatBimodule.isMoritaDiagram_collage R)
        (collage_composed B _)))⟩

end BimoduleBalancedFunctor

namespace HorizontalComposite

open BimoduleBalancedFunctor (isMoritaDiagram_collage collage_first collage_second collage_composed)

variable {C D E : Canon.TensorCat.{u, u, u + 1} k}
  {M M' : Canon.TensorCatBimodule C D} {N N' : Canon.TensorCatBimodule D E}
  {R R' : Canon.TensorCatBimodule C E}
  {B : Canon.BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier R.carrier}
  {B' : Canon.BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M'.carrier N'.carrier
    R'.carrier}
  {F F₁ : BimHom k C.carrier D.carrier M.carrier M'.carrier}
  {G G₁ : BimHom k D.carrier E.carrier N.carrier N'.carrier}
  {H H₁ : BimHom k C.carrier E.carrier R.carrier R'.carrier}
  (h : HorizontalComposite B B' F.obj G.obj H.obj)

/-- The string of a horizontal composite of bimodule functors. -/
def moritaSquare : (moritaStrings k).cat 1 2 1 :=
  homString (BimoduleBalancedFunctor.moritaLevel B h.source_universal)
    (BimoduleBalancedFunctor.moritaLevel B' h.target_universal)
    (LevelHom.ofCollageHom h.collageMap)

/-- The string of a horizontal composite has the two triangles at its ends and the strings of the
three functors as faces. -/
theorem moritaSquare_faces :
    ((moritaStrings k).restrB 1 2 (SimplexCategory.δ 1)).obj h.moritaSquare =
        BimoduleBalancedFunctor.moritaTriangle B h.source_universal ∧
      ((moritaStrings k).restrB 1 2 (SimplexCategory.δ 0)).obj h.moritaSquare =
        BimoduleBalancedFunctor.moritaTriangle B' h.target_universal ∧
      ((moritaStrings k).restrA 1 (SimplexCategory.δ 2) 1).obj h.moritaSquare =
        (TensorCatBimodule.moritaFunctor M M').obj F ∧
      ((moritaStrings k).restrA 1 (SimplexCategory.δ 0) 1).obj h.moritaSquare =
        (TensorCatBimodule.moritaFunctor N N').obj G ∧
      ((moritaStrings k).restrA 1 (SimplexCategory.δ 1) 1).obj h.moritaSquare =
        (TensorCatBimodule.moritaFunctor R R').obj H :=
  ⟨homString_source _, homString_target _,
    moritaCondition.restrict_homString (f := (SimplexCategory.δ 2).toOrderHom)
      (isMoritaDiagram_collage B _ h.source_universal)
      (isMoritaDiagram_collage B' _ h.target_universal)
      (TensorCatBimodule.isMoritaDiagram_collage M) (TensorCatBimodule.isMoritaDiagram_collage M')
      (collage_first B _) (collage_first B' _) h.collageMap_first,
    moritaCondition.restrict_homString (f := (SimplexCategory.δ 0).toOrderHom)
      (isMoritaDiagram_collage B _ h.source_universal)
      (isMoritaDiagram_collage B' _ h.target_universal)
      (TensorCatBimodule.isMoritaDiagram_collage N) (TensorCatBimodule.isMoritaDiagram_collage N')
      (collage_second B _) (collage_second B' _) h.collageMap_second,
    moritaCondition.restrict_homString (f := (SimplexCategory.δ 1).toOrderHom)
      (isMoritaDiagram_collage B _ h.source_universal)
      (isMoritaDiagram_collage B' _ h.target_universal)
      (TensorCatBimodule.isMoritaDiagram_collage R) (TensorCatBimodule.isMoritaDiagram_collage R')
      (collage_composed B _) (collage_composed B' _) h.collageMap_composed⟩

/-- A horizontal transformation gives a morphism of the strings, fixing the two triangles and with
those of the three transformations as faces. -/
theorem exists_moritaSquare_hom (h₁ : HorizontalComposite B B' F₁.obj G₁.obj H₁.obj)
    {η : F ⟶ F₁} {θ : G ⟶ G₁} {ζ : H ⟶ H₁}
    (ht : h.IsHorizontalTransformation h₁ η.hom θ.hom ζ.hom) :
    ∃ v : h.moritaSquare ⟶ h₁.moritaSquare,
      HEq (((moritaStrings k).restrA 1 (SimplexCategory.δ 2) 1).map v)
          ((TensorCatBimodule.moritaFunctor M M').map η) ∧
        HEq (((moritaStrings k).restrA 1 (SimplexCategory.δ 0) 1).map v)
          ((TensorCatBimodule.moritaFunctor N N').map θ) ∧
        HEq (((moritaStrings k).restrA 1 (SimplexCategory.δ 1) 1).map v)
          ((TensorCatBimodule.moritaFunctor R R').map ζ) ∧
        ∀ i : Fin 2, HEq (((moritaStrings k).restrB 1 2 (SimplexCategory.δ i)).map v)
          (𝟙 (((moritaStrings k).restrB 1 2 (SimplexCategory.δ i)).obj h.moritaSquare)) := by
  obtain ⟨v, v₁, v₂, v₃, hv⟩ := exists_icon (hc := h.source_universal.isCocontinuousBilinear)
    (hc' := h.target_universal.isCocontinuousBilinear) h ht
  have hη : LevelHom.IsIsoDiag (LevelHom.ofCollageHomFunctor.map v) :=
    moritaCondition.isIsoDiag_of_component
      (L := BimoduleBalancedFunctor.moritaLevel B h.source_universal)
      (L' := BimoduleBalancedFunctor.moritaLevel B' h.target_universal)
      (LevelHom.ofCollageHomFunctor.map v) hv
  refine ⟨homStringMap (L := BimoduleBalancedFunctor.moritaLevel B h.source_universal)
      (L' := BimoduleBalancedFunctor.moritaLevel B' h.target_universal)
      (LevelHom.ofCollageHomFunctor.map v) hη,
    moritaCondition.restrict_map_homString (f := (SimplexCategory.δ 2).toOrderHom)
      (isMoritaDiagram_collage B _ h.source_universal)
      (isMoritaDiagram_collage B' _ h.target_universal)
      (TensorCatBimodule.isMoritaDiagram_collage M) (TensorCatBimodule.isMoritaDiagram_collage M')
      (collage_first B _) (collage_first B' _) h.collageMap_first
      h₁.collageMap_first v₁ hη _,
    moritaCondition.restrict_map_homString (f := (SimplexCategory.δ 0).toOrderHom)
      (isMoritaDiagram_collage B _ h.source_universal)
      (isMoritaDiagram_collage B' _ h.target_universal)
      (TensorCatBimodule.isMoritaDiagram_collage N) (TensorCatBimodule.isMoritaDiagram_collage N')
      (collage_second B _) (collage_second B' _) h.collageMap_second
      h₁.collageMap_second v₂ hη _,
    moritaCondition.restrict_map_homString (f := (SimplexCategory.δ 1).toOrderHom)
      (isMoritaDiagram_collage B _ h.source_universal)
      (isMoritaDiagram_collage B' _ h.target_universal)
      (TensorCatBimodule.isMoritaDiagram_collage R) (TensorCatBimodule.isMoritaDiagram_collage R')
      (collage_composed B _) (collage_composed B' _) h.collageMap_composed
      h₁.collageMap_composed v₃ hη _,
    fun i ↦ homStringMap_ends (C := moritaCondition k) (m := 1)
      (L := BimoduleBalancedFunctor.moritaLevel B h.source_universal)
      (L' := BimoduleBalancedFunctor.moritaLevel B' h.target_universal)
      (F := LevelHom.ofCollageHom h.collageMap) (F' := LevelHom.ofCollageHom h₁.collageMap)
      (LevelHom.ofCollageHomFunctor.map v) hη i⟩

end HorizontalComposite

end BraidedDualizability.TensModel

end
