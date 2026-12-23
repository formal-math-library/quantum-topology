import Canon.PrTensor.Presentation.Proofs.Model4.Assembly.CenteredTriangle
import Canon.PrTensor.Presentation.Proofs.Model4.Assembly.StrictComposition

/-!
# Comparisons of composites of centered bimodule functors are associative

The comparison of the morphism of planes of a composite of two centered bimodule functors with the
composite of their morphisms of planes is associative.

## Main results

* `BraidedDualizability.TensModel.TensorCatBimodule.collageMapComp_assoc`: for morphisms of edges.
* `BraidedDualizability.BrTensModel.CentredCollage.Hom.toPlaneHomComp_assoc`: for morphisms of
  planes.
* `BraidedDualizability.BrTensModel.centeredHomComp_assoc`: for centered functors.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Bicategory Simplicial
open Canon Canon.Bridge.PrTensorCells

namespace BraidedDualizability

universe u

namespace TensModel.TensorCatBimodule

variable {k : Type u} [Field k] {S T : Canon.TensorCat.{u, u, u + 1} k}
  {M N R R' : Canon.TensorCatBimodule S T}

/-- The comparisons of codes of composites are associative. -/
theorem codeMapComp_assoc (F : BimHom k S.carrier T.carrier M.carrier N.carrier)
    (G : BimHom k S.carrier T.carrier N.carrier R.carrier)
    (H : BimHom k S.carrier T.carrier R.carrier R'.carrier) (X : (code M).Obj) :
    ((codeMap R R').obj H).obj.toFunctor.map ((codeMapComp M N R F G).hom.hom.toNatTrans.app X) ≫
        (codeMapComp M R R' (F.comp G) H).hom.hom.toNatTrans.app X =
      (codeMapComp N R R' G H).hom.hom.toNatTrans.app
          (((codeMap M N).obj F).obj.toFunctor.obj X) ≫
        (codeMapComp M N R' F (G.comp H)).hom.hom.toNatTrans.app X := by
  rw [codeMapComp_hom_app, codeMapComp_hom_app, codeMapComp_hom_app, codeMapComp_hom_app]
  change (encode R').toFunctor.map (H.obj.toFunctor.map ((decode R).toFunctor.map
      ((encode R).toFunctor.map (G.obj.toFunctor.map _)))) ≫ (encode R').toFunctor.map _ =
    (encode R').toFunctor.map _ ≫
      (encode R').toFunctor.map (H.obj.toFunctor.map (G.obj.toFunctor.map _))
  exact ((encode R').toFunctor.map_comp _ _).symm.trans
    ((congrArg (encode R').toFunctor.map ((H.obj.toFunctor.map_comp _ _).symm.trans
      ((congrArg H.obj.toFunctor.map ((encodeDecodeIso R).hom.toNatTrans.naturality
        (G.obj.toFunctor.map ((encodeDecodeIso N).hom.toNatTrans.app
          (F.obj.toFunctor.obj ((decode M).toFunctor.obj X)))))).trans
        (H.obj.toFunctor.map_comp _ _)))).trans ((encode R').toFunctor.map_comp _ _))

/-- The comparisons of composites of morphisms of edges are associative, up to a given equality of
the composites of three functors. -/
theorem collageMapComp_assoc (F : BimHom k S.carrier T.carrier M.carrier N.carrier)
    (G : BimHom k S.carrier T.carrier N.carrier R.carrier)
    (H : BimHom k S.carrier T.carrier R.carrier R'.carrier)
    (E : F.comp (G.comp H) = (F.comp G).comp H) (i j : Fin (1 + 1)) (h : i ≤ j)
    (X : (collage M).Cell i j h) :
    (((collageMap R R').obj H).app i j h).map
          (((collageMapComp M N R F G).hom.app i j h).app X) ≫
        ((collageMapComp M R R' (F.comp G) H).hom.app i j h).app X =
      ((collageMapComp N R R' G H).hom.app i j h).app
          ((((collageMap M N).obj F).app i j h).obj X) ≫
        ((collageMapComp M N R' F (G.comp H)).hom.app i j h).app X ≫
          eqToHom (congrArg (fun V ↦ (((collageMap M R').obj V).app i j h).obj X) E) := by
  have key : ∀ {M N R : Canon.TensorCatBimodule S T}
      (F : BimHom k S.carrier T.carrier M.carrier N.carrier)
      (G : BimHom k S.carrier T.carrier N.carrier R.carrier) (i : Fin (1 + 1))
      (X : (collage M).Cell i i le_rfl),
      HEq (((collageMapComp M N R F G).hom.app i i le_rfl).app X) (𝟙 X) := fun F G i X ↦ by
    fin_cases i
    · exact heq_of_eq (congrArg (fun v ↦ v.app X) (collageMapComp_source F G))
    · exact heq_of_eq (congrArg (fun v ↦ v.app X) (collageMapComp_target F G))
  fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
  · exact congrArg₂ (fun u v ↦ u ≫ v)
      ((eq_of_heq (key F G 0 X)).trans (eq_of_heq (key G H 0 X)).symm)
      ((eq_of_heq (key (F.comp G) H 0 X)).trans ((Category.comp_id _).trans
        (eq_of_heq (key F (G.comp H) 0 X))).symm)
  · exact (congrArg₂ (fun u v ↦ (((codeMap R R').obj H).obj.toFunctor).map (u.app X) ≫ v.app X)
      (collageMapComp_edge F G) (collageMapComp_edge (F.comp G) H)).trans
        ((codeMapComp_assoc F G H X).trans (congrArg₂ (fun u v ↦ u.app _ ≫ v.app X)
          (collageMapComp_edge G H) (collageMapComp_edge F (G.comp H))).symm) |>.trans
            (congrArg (_ ≫ ·) (Category.comp_id _).symm)
  · exact congrArg₂ (fun u v ↦ u ≫ v)
      ((eq_of_heq (key F G 1 X)).trans (eq_of_heq (key G H 1 X)).symm)
      ((eq_of_heq (key (F.comp G) H 1 X)).trans ((Category.comp_id _).trans
        (eq_of_heq (key F (G.comp H) 1 X))).symm)

end TensModel.TensorCatBimodule

namespace BrTensModel

open TensModel

namespace CentredCollage.Hom

variable {k : Type u} [Field k] {A A' : PrCode k}
  [MonoidalCategory A.Obj] [BraidedCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A'.Obj] [BraidedCategory A'.Obj] [MonoidalPreadditive A'.Obj]
  [MonoidalLinear k A'.Obj] [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)] {P : Type} [Preorder P]
  {M N R S : CentredCollage k P A.Obj A'.Obj} {F : Hom M N} {G : Hom N R} {K : Hom R S}
  {H : Hom M R} {J : Hom N S} {T T' : Hom M S}

/-- Associative comparisons of composites of morphisms of centred collages give associative
comparisons of planes. -/
theorem toPlaneHomComp_assoc {a₃ : F.comp G ≅ H} {a₁ : H.comp K ≅ T} {a₂ : F.comp J ≅ T'}
    {a₀ : G.comp K ≅ J} (E : T' = T)
    (w : ∀ {p q : P} (e : p ≤ q) (X : M.collage.Cell p q e),
      (K.hom.app p q e).map ((a₃.hom.icon.app p q e).app X) ≫ (a₁.hom.icon.app p q e).app X =
        (a₀.hom.icon.app p q e).app ((F.hom.app p q e).obj X) ≫ (a₂.hom.icon.app p q e).app X ≫
          eqToHom (congrArg (fun V : Hom M S ↦ (V.hom.app p q e).obj X) E))
    {p q : P} (e : p ≤ q) {i j : Fin 2} (h : i ≤ j) (X) :
    (K.toPlaneHom.box e h).map (PlaneHom.Icon.cellApp (toPlaneHomComp a₃).hom e h X) ≫
        PlaneHom.Icon.cellApp (toPlaneHomComp a₁).hom e h X =
      PlaneHom.Icon.cellApp (toPlaneHomComp a₀).hom e h ((F.toPlaneHom.box e h).obj X) ≫
        PlaneHom.Icon.cellApp (toPlaneHomComp a₂ ≪≫ eqToIso (congrArg toPlaneHom E)).hom e h X := by
  subst E
  rw [eqToIso_refl, Iso.trans_refl]
  have hm : ∀ {M N R : CentredCollage k P A.Obj A'.Obj} {F : Hom M N} {G : Hom N R} {H : Hom M R}
      (a : F.comp G ≅ H) (X), PlaneHom.Icon.cellApp (toPlaneHomComp a).hom e
        (Fin.zero_le (1 : Fin 2)) X = (a.hom.icon.app p q e).app X :=
    fun a X ↦ (cellApp_toPlaneHomComp a e _ X).trans (Category.id_comp _)
  have hs : ∀ {M N R : CentredCollage k P A.Obj A'.Obj} {F : Hom M N} {G : Hom N R} {H : Hom M R}
      (a : F.comp G ≅ H) (i : Fin 2) (X),
      HEq (PlaneHom.Icon.cellApp (toPlaneHomComp a).hom e (le_refl i) X) (𝟙 X) :=
    fun a i X ↦ heq_cellApp_toPlaneHomComp a e i X
  fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
  · exact congrArg₂ (fun u v ↦ u ≫ v) ((eq_of_heq (hs a₃ 0 X)).trans (eq_of_heq (hs a₀ 0 X)).symm)
      ((eq_of_heq (hs a₁ 0 X)).trans (eq_of_heq (hs a₂ 0 X)).symm)
  · exact (congrArg₂ (fun u v ↦ (K.hom.app p q e).map u ≫ v) (hm a₃ X) (hm a₁ X)).trans
      (((w e X).trans (congrArg (_ ≫ ·) (Category.comp_id _))).trans
        (congrArg₂ (fun u v ↦ u ≫ v) (hm a₀ _) (hm a₂ X)).symm)
  · exact congrArg₂ (fun u v ↦ u ≫ v) ((eq_of_heq (hs a₃ 1 X)).trans (eq_of_heq (hs a₀ 1 X)).symm)
      ((eq_of_heq (hs a₁ 1 X)).trans (eq_of_heq (hs a₂ 1 X)).symm)

end CentredCollage.Hom

attribute [local instance] bimoduleCategory

variable {k : Type u} [Field k] {A B : PrTensor.BrTensCat k} {C D : PrTensor.CentralAlg A B}
  {M N L R : PrTensor.CenteredBimod C D}

/-- The comparisons of composites of centered functors are associative. -/
theorem centeredHomComp_assoc (f : M ⟶ N) (g : N ⟶ L) (h : L ⟶ R) {p q : Fin 2} (e : p ≤ q)
    (X : (centeredCollage M).collage.Cell p q e) :
    (((centeredHomFunctor L R).obj h).hom.app p q e).map
          (((centeredHomComp f g).hom.icon.app p q e).app X) ≫
        ((centeredHomComp (f ≫ g) h).hom.icon.app p q e).app X =
      ((centeredHomComp g h).hom.icon.app p q e).app
          ((((centeredHomFunctor M N).obj f).hom.app p q e).obj X) ≫
        ((centeredHomComp f (g ≫ h)).hom.icon.app p q e).app X ≫
          eqToHom (congrArg (fun V : CentredCollage.Hom _ _ ↦ (V.hom.app p q e).obj X)
            (congrArg (centeredHomFunctor M R).obj
              (PrTensor.CenteredBimod.comp_comp f g h).symm)) := by
  refine Eq.trans (b := (((TensorCatBimodule.collageMap _ _).obj (toBimHom h.toHom)).app p q e).map
      (((TensorCatBimodule.collageMapComp (bimod M.toBimodCatB) (bimod N.toBimodCatB)
        (bimod L.toBimodCatB) (toBimHom f.toHom) (toBimHom g.toHom)).hom.app p q e).app X) ≫
      ((TensorCatBimodule.collageMapComp (bimod M.toBimodCatB) (bimod L.toBimodCatB)
        (bimod R.toBimodCatB) ((toBimHom f.toHom).comp (toBimHom g.toHom))
          (toBimHom h.toHom)).hom.app p q e).app X) rfl ?_
  exact (TensorCatBimodule.collageMapComp_assoc (toBimHom f.toHom) (toBimHom g.toHom)
    (toBimHom h.toHom) (congrArg (fun v : M ⟶ R ↦ toBimHom v.toHom)
      (PrTensor.CenteredBimod.comp_comp f g h).symm) p q e X).trans
        (congrArg₂ (fun u v ↦ u ≫ v) rfl rfl)

end BrTensModel

end BraidedDualizability

end
