import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.CenteredWhisker
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CentredPlaneHom
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CentredPlaneSides

/-!
# Triangles of morphisms of planes of centered bimodule functors

The morphisms of planes of two centered bimodule functors compose to that of the composite, up to
an icon that is the identity at the two braided categories and at the two central algebras and is
natural in the two functors.

## Main definitions

* `BraidedDualizability.BrTensModel.CentredCollage.Hom.toPlaneHomComp`: comparisons of planes.
* `BraidedDualizability.BrTensModel.centeredPlaneHomComp`: the comparison.

## Main results

* `BraidedDualizability.BrTensModel.centeredPlaneHomComp_whisker`: it is natural.
* `BraidedDualizability.BrTensModel.heq_cellApp_centeredPlaneHomComp_sides`,
  `BraidedDualizability.BrTensModel.heq_cellApp_centeredPlaneHomComp_ends`: its ends.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Bicategory Simplicial
open Canon Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

namespace PlaneHom

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] {A B : Plane k P Q}

/-- The components of an equality of morphisms of planes are equalities. -/
theorem cellApp_eqToHom {F G : PlaneHom A B} (e : F = G) {p q : Q} (g : p ≤ q) {i j : P}
    (h : i ≤ j) (X : A.Cell i j h p q g) :
    Icon.cellApp (eqToHom e) g h X =
      eqToHom (congrArg (fun H : PlaneHom A B ↦ (H.box g h).obj X) e) := by
  subst e
  rfl

end PlaneHom

namespace CentredCollage.Hom

variable {k : Type u} [Field k] {Q : Type} [Preorder Q] {A A' : PrCode k}
  [MonoidalCategory A.Obj] [BraidedCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A'.Obj] [BraidedCategory A'.Obj] [MonoidalPreadditive A'.Obj]
  [MonoidalLinear k A'.Obj] [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  {M N R : CentredCollage k Q A.Obj A'.Obj}

/-- The icon of planes of a horizontal composite is the horizontal composite. -/
theorem toPlaneHomFunctor_map_hcomp {F F' : Hom M N} {G G' : Hom N R} (η : F ⟶ F')
    (θ : G ⟶ G') :
    eqToHom (toPlaneHom_comp F G).symm ≫ toPlaneHomFunctor.map (hcomp η θ) =
      PlaneHom.hcomp (toPlaneHomFunctor.map η) (toPlaneHomFunctor.map θ) ≫
        eqToHom (toPlaneHom_comp F' G').symm := by
  refine PlaneHom.hom_ext_cell fun {p q} g {i j} h X ↦ ?_
  erw [PlaneHom.cellApp_comp, PlaneHom.cellApp_comp, PlaneHom.cellApp_eqToHom,
    PlaneHom.cellApp_eqToHom]
  fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
  · exact congrArg (· ≫ _) (Category.comp_id _).symm
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  · exact congrArg (· ≫ _) (Category.comp_id _).symm

/-- A comparison of a composite of morphisms of centred collages as one of morphisms of planes. -/
def toPlaneHomComp {F : Hom M N} {G : Hom N R} {H : Hom M R} (a : F.comp G ≅ H) :
    F.toPlaneHom.comp G.toPlaneHom ≅ H.toPlaneHom :=
  eqToIso (toPlaneHom_comp F G).symm ≪≫ toPlaneHomFunctor.mapIso a

/-- The components of a comparison of planes. -/
theorem cellApp_toPlaneHomComp {F : Hom M N} {G : Hom N R} {H : Hom M R} (a : F.comp G ≅ H)
    {p q : Q} (e : p ≤ q) {i j : Fin 2} (h : i ≤ j) (X) :
    PlaneHom.Icon.cellApp (toPlaneHomComp a).hom e h X =
      eqToHom (congrArg (fun H : PlaneHom _ _ ↦ (H.box e h).obj X) (toPlaneHom_comp F G).symm) ≫
        PlaneHom.Icon.cellApp (toPlaneHomFunctor.map a.hom) e h X :=
  (PlaneHom.cellApp_comp _ _ e h X).trans (congrArg (· ≫ _)
    (PlaneHom.cellApp_eqToHom (toPlaneHom_comp F G).symm e h X))

/-- At the two points a comparison of planes is the identity. -/
theorem heq_cellApp_toPlaneHomComp {F : Hom M N} {G : Hom N R} {H : Hom M R} (a : F.comp G ≅ H)
    {p q : Q} (e : p ≤ q) (i : Fin 2) (X) :
    HEq (PlaneHom.Icon.cellApp (toPlaneHomComp a).hom e (le_refl i) X) (𝟙 X) :=
  (heq_of_eq (cellApp_toPlaneHomComp a e _ X)).trans
    (by fin_cases i <;> exact heq_of_eq (Category.comp_id _))

end CentredCollage.Hom

attribute [local instance] bimoduleCategory

variable {k : Type u} [Field k] {A B : PrTensor.BrTensCat k} {C D : PrTensor.CentralAlg A B}
  {M N L : PrTensor.CenteredBimod C D}

/-- The morphisms of planes of two centered functors compose to that of the composite, up to an
icon. -/
def centeredPlaneHomComp (f : M ⟶ N) (g : N ⟶ L) :
    (CentredCollage.Hom.toPlaneHom (A := TensorCat.code (tens A.toTensCat))
        (A' := TensorCat.code (tens B.toTensCat)) ((centeredHomFunctor M N).obj f)).comp
      (CentredCollage.Hom.toPlaneHom ((centeredHomFunctor N L).obj g)) ≅
    CentredCollage.Hom.toPlaneHom ((centeredHomFunctor M L).obj (f ≫ g)) :=
  CentredCollage.Hom.toPlaneHomComp (centeredHomComp f g)

/-- The comparison is natural in both functors. -/
theorem centeredPlaneHomComp_whisker {f f' : M ⟶ N} {g g' : N ⟶ L} (η : f ⟶ f') (θ : g ⟶ g') :
    (centeredPlaneHomComp f g).hom ≫
        CentredCollage.Hom.toPlaneHomFunctor.map
          ((centeredHomFunctor M L).map ((η ▷ g) ≫ (f' ◁ θ))) =
      PlaneHom.hcomp
          ((CentredCollage.Hom.toPlaneHomFunctor (A := TensorCat.code (tens A.toTensCat))
            (A' := TensorCat.code (tens B.toTensCat))).map ((centeredHomFunctor M N).map η))
          (CentredCollage.Hom.toPlaneHomFunctor.map ((centeredHomFunctor N L).map θ)) ≫
        (centeredPlaneHomComp f' g').hom :=
  (Category.assoc _ _ _).trans <|
    (congrArg (_ ≫ ·) <| (Functor.map_comp _ _ _).symm.trans <|
      (congrArg CentredCollage.Hom.toPlaneHomFunctor.map (centeredHomComp_whisker η θ)).trans
        (Functor.map_comp _ _ _)).trans <|
    (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ _) (CentredCollage.Hom.toPlaneHomFunctor_map_hcomp _ _)).trans
      (Category.assoc _ _ _)

/-- At the first central algebra the morphism of planes of a centered functor is the identity. -/
theorem centeredPlaneHom_source (f : M ⟶ N) :
    HEq ((CentredCollage.Hom.toPlaneHom (A := TensorCat.code (tens A.toTensCat))
        (A' := TensorCat.code (tens B.toTensCat))
        ((centeredHomFunctor M N).obj f)).restrict OrderHom.id sourcePoint)
      (PlaneHom.id ((centralCollage C).toPlane (A := TensorCat.code (tens A.toTensCat))
        (A' := TensorCat.code (tens B.toTensCat)))) :=
  (CentredCollage.Hom.toPlaneHom_restrict sourcePoint _).symm.trans <|
    (CentredCollage.Hom.toPlaneHom_heq (centeredCollage_source M) (centeredCollage_source N)
        (heq_of_eq (centeredHomFunctor_source M N f))).trans
      (heq_of_eq (CentredCollage.Hom.toPlaneHom_id _))

/-- At the second central algebra the morphism of planes of a centered functor is the identity. -/
theorem centeredPlaneHom_target (f : M ⟶ N) :
    HEq ((CentredCollage.Hom.toPlaneHom (A := TensorCat.code (tens A.toTensCat))
        (A' := TensorCat.code (tens B.toTensCat))
        ((centeredHomFunctor M N).obj f)).restrict OrderHom.id targetPoint)
      (PlaneHom.id ((centralCollage D).toPlane (A := TensorCat.code (tens A.toTensCat))
        (A' := TensorCat.code (tens B.toTensCat)))) :=
  (CentredCollage.Hom.toPlaneHom_restrict targetPoint _).symm.trans <|
    (CentredCollage.Hom.toPlaneHom_heq (centeredCollage_target M) (centeredCollage_target N)
        (heq_of_eq (centeredHomFunctor_target M N f))).trans
      (heq_of_eq (CentredCollage.Hom.toPlaneHom_id _))

/-- The icon of planes of a transformation is invertible on degenerate boxes. -/
theorem isIsoDiag_centeredPlaneHom {f g : M ⟶ N} (η : f ⟶ g) :
    PlaneHom.IsIsoDiag
      ((CentredCollage.Hom.toPlaneHomFunctor (A := TensorCat.code (tens A.toTensCat))
        (A' := TensorCat.code (tens B.toTensCat))).map ((centeredHomFunctor M N).map η)) :=
  CentredCollage.Hom.isIsoDiag_toPlaneHomFunctor _ fun p X ↦ by
    fin_cases p <;> exact inferInstanceAs (IsIso (𝟙 _))

/-- At the two braided categories the comparison is the identity. -/
theorem heq_cellApp_centeredPlaneHomComp_sides (f : M ⟶ N) (g : N ⟶ L) {p q : Fin 2} (e : p ≤ q)
    (i : Fin 2) (X) :
    HEq (PlaneHom.Icon.cellApp (centeredPlaneHomComp f g).hom e (le_refl i) X) (𝟙 X) :=
  CentredCollage.Hom.heq_cellApp_toPlaneHomComp (centeredHomComp f g) e i X

/-- At the two central algebras the comparison is the identity. -/
theorem heq_cellApp_centeredPlaneHomComp_ends (f : M ⟶ N) (g : N ⟶ L) (p : Fin 2) {i j : Fin 2}
    (h : i ≤ j) (X) :
    HEq (PlaneHom.Icon.cellApp (centeredPlaneHomComp f g).hom (le_refl p) h X) (𝟙 X) := by
  refine HEq.trans (heq_of_eq (CentredCollage.Hom.cellApp_toPlaneHomComp (centeredHomComp f g)
    (le_refl p) h X)) ?_
  fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
  · exact heq_of_eq (Category.comp_id _)
  · fin_cases p
    · refine heq_of_eq ((Category.id_comp _).trans ?_)
      exact congrArg (fun v ↦ v.app X) (TensModel.TensorCatBimodule.collageMapComp_source
        (M := bimod M.toBimodCatB) (N := bimod N.toBimodCatB) (R := bimod L.toBimodCatB)
        (toBimHom f.toHom) (toBimHom g.toHom))
    · refine heq_of_eq ((Category.id_comp _).trans ?_)
      exact congrArg (fun v ↦ v.app X) (TensModel.TensorCatBimodule.collageMapComp_target
        (M := bimod M.toBimodCatB) (N := bimod N.toBimodCatB) (R := bimod L.toBimodCatB)
        (toBimHom f.toHom) (toBimHom g.toHom))
  · exact heq_of_eq (Category.comp_id _)

end BraidedDualizability.BrTensModel

end
