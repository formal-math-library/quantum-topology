import Canon.PrTensor.Presentation.Proofs.Model4.Assembly.CenteredTetrahedron
import Canon.PrTensor.Presentation.Proofs.Model4.Assembly.TopComposites
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.PlaneTetrahedra
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.Associators

/-!
# Composition of centered bimodule functors is associative among the cells of `BrTens`

In the diagram of strings of Morita grids, three composable centered bimodule functors give a
string of length three whose faces are the four triangles of their composites and whose sides are
degenerate.

## Main results

* `BraidedDualizability.BrTensModel.exists_threeAssocCell`: the string and its faces.
* `BraidedDualizability.BrTensModel.hasAssociators_topComposites`: composites are associative.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Bicategory Simplicial

open Canon Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel

open TensModel GridDiagram

universe u

/-- A string of length three restricts to a degenerate one when its faces do, if strings of length
three are known by their faces. -/
theorem restr_eq_const_of_faces {G : GridDiagram.{u}} {m p q p' q' : ℕ}
    (hG : ∀ {X Y : G.cat m p' q' 3}, (∀ i : Fin 4, (G.restrS m p' q' (SimplexCategory.δ i)).obj X =
      (G.restrS m p' q' (SimplexCategory.δ i)).obj Y) → X = Y)
    {x : G.cat m p q 3} {z : G.cat m p' q' 0} (f : (⦋p'⦌ : SimplexCategory) ⟶ ⦋p⦌)
    (g : (⦋q'⦌ : SimplexCategory) ⟶ ⦋q⦌)
    (h : ∀ i : Fin 4, (G.restr (𝟙 _) f g (𝟙 _)).obj
        ((G.restrS m p q (SimplexCategory.δ i)).obj x) =
      (G.restrS m p' q' (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)).obj z) :
    (G.restr (𝟙 _) f g (𝟙 _)).obj x =
      (G.restrS m p' q' (SimplexCategory.const ⦋3⦌ ⦋0⦌ 0)).obj z :=
  hG fun i ↦
    (restr_restr_obj _ (Category.id_comp _) (Category.id_comp _) (Category.comp_id _) x).trans <|
      Eq.trans (restr_restr_obj _ (Category.comp_id _) (Category.comp_id _) (Category.id_comp _)
        x).symm ((h i).trans (restr_restr_obj _ (Category.comp_id _) (Category.comp_id _)
          (Subsingleton.elim _ _) z).symm)

namespace CentredCollage.Hom

variable {k : Type u} [Field k] {A A' : PrCode k}
  [MonoidalCategory A.Obj] [BraidedCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A'.Obj] [BraidedCategory A'.Obj] [MonoidalPreadditive A'.Obj]
  [MonoidalLinear k A'.Obj] [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)] {q : ℕ}
  {M N R S : CentredCollage k (Fin (q + 1)) A.Obj A'.Obj} {F : Hom M N} {G : Hom N R} {K : Hom R S}
  {H : Hom M R} {J : Hom N S} {T T' : Hom M S}

/-- Associative comparisons of composites of morphisms of centred collages are the faces of a string
of length three. -/
theorem exists_assocObj (hM : M.toPlane.IsMorita) (hN : N.toPlane.IsMorita)
    (hR : R.toPlane.IsMorita) (hS : S.toPlane.IsMorita) {a₃ : F.comp G ≅ H} {a₁ : H.comp K ≅ T}
    {a₂ : F.comp J ≅ T'} {a₀ : G.comp K ≅ J} (E : T' = T)
    (w : ∀ {s t : Fin (q + 1)} (e : s ≤ t) (X : M.collage.Cell s t e),
      (K.hom.app s t e).map ((a₃.hom.icon.app s t e).app X) ≫ (a₁.hom.icon.app s t e).app X =
        (a₀.hom.icon.app s t e).app ((F.hom.app s t e).obj X) ≫ (a₂.hom.icon.app s t e).app X ≫
          eqToHom (congrArg (fun V : Hom M S ↦ (V.hom.app s t e).obj X) E)) :
    ∃ x : (moritaGrids k).cat 1 1 q 3,
      ((moritaGrids k).restrS 1 1 q (SimplexCategory.δ 3)).obj x =
          planeCompObj hM hN hR (toPlaneHomComp a₃) ∧
        ((moritaGrids k).restrS 1 1 q (SimplexCategory.δ 0)).obj x =
          planeCompObj hN hR hS (toPlaneHomComp a₀) ∧
        ((moritaGrids k).restrS 1 1 q (SimplexCategory.δ 2)).obj x =
          planeCompObj hM hN hS (toPlaneHomComp a₂) ∧
        ((moritaGrids k).restrS 1 1 q (SimplexCategory.δ 1)).obj x =
          planeCompObj hM hR hS (toPlaneHomComp a₁) := by
  obtain ⟨x, h₃, h₀, h₂, h₁⟩ := exists_planeAssocObj hM hN hR hS (toPlaneHomComp a₃)
    (toPlaneHomComp a₁) (toPlaneHomComp a₂ ≪≫ eqToIso (congrArg toPlaneHom E)) (toPlaneHomComp a₀)
    fun e _ _ a X ↦ toPlaneHomComp_assoc E w e a X
  exact ⟨x, h₃, h₀, h₂.trans (planeCompObj_trans_eqToIso _ _ _ _ _), h₁⟩

end CentredCollage.Hom

variable {k : Type u} [Field k] {A B : PrTensor.BrTensCat k} {C D : PrTensor.CentralAlg A B}
  {M N L R : PrTensor.CenteredBimod C D}

attribute [local instance] bimoduleCategory in
/-- The triangles of the composites of three centered functors are the faces of a string of length
three. -/
theorem exists_threeAssocCell_faces (f : M ⟶ N) (g : N ⟶ L) (h : L ⟶ R) :
    ∃ x : (moritaGrids k).cat 1 1 1 3,
      ((moritaGrids k).restrS 1 1 1 (SimplexCategory.δ 3)).obj x = threeCompCell f g ∧
        ((moritaGrids k).restrS 1 1 1 (SimplexCategory.δ 0)).obj x = threeCompCell g h ∧
        ((moritaGrids k).restrS 1 1 1 (SimplexCategory.δ 2)).obj x = threeCompCell f (g ≫ h) ∧
        ((moritaGrids k).restrS 1 1 1 (SimplexCategory.δ 1)).obj x = threeCompCell (f ≫ g) h :=
  CentredCollage.Hom.exists_assocObj (isMorita_bimodPlane M) (isMorita_bimodPlane N)
    (isMorita_bimodPlane L) (isMorita_bimodPlane R)
    (congrArg (centeredHomFunctor M R).obj (PrTensor.CenteredBimod.comp_comp f g h).symm)
    (centeredHomComp_assoc f g h)

/-- Three composable centered functors give a string of length three with the triangles of their
composites as faces and degenerate sides. -/
theorem exists_threeAssocCell (f : M ⟶ N) (g : N ⟶ L) (h : L ⟶ R) :
    ∃ x : (moritaGrids k).cat 1 1 1 3,
      (((moritaGrids k).restrS 1 1 1 (SimplexCategory.δ 3)).obj x = threeCompCell f g ∧
        ((moritaGrids k).restrS 1 1 1 (SimplexCategory.δ 0)).obj x = threeCompCell g h ∧
        ((moritaGrids k).restrS 1 1 1 (SimplexCategory.δ 2)).obj x = threeCompCell f (g ≫ h) ∧
        ((moritaGrids k).restrS 1 1 1 (SimplexCategory.δ 1)).obj x = threeCompCell (f ≫ g) h) ∧
      ((moritaGrids k).restrQ 1 1 (SimplexCategory.δ 1) 3).obj x =
        ((moritaGrids k).restrS 1 1 0 (SimplexCategory.const ⦋3⦌ ⦋0⦌ 0)).obj (oneCell C) ∧
      ((moritaGrids k).restrQ 1 1 (SimplexCategory.δ 0) 3).obj x =
        ((moritaGrids k).restrS 1 1 0 (SimplexCategory.const ⦋3⦌ ⦋0⦌ 0)).obj (oneCell D) ∧
      ((moritaGrids k).restrP 1 (SimplexCategory.δ 1) 1 3).obj x =
        ((moritaGrids k).restrS 1 0 1 (SimplexCategory.const ⦋3⦌ ⦋0⦌ 0)).obj
          (((moritaGrids k).restrQ 1 0 (SimplexCategory.σ 0) 0).obj (objCell A)) ∧
      ((moritaGrids k).restrP 1 (SimplexCategory.δ 0) 1 3).obj x =
        ((moritaGrids k).restrS 1 0 1 (SimplexCategory.const ⦋3⦌ ⦋0⦌ 0)).obj
          (((moritaGrids k).restrQ 1 0 (SimplexCategory.σ 0) 0).obj (objCell B)) := by
  obtain ⟨x, h₃, h₀, h₂, h₁⟩ := exists_threeAssocCell_faces f g h
  have e : ∀ {p' q' : ℕ} {z : (moritaGrids k).cat 1 p' q' 0}
      (a : (⦋p'⦌ : SimplexCategory) ⟶ ⦋1⦌) (b : (⦋q'⦌ : SimplexCategory) ⟶ ⦋1⦌),
      (∀ {M N L : PrTensor.CenteredBimod C D} (f : M ⟶ N) (g : N ⟶ L),
        ((moritaGrids k).restr (𝟙 _) a b (𝟙 _)).obj (threeCompCell f g) =
          ((moritaGrids k).restrS 1 p' q' (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)).obj z) →
      ((moritaGrids k).restr (𝟙 _) a b (𝟙 _)).obj x =
        ((moritaGrids k).restrS 1 p' q' (SimplexCategory.const ⦋3⦌ ⦋0⦌ 0)).obj z :=
    fun a b hz ↦ restr_eq_const_of_faces cat_ext_faces a b fun i ↦ by
      fin_cases i
      · exact (congrArg _ h₀).trans (hz g h)
      · exact (congrArg _ h₁).trans (hz (f ≫ g) h)
      · exact (congrArg _ h₂).trans (hz f (g ≫ h))
      · exact (congrArg _ h₃).trans (hz f g)
  exact ⟨x, ⟨h₃, h₀, h₂, h₁⟩, e _ _ fun f g ↦ (threeCompCell_faces f g).2.2.2.1,
    e _ _ fun f g ↦ (threeCompCell_faces f g).2.2.2.2.1,
    e _ _ fun f g ↦ (threeCompCell_faces f g).2.2.2.2.2.1,
    e _ _ fun f g ↦ (threeCompCell_faces f g).2.2.2.2.2.2⟩

variable (k) in
/-- The composites of the functors of `BrTens` are associative. -/
theorem hasAssociators_topComposites : (topComposites k).HasAssociators :=
  fun _ _ _ _ _ _ _ _ F F' F'' ↦ exists_threeAssocCell F.1 F'.1 F''.1

end BraidedDualizability.BrTensModel

end
