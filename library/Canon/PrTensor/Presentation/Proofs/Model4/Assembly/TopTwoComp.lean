import Canon.PrTensor.Presentation.Proofs.Model4.Assembly.TopLabels
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.PlaneIconEnds

/-!
# Vertical composites among the cells of `BrTens`

In the diagram of strings of Morita grids a composite of centered bimodule categories along a
1-morphism is the triangle of its plane on `[1] × [2]`, and a diagram induced on such composites
gives strings of length one and morphisms between them, with the cells of the three diagrams as
faces.

## Main definitions

* `BraidedDualizability.BrTensModel.twoCompCell`: the triangle of a composite.

## Main results

* `BraidedDualizability.BrTensModel.twoCompCell_faces`: its faces;
* `BraidedDualizability.BrTensModel.exists_threeCompCell`: induced diagrams.
-/

noncomputable section

open CategoryTheory Simplicial

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel GridDiagram

universe u v w

variable {k : Type u} [Field k] {A B : PrTensor.BrTensCat k} {C D E : PrTensor.CentralAlg A B}
  {M M' : PrTensor.CenteredBimod C D} {N N' : PrTensor.CenteredBimod D E}
  {Q Q' : PrTensor.CenteredBimod C E}

/-- The degenerate triangle at the vertex of a braided tensor category. -/
theorem restrQ_objCell_triangle (A : PrTensor.BrTensCat k) :
    ((moritaGrids k).restrQ 1 0 (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) 0).obj (objCell A) =
      planeObj (objPlane A (Fin 3)) (isMorita_objPlane A _) :=
  restrQ_planeObj_eq _ 0 _ _ (objPlane_restrict_of_subsingleton A (Fin 1) (Fin 3) _ _)

/-- The triangle of a composite along a 1-morphism. -/
abbrev twoCompCell (c : PrTensor.CenteredBimod.Composite M N Q) : (moritaGrids k).cat 1 1 2 0 :=
  planeObj (compositePlane c) (isMorita_compositePlane c)

/-- The plane of a composite begins at that of its first braided category. -/
theorem compositePlane_left (c : PrTensor.CenteredBimod.Composite M N Q) :
    (compositePlane c).restrict (SimplexCategory.δ (1 : Fin 2)).toOrderHom OrderHom.id =
      objPlane A (Fin 3) := by
  rw [SimplexCategory.δ_one_eq_const]
  exact compositePlane_source c

/-- The plane of a composite ends at that of its second braided category. -/
theorem compositePlane_right (c : PrTensor.CenteredBimod.Composite M N Q) :
    (compositePlane c).restrict (SimplexCategory.δ (0 : Fin 2)).toOrderHom OrderHom.id =
      objPlane B (Fin 3) := by
  rw [SimplexCategory.δ_zero_eq_const]
  exact compositePlane_target c

/-- The triangle of a composite has the squares of the three bimodule categories as faces and
degenerate sides. -/
theorem twoCompCell_faces (c : PrTensor.CenteredBimod.Composite M N Q) :
    ((moritaGrids k).restrQ 1 1 (SimplexCategory.δ 2) 0).obj (twoCompCell c) = twoCell M ∧
      ((moritaGrids k).restrQ 1 1 (SimplexCategory.δ 0) 0).obj (twoCompCell c) = twoCell N ∧
      ((moritaGrids k).restrQ 1 1 (SimplexCategory.δ 1) 0).obj (twoCompCell c) = twoCell Q ∧
      ((moritaGrids k).restrP 1 (SimplexCategory.δ 1) 2 0).obj (twoCompCell c) =
        ((moritaGrids k).restrQ 1 0 (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) 0).obj (objCell A) ∧
      ((moritaGrids k).restrP 1 (SimplexCategory.δ 0) 2 0).obj (twoCompCell c) =
        ((moritaGrids k).restrQ 1 0 (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) 0).obj (objCell B) :=
  ⟨restrQ_planeObj_eq _ 0 _ _ (compositePlane_first c),
    restrQ_planeObj_eq _ 0 _ _ (compositePlane_second c),
    restrQ_planeObj_eq _ 0 _ _ (compositePlane_composed c),
    (restrP_planeObj_eq _ 0 _ _ (compositePlane_left c)).trans (restrQ_objCell_triangle A).symm,
    (restrP_planeObj_eq _ 0 _ _ (compositePlane_right c)).trans (restrQ_objCell_triangle B).symm⟩

/-- A diagram induced on composites along a 1-morphism gives one string of length one for each
index and, for each arrow, a morphism fixing the ends and sides, with the cells of the three
diagrams as faces. -/
theorem exists_threeCompCell {c : PrTensor.CenteredBimod.Composite M N Q}
    {c' : PrTensor.CenteredBimod.Composite M' N' Q'} {J : Type w} [Category.{v} J]
    {Φ₁ : J ⥤ (M ⟶ M')} {Φ₂ : J ⥤ (N ⟶ N')} {Φ₃ : J ⥤ (Q ⟶ Q')}
    (h : PrTensor.BimodCatB.IsInducedDiagram c.toComposite c'.toComposite
      (Φ₁ ⋙ PrTensor.CenteredBimod.toHomFunctor M M')
      (Φ₂ ⋙ PrTensor.CenteredBimod.toHomFunctor N N')
      (Φ₃ ⋙ PrTensor.CenteredBimod.toHomFunctor Q Q')) :
    ∃ x : J → (moritaGrids k).cat 1 1 2 1,
      (∀ j, ((moritaGrids k).restrQ 1 1 (SimplexCategory.δ 2) 1).obj (x j) =
            threeCell (Φ₁.obj j) ∧
          ((moritaGrids k).restrQ 1 1 (SimplexCategory.δ 0) 1).obj (x j) =
            threeCell (Φ₂.obj j) ∧
          ((moritaGrids k).restrQ 1 1 (SimplexCategory.δ 1) 1).obj (x j) =
            threeCell (Φ₃.obj j) ∧
          ((moritaGrids k).restrS 1 1 2 (SimplexCategory.δ 1)).obj (x j) = twoCompCell c ∧
          ((moritaGrids k).restrS 1 1 2 (SimplexCategory.δ 0)).obj (x j) = twoCompCell c' ∧
          ((moritaGrids k).restrP 1 (SimplexCategory.δ 1) 2 1).obj (x j) =
            ((moritaGrids k).restrS 1 0 2 (SimplexCategory.σ 0)).obj
              (((moritaGrids k).restrQ 1 0 (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) 0).obj
                (objCell A)) ∧
          ((moritaGrids k).restrP 1 (SimplexCategory.δ 0) 2 1).obj (x j) =
            ((moritaGrids k).restrS 1 0 2 (SimplexCategory.σ 0)).obj
              (((moritaGrids k).restrQ 1 0 (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) 0).obj
                (objCell B))) ∧
      ∀ {i j : J} (s : i ⟶ j), ∃ v : x i ⟶ x j, FixesP v ∧ FixesS v ∧
        HEq (((moritaGrids k).restrQ 1 1 (SimplexCategory.δ 2) 1).map v)
          (fourCell (Φ₁.map s)) ∧
        HEq (((moritaGrids k).restrQ 1 1 (SimplexCategory.δ 0) 1).map v)
          (fourCell (Φ₂.map s)) ∧
        HEq (((moritaGrids k).restrQ 1 1 (SimplexCategory.δ 1) 1).map v)
          (fourCell (Φ₃.map s)) := by
  obtain ⟨L, hL, hv⟩ := exists_inducedPlaneHom h
  have hc := isMorita_compositePlane c
  have hc' := isMorita_compositePlane c'
  refine ⟨fun j ↦ planeHomObj (L j) hc hc', fun j ↦ ?_, fun {i j} s ↦ ?_⟩
  · obtain ⟨h₂, h₀, h₁, hl, hr⟩ := hL j
    refine ⟨?_, ?_, ?_, restrS_planeHomObj_source _ _ _, restrS_planeHomObj_target _ _ _,
      ?_, ?_⟩
    · exact (restrQ_planeHomObj _ _ _ _).trans (planeHomObj_congr (compositePlane_first c)
        (compositePlane_first c') h₂ _ _ _ _)
    · exact (restrQ_planeHomObj _ _ _ _).trans (planeHomObj_congr (compositePlane_second c)
        (compositePlane_second c') h₀ _ _ _ _)
    · exact (restrQ_planeHomObj _ _ _ _).trans (planeHomObj_congr (compositePlane_composed c)
        (compositePlane_composed c') h₁ _ _ _ _)
    · exact (restrP_planeHomObj_eq _ _ _ _ (isMorita_objPlane A _) (compositePlane_left c)
        (compositePlane_left c') (by rw [SimplexCategory.δ_one_eq_const]; exact hl)).trans
        ((congrArg ((moritaGrids k).restrS 1 0 2 (SimplexCategory.σ 0)).obj
          (restrQ_objCell_triangle A)).trans (restrS_planeObj _ _)).symm
    · exact (restrP_planeHomObj_eq _ _ _ _ (isMorita_objPlane B _) (compositePlane_right c)
        (compositePlane_right c') (by rw [SimplexCategory.δ_zero_eq_const]; exact hr)).trans
        ((congrArg ((moritaGrids k).restrS 1 0 2 (SimplexCategory.σ 0)).obj
          (restrQ_objCell_triangle B)).trans (restrS_planeObj _ _)).symm
  · obtain ⟨v, hi, h₂, h₀, h₁, hl, hr⟩ := hv s
    obtain ⟨h₂i, h₀i, h₁i, hli, hri⟩ := hL i
    obtain ⟨h₂j, h₀j, h₁j, hlj, hrj⟩ := hL j
    refine ⟨planeIconHom hc hc' v hi, Fin.forall_fin_two.2
      ⟨exists_restrP_planeIconHom_eq hi _ (isMorita_objPlane B _) (compositePlane_right c)
          (compositePlane_right c')
          (by rw [SimplexCategory.δ_zero_eq_const]; exact hri)
            (by rw [SimplexCategory.δ_zero_eq_const]; exact hrj)
          (by rw [SimplexCategory.δ_zero_eq_const]; exact hr),
        exists_restrP_planeIconHom_eq hi _ (isMorita_objPlane A _) (compositePlane_left c)
          (compositePlane_left c')
          (by rw [SimplexCategory.δ_one_eq_const]; exact hli)
            (by rw [SimplexCategory.δ_one_eq_const]; exact hlj)
          (by rw [SimplexCategory.δ_one_eq_const]; exact hl)⟩, fixesS_planeIconHom hi, ?_, ?_, ?_⟩
    · exact (restrQ_planeIconHom _ _ _ _ _).trans (planeIconHom_congr _ _ _ _
        (compositePlane_first c) (compositePlane_first c') h₂i h₂j _ _ h₂)
    · exact (restrQ_planeIconHom _ _ _ _ _).trans (planeIconHom_congr _ _ _ _
        (compositePlane_second c) (compositePlane_second c') h₀i h₀j _ _ h₀)
    · exact (restrQ_planeIconHom _ _ _ _ _).trans (planeIconHom_congr _ _ _ _
        (compositePlane_composed c) (compositePlane_composed c') h₁i h₁j _ _ h₁)

end BraidedDualizability.BrTensModel

end
