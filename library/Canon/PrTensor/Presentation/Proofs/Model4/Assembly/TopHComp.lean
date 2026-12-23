import Canon.PrTensor.Presentation.Proofs.Model4.Assembly.TopLabels
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.PlaneIconEnds
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.CompositeCells
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.HInducedPlaneHom

/-!
# Diagrams induced on composites along an object among the cells of `BrTens`

In the diagram of strings of Morita grids, a diagram of centered bimodule functors and
transformations induced on horizontal composites gives strings of length one between the prisms of
the composites and morphisms between them, with the cells of the three diagrams as faces and
constant at the two composites of central algebras.

## Main results

* `BraidedDualizability.BrTensModel.exists_threeHCompCell`: induced diagrams.
-/

noncomputable section

open CategoryTheory Simplicial

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel GridDiagram

universe u v w

variable {k : Type u} [Field k] {A₁ A₂ A₃ : PrTensor.BrTensCat k}
  {C₁ D₁ : PrTensor.CentralAlg A₁ A₂} {C₂ D₂ : PrTensor.CentralAlg A₂ A₃}
  {CC DD : PrTensor.CentralAlg A₁ A₃} {M M' : PrTensor.CenteredBimod C₁ D₁}
  {N N' : PrTensor.CenteredBimod C₂ D₂} {cC : PrTensor.CentralAlg.Composite C₁ C₂ CC}
  {cD : PrTensor.CentralAlg.Composite D₁ D₂ DD} {Q Q' : PrTensor.CenteredBimod CC DD}

/-- A diagram induced on composites along an object gives one string of length one for each index
and, for each arrow, a morphism fixing the ends and the two composites of central algebras, with
the cells of the three diagrams as faces. -/
theorem exists_threeHCompCell {c : PrTensor.CenteredBimod.HComposite M N cC cD Q}
    {c' : PrTensor.CenteredBimod.HComposite M' N' cC cD Q'} {J : Type w} [Category.{v} J]
    {Φ₁ : J ⥤ (M ⟶ M')} {Φ₂ : J ⥤ (N ⟶ N')} {Φ₃ : J ⥤ (Q ⟶ Q')}
    (h : PrTensor.CenteredBimod.IsHInducedDiagram c c' Φ₁ Φ₂ Φ₃) :
    ∃ x : J → (moritaGrids k).cat 1 2 1 1,
      (∀ j, ((moritaGrids k).restrP 1 (SimplexCategory.δ 2) 1 1).obj (x j) =
            threeCell (Φ₁.obj j) ∧
          ((moritaGrids k).restrP 1 (SimplexCategory.δ 0) 1 1).obj (x j) =
            threeCell (Φ₂.obj j) ∧
          ((moritaGrids k).restrP 1 (SimplexCategory.δ 1) 1 1).obj (x j) =
            threeCell (Φ₃.obj j) ∧
          ((moritaGrids k).restrS 1 2 1 (SimplexCategory.δ 1)).obj (x j) = twoHCompCell c ∧
          ((moritaGrids k).restrS 1 2 1 (SimplexCategory.δ 0)).obj (x j) = twoHCompCell c' ∧
          ((moritaGrids k).restrQ 1 2 (SimplexCategory.δ 1) 1).obj (x j) =
            ((moritaGrids k).restrS 1 2 0 (SimplexCategory.σ 0)).obj (oneCompCell cC) ∧
          ((moritaGrids k).restrQ 1 2 (SimplexCategory.δ 0) 1).obj (x j) =
            ((moritaGrids k).restrS 1 2 0 (SimplexCategory.σ 0)).obj (oneCompCell cD)) ∧
      ∀ {i j : J} (s : i ⟶ j), ∃ v : x i ⟶ x j, FixesQ v ∧ FixesS v ∧
        HEq (((moritaGrids k).restrP 1 (SimplexCategory.δ 2) 1 1).map v)
          (fourCell (Φ₁.map s)) ∧
        HEq (((moritaGrids k).restrP 1 (SimplexCategory.δ 0) 1 1).map v)
          (fourCell (Φ₂.map s)) ∧
        HEq (((moritaGrids k).restrP 1 (SimplexCategory.δ 1) 1 1).map v)
          (fourCell (Φ₃.map s)) := by
  obtain ⟨L, hL, hv⟩ := exists_hinducedPlaneHom h
  have hc := isMorita_hcompositePairingPlane c
  have hc' := isMorita_hcompositePairingPlane c'
  refine ⟨fun j ↦ planeHomObj (L j) hc hc', fun j ↦ ?_, fun {i j} s ↦ ?_⟩
  · obtain ⟨h₂, h₀, h₁, hs, ht⟩ := hL j
    refine ⟨?_, ?_, ?_, restrS_planeHomObj_source _ _ _, restrS_planeHomObj_target _ _ _,
      ?_, ?_⟩
    · exact (restrP_planeHomObj _ _ _ _).trans (planeHomObj_congr
        (hcompositePairingPlane_faces c).1 (hcompositePairingPlane_faces c').1 h₂ _ _ _ _)
    · exact (restrP_planeHomObj _ _ _ _).trans (planeHomObj_congr
        (hcompositePairingPlane_faces c).2.1 (hcompositePairingPlane_faces c').2.1 h₀ _ _ _ _)
    · exact (restrP_planeHomObj _ _ _ _).trans (planeHomObj_congr
        (hcompositePairingPlane_faces c).2.2 (hcompositePairingPlane_faces c').2.2 h₁ _ _ _ _)
    · exact (restrQ_planeHomObj_eq _ _ _ _ (isMorita_compositePairingPlane cC)
        (hcompositePairingPlane_source c) (hcompositePairingPlane_source c') hs).trans
        (restrS_planeObj _ _).symm
    · exact (restrQ_planeHomObj_eq _ _ _ _ (isMorita_compositePairingPlane cD)
        (hcompositePairingPlane_target c) (hcompositePairingPlane_target c') ht).trans
        (restrS_planeObj _ _).symm
  · obtain ⟨v, hi, h₂, h₀, h₁, hs, ht⟩ := hv s
    obtain ⟨h₂i, h₀i, h₁i, hsi, hti⟩ := hL i
    obtain ⟨h₂j, h₀j, h₁j, hsj, htj⟩ := hL j
    refine ⟨planeIconHom hc hc' v hi, Fin.forall_fin_two.2
      ⟨exists_restrQ_planeIconHom_eq hi _ (isMorita_compositePairingPlane cD)
          (hcompositePairingPlane_target c) (hcompositePairingPlane_target c') hti htj ht,
        exists_restrQ_planeIconHom_eq hi _ (isMorita_compositePairingPlane cC)
          (hcompositePairingPlane_source c) (hcompositePairingPlane_source c') hsi hsj hs⟩,
      fixesS_planeIconHom hi, ?_, ?_, ?_⟩
    · exact (restrP_planeIconHom _ _ _ _ _).trans (planeIconHom_congr _ _ _ _
        (hcompositePairingPlane_faces c).1 (hcompositePairingPlane_faces c').1 h₂i h₂j _ _ h₂)
    · exact (restrP_planeIconHom _ _ _ _ _).trans (planeIconHom_congr _ _ _ _
        (hcompositePairingPlane_faces c).2.1 (hcompositePairingPlane_faces c').2.1 h₀i h₀j _ _ h₀)
    · exact (restrP_planeIconHom _ _ _ _ _).trans (planeIconHom_congr _ _ _ _
        (hcompositePairingPlane_faces c).2.2 (hcompositePairingPlane_faces c').2.2 h₁i h₁j _ _ h₁)

end BraidedDualizability.BrTensModel

end
