import Canon.PrTensor.Presentation.Proofs.TensPort.AnchoredCells
import Canon.PrTensor.Presentation.Proofs.Model.IdentityCells
import Canon.PrTensor.Presentation.Proofs.Model.MoritaObjects

/-!
# Identities and unit of images of the cells of `Tens`

Up to a path, exhaustive images of the cells of cell data take identity functors and regular
bimodule categories to identities, and vector spaces give the unit.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite Limits

namespace BraidedDualizability.TensModel

open BrTensModel.Universe BrTensModel.Universe.MultiSimplicialSpace BrTensModel.Universe.GammaSpace

open Canon Canon.MultiSimplicialSpace Canon.GammaSpace BrTensModel.Universe.TensorMoritaDiagram
  PrTensor

namespace CellData

variable {k : Type u} [Field k] {P : BrTensModel.Universe.TensorMoritaDiagram.{u + 1}}
  (d : CellData k P) {Z : GammaSpace.{u + 1} 3} {F : anchored P.stringSpace ⟶ Z}

/-- The identity of a bimodule category is the identity functor up to paths. -/
theorem identity_bimodule_cellsMap (h : P.IsStringDiagram) (hZ : IsInjectivelyFibrant Z)
    (hc : (Z.level 1).IsCompleteNFoldSegalSpace) (hE : (d.cellsMap F).IsExhaustive)
    {C D : TensCat k} (M : BimodCatB C D) :
    SSet.π₀.mk (MultiSimplicialSpace.identity ((d.cellsMap F).bimodule M)) =
      SSet.π₀.mk ((d.cellsMap F).functor (𝟙 M)) := by
  have fib := GammaSpace.isInjectivelyFibrant_level hZ 1
  have line := isCompleteSegalSpace_firstLine (isInjectivelyFibrant_hom _ _ fib)
    (isCompleteSegalSpace_direction_hom_of_forall fib (hc.isCompleteSegalSpace_direction fib)
      ((d.cellsMap F).obj C) ((d.cellsMap F).obj D))
  exact (d.cellsMap F).identity_bimodule_eq hZ line.toIsSegalSpace M (hE.functor_surjective M M)
    fun G G' ↦ ⟨_, (d.functorCompositesMap F h).isComposite_comp G G'⟩

/-- The identity of a tensor category is its regular bimodule category up to paths. -/
theorem identity_obj_cellsMap (hZ : IsInjectivelyFibrant Z)
    (hc : (Z.level 1).IsCompleteNFoldSegalSpace) (hE : (d.cellsMap F).IsExhaustive)
    (C : TensCat k) :
    SSet.π₀.mk (MultiSimplicialSpace.identity ((d.cellsMap F).obj C)) =
      SSet.π₀.mk ((d.cellsMap F).bimodule (BimodCatB.regular C)) := by
  have fib := GammaSpace.isInjectivelyFibrant_level hZ 1
  have line := isCompleteSegalSpace_firstLine fib (hc.isCompleteSegalSpace_direction fib)
  exact (d.cellsMap F).identity_obj_eq hZ line.toIsSegalSpace C (hE.bimodule_surjective C C)
    fun Q ↦ ⟨_, (d.bimoduleCompositesMap F).isComposite_comp Q⟩

variable (F) in
/-- The two ends of every string over one point go to one component of objects. -/
def JoinsEnds : Prop :=
  ∀ f : P.cat 1 0 1, SSet.π₀.mk (Object.map ((Functor.curry.map F).app (SegalGamma.mk 1))
      (anchorObj (objPoint ((P.restrB 1 0 (SimplexCategory.δ 1)).obj f) :
        (P.stringSpace.level 1).Object))) =
    SSet.π₀.mk (Object.map ((Functor.curry.map F).app (SegalGamma.mk 1))
      (anchorObj (objPoint ((P.restrB 1 0 (SimplexCategory.δ 0)).obj f) :
        (P.stringSpace.level 1).Object)))

/-- The unit is vector spaces up to paths. -/
theorem unit_cellsMap (hF : JoinsEnds F) (hsym : Z.IsSymmetricMonoidalNFoldSegalSpace)
    (u : (Z.level 0).Object) :
    SSet.π₀.mk (Object.map (Z.levelMap ⟨fun i : Fin 0 ↦ i.elim0⟩) u) =
      SSet.π₀.mk ((d.cellsMap F).obj (BrTensCat.vect k).toTensCat) := by
  -- one object over no point
  let x₀ : P.cat 0 0 0 :=
    (P.restrGamma ⟨fun _ : Fin 1 ↦ none⟩ 0 0).obj (d.obj (BrTensCat.vect k).toTensCat)
  let L := Functor.curry.map F
  let a₀ : ((anchored P.stringSpace).level 0).Object :=
    anchorObj (objPoint x₀ : (P.stringSpace.level 0).Object)
  obtain ⟨f, hf₁, hf₀⟩ := d.exists_unit x₀
  have := hF f
  rw [hf₁, hf₀] at this
  have h₀ := GammaSpace.IsSymmetricMonoidalNFoldSegalSpace.subsingleton_π₀_zero hsym
    (op (MultiSimplex.zero 3))
  refine Eq.trans ?_ this
  refine (congrArg (SSet.mapπ₀ ((Z.levelMap unitMap).app (op (MultiSimplex.zero 3))))
    (Subsingleton.elim (SSet.π₀.mk u)
      (SSet.π₀.mk (Object.map (L.app (SegalGamma.mk 0)) a₀)))).trans (congrArg SSet.π₀.mk ?_)
  exact (congrArg (fun G ↦ Object.map G a₀) (L.naturality unitMap).symm).trans
    (congrArg (Object.map (L.app (SegalGamma.mk 1))) ((map_anchorObj _ _).trans
      (congrArg anchorObj (coreNerve_map_objPoint _ _ _))))

end CellData

end BraidedDualizability.TensModel

end
