import Canon.Lemmas.TangleGeneral.VertexHomotopy
import Canon.TangleGeneral.Higher.Proofs.Cap.Straight.Progress

/-!
# Families following progresses are chains of homotopies

When the simplices of a simplicial set give simplices of another for every progress, naturally,
the values at the start of each stage are maps of simplicial sets and consecutive ones are
homotopic.  So the first and the last are.

## Main definitions

* `TangleGeneral.Higher.Progress.upToMap`: the map at the start of a stage.

## Main results

* `TangleGeneral.Higher.Progress.mk_upToMap_five`: **the ends are homotopic.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord

noncomputable section

namespace TangleGeneral.Higher.Progress

variable {Y T : SSet.{0}}
  (val : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, Y.obj L → Progress L.unop.len → T.obj L)
  (hval : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : Y.obj L) (ξ : Progress L.unop.len),
    T.map f (val x ξ) = val (Y.map f x) (ξ.spatial f.unop.toOrderHom))

/-- **The values at the start of a stage**, as a map. -/
def upToMap (i : ℕ) : Y ⟶ T where
  app L := ↾fun x ↦ val x (Progress.upTo L.unop.len i)
  naturality L _ f := ConcreteCategory.hom_ext _ _ fun x ↦
    (hval f x (Progress.upTo L.unop.len i)).symm

/-- A stage is a homotopy. -/
theorem mk_upToMap_succ (i : ℕ) :
    HomotopyClass.mk (upToMap val hval i) = HomotopyClass.mk (upToMap val hval (i + 1)) :=
  mk_eq_of_vertexValues (fun _ c x ↦ val x (Progress.stage i c))
    (fun f c x ↦ (hval f x _).trans (congrArg _ (Progress.stage_spatial i _ c)))
    (fun _ x ↦ congrArg (val x) (Progress.stage_zero i))
    fun _ x ↦ congrArg (val x) (Progress.stage_one i)

/-- **The start and the end of all stages are homotopic.** -/
theorem mk_upToMap_five :
    HomotopyClass.mk (upToMap val hval 0) = HomotopyClass.mk (upToMap val hval 5) :=
  ((((mk_upToMap_succ val hval 0).trans (mk_upToMap_succ val hval 1)).trans
    (mk_upToMap_succ val hval 2)).trans (mk_upToMap_succ val hval 3)).trans
      (mk_upToMap_succ val hval 4)

end TangleGeneral.Higher.Progress

end
