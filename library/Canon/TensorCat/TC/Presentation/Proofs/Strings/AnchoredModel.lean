import Canon.Bridge.Proofs.TensorCat.TC.Flip
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.MoritaIdentities
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.ReflectEquivalences

/-!
# Models from a map out of the anchored strings

The cells of cell data in a diagram of strings are anchored.  A map from the anchored strings into
an injectively fibrant symmetric monoidal complete 3-fold Segal space makes this space a model of
the Morita 3-category as soon as the images of the cells exhaust it and the ends of a string over a
point go to one component: all composites and products are images of such cells.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.

## Main definitions

* `Canon.TensorMoritaCellData.cellsMap`: the images of the cells.
* `Canon.TensorMoritaCellData.modelOfMap`: the model.
-/

universe w

noncomputable section

open CategoryTheory Limits Simplicial Opposite

namespace Canon.TensorMoritaCellData

open MultiSimplicialSpace GammaSpace TensorMoritaDiagram

attribute [local instance] BimoduleCategory.regular

variable {k : Type w} [Field k] {P : TensorMoritaDiagram.{w}} (d : TensorMoritaCellData k P)
  {Z : GammaSpace.{w} 3} (F : P.stringSpace.anchored ⟶ Z)

/-- The images of the cells of cell data in a space to which the anchored strings map. -/
def cellsMap : TensorMoritaCells k Z :=
  d.cells.anchor.map F

variable {F}

/-- The identity of a bimodule category is the identity functor up to paths. -/
theorem identity_bimodule_cellsMap (h : P.IsStringDiagram) (hZ : IsInjectivelyFibrant Z)
    (hc : (Z.level 1).IsCompleteNFoldSegalSpace) (hE : (d.cellsMap F).IsExhaustive)
    {C D : FiniteTensorCat.{w, w, w + 1} k}
    (M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier) :
    SSet.π₀.mk (identity ((d.cellsMap F).bimodule M)) =
      SSet.π₀.mk ((d.cellsMap F).functor (M := M) (N := M)
        (BimoduleFunctor.id k C.carrier D.carrier M.carrier)) := by
  have fib : IsInjectivelyFibrant (Z.level 1) := hZ.gammaLevel (SegalGamma.mk 1)
  have line := isCompleteSegalSpace_firstLine (isInjectivelyFibrant_hom _ _ fib)
    (isCompleteSegalSpace_direction_hom_of_forall fib (hc.isCompleteSegalSpace_direction fib)
      ((d.cellsMap F).obj C) ((d.cellsMap F).obj D))
  exact (d.cellsMap F).identity_bimodule_eq hZ line.toIsSegalSpace M (hE.2.2.1 M M)
    fun G G' ↦ ⟨_, ((d.functorComposites h).anchor.isComposite_comp G G').map _⟩

/-- The identity of a finite tensor category is its regular bimodule category up to paths. -/
theorem identity_obj_cellsMap (hZ : IsInjectivelyFibrant Z)
    (hc : (Z.level 1).IsCompleteNFoldSegalSpace) (hE : (d.cellsMap F).IsExhaustive)
    (C : FiniteTensorCat.{w, w, w + 1} k) :
    SSet.π₀.mk (identity ((d.cellsMap F).obj C)) =
      SSet.π₀.mk ((d.cellsMap F).bimodule (FiniteTensorCat.regularBimodule k C)) := by
  have fib : IsInjectivelyFibrant (Z.level 1) := hZ.gammaLevel (SegalGamma.mk 1)
  have line := isCompleteSegalSpace_firstLine fib (hc.isCompleteSegalSpace_direction fib)
  exact (d.cellsMap F).identity_obj_eq hZ line.toIsSegalSpace C (hE.2.1 C C)
    fun B hB ↦ ⟨_, (d.bimoduleComposites.anchor.isComposite_comp B hB).map _⟩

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
      SSet.π₀.mk ((d.cellsMap F).obj (FiniteTensorCat.vect k)) := by
  -- one object over no point
  let x₀ : P.cat 0 0 0 :=
    (P.restrGamma ⟨fun _ : Fin 1 ↦ none⟩ 0 0).obj (d.obj (FiniteTensorCat.vect k))
  let L := Functor.curry.map F
  let a₀ : (P.stringSpace.anchored.level 0).Object :=
    anchorObj (objPoint x₀ : (P.stringSpace.level 0).Object)
  obtain ⟨f, hf₁, hf₀⟩ := d.exists_unit x₀
  have := hF f
  rw [hf₁, hf₀] at this
  have h₀ := hsym.subsingleton_π₀_zero (op (MultiSimplex.zero 3))
  refine Eq.trans ?_ this
  refine (congrArg (SSet.mapπ₀ ((Z.levelMap unitMap).app (op (MultiSimplex.zero 3))))
    (Subsingleton.elim (SSet.π₀.mk u)
      (SSet.π₀.mk (Object.map (L.app (SegalGamma.mk 0)) a₀)))).trans (congrArg SSet.π₀.mk ?_)
  exact (congrArg (fun G ↦ Object.map G a₀) (L.naturality unitMap).symm).trans
    (congrArg (Object.map (L.app (SegalGamma.mk 1))) ((map_anchorObj _ _).trans
      (congrArg anchorObj (coreNerve_map_objPoint _ _ _))))

/-- The model of the Morita 3-category that a map out of the anchored strings gives, when the
images of the cells exhaust its target. -/
def modelOfMap (h : P.IsStringDiagram) (hZ : IsInjectivelyFibrant Z)
    (hsym : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace) (hF : JoinsEnds F)
    (hE : (d.cellsMap F).IsExhaustive) : TensorMoritaModel k :=
  have hc := hsym.isComplete 1
  have hf := (d.functorComposites h).anchor.composesFunctors F
    (d.identity_bimodule_cellsMap h hZ hc hE)
  have hB := d.bimoduleComposites.anchor.composesBimodules F (d.identity_obj_cellsMap hZ hc hE)
  { category := ⟨Z, hsym⟩
    cells := d.cellsMap F
    exhaustive := ⟨hZ, hE, TensorMoritaCells.reflectsEquivalences hZ hc hE hf hB⟩
    functorComposition := hf
    bimoduleComposition := hB
    monoidalProduct := d.productCells.anchor.hasDeligneProduct F
      (d.unit_cellsMap hF hsym.toIsSymmetricMonoidalNFoldSegalSpace) }

end Canon.TensorMoritaCellData

end
