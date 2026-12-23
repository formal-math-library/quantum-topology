import Canon.Bridge.Proofs.HigherCat.Components
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.DataCells
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.GlobularHom
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.GlobularSection
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Classified
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.ObjectPoints

/-!
# The unit object of the model

An object in the component of the image of an object over no point labels a unit object of a
completion. In the space of a Segal diagram of grids with cell data the point of the category of
vector spaces is one: over no colour there is a grid, and it is joined to that of vector spaces
by an invertible string.

## Main results

* `GridDiagram.objectPoint_restrG`: points of grids are natural in finite pointed sets.
* `BraidedDualizability.BrTensModel.isUnitObj_of_π₀_eq`: the unit criterion.
* `CellLabels4.Products.isUnitObj_vect`: the category of vector spaces labels a unit object.
-/

universe w u

noncomputable section

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace

namespace BraidedDualizability.BrTensModel

/-- Objects of an uple space as objects of its globular part, as a map of spaces. -/
def toGlobularObjects {n : ℕ} (Z : NUpleSimplicialSpace.{w} n) :
    Z.obj (op (zeroIndex n)) ⟶ (globularObj Z).obj (op (zeroIndex n)) :=
  SSet.Subcomplex.lift (𝟙 _) (by
    rintro d _ ⟨σ, rfl⟩ i j f -
    exact (map_app_map_app Z f _ σ).trans
      (congrArg (fun t : _ ⟶ _ ↦ (Z.map t.op).app _ σ) (hom_zeroIndex_ext _ _)))

/-- Along a completion of the underlying fold Segal spaces, an object in the component of the
image of an object over no point labels a unit object. -/
theorem isUnitObj_of_π₀_eq {n : ℕ} {Y B : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
    (i : Y ⋙ underlyingSegal n ⟶ B) (hB : IsSymmetricMonoidalComplete B)
    (e₀ : (Y.obj (0 : ℕ)).Obj) (x : (Y.obj (1 : ℕ)).Obj)
    (hx : SSet.π₀.mk (objMap (Y.map (HigherCat.SegalGamma.unitHom (1 : ℕ))) e₀) = SSet.π₀.mk x)
    (a : (globularObj (Y.obj (1 : ℕ))).Obj) (ha : objMap (globularι _) a = x) :
    TensorCat.IsUnitObj B
      (objMap ((globularToUnderlying n).app (Y.obj (1 : ℕ)) ≫ i.app (1 : ℕ)) a) := by
  let u := HigherCat.SegalGamma.unitHom (1 : ℕ)
  let φ := fun m : HigherCat.SegalGamma ↦ (globularToUnderlying n).app (Y.obj m) ≫ i.app m
  have hnat : φ (0 : ℕ) ≫ B.map u = globularMap (Y.map u) ≫ φ (1 : ℕ) := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (i.naturality u).symm).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ i.app _)
      ((globularToUnderlying n).naturality (Y.map u)).symm).trans (Category.assoc _ _ _))
  refine ⟨hB.1, objMap (φ (0 : ℕ)) ((toGlobularObjects _).app (op ⦋0⦌) e₀),
    (isEquivalentObj_iff_of_isCompleteNFoldSegal (hB.2 _) _ _).2 ?_⟩
  let f := toGlobularObjects (Y.obj (1 : ℕ)) ≫ (φ (1 : ℕ)).app (op (zeroIndex n))
  have h₁ : objMap (B.map u) (objMap (φ (0 : ℕ)) ((toGlobularObjects _).app (op ⦋0⦌) e₀)) =
      f.app (op ⦋0⦌) (objMap (Y.map u) e₀) :=
    congrArg (fun t ↦ objMap t ((toGlobularObjects (Y.obj (0 : ℕ))).app (op ⦋0⦌) e₀)) hnat
  have h₂ : objMap (φ (1 : ℕ)) a = f.app (op ⦋0⦌) x :=
    congrArg (objMap (φ (1 : ℕ))) (Subtype.ext ha)
  exact (congrArg SSet.π₀.mk h₁).trans ((π₀_mk_app_congr f hx).trans (congrArg SSet.π₀.mk h₂.symm))

namespace GridDiagram

open Canon

variable {G : GridDiagram.{w}}

/-- Points of grids on a point are natural in finite pointed sets. -/
theorem objectPoint_restrG {m m' : ℕ}
    (g : Canon.SegalGamma.mk m ⟶ Canon.SegalGamma.mk m') (x : G.cat m 0 0 0) :
    objectPoint ((G.restrG g 0 0 0).obj x) =
      (G.replacedGrids.map (X := (Canon.SegalGamma.mk m, op (MultiSimplex.zero 4)))
        (Y := (Canon.SegalGamma.mk m', op (MultiSimplex.zero 4))) (g, 𝟙 _)).app (op ⦋0⦌)
          (objectPoint x) := by
  have e : objectConstantPoint ((G.restrG g 0 0 0).obj x) =
      (Canon.GammaSpace.constantPart (vertexDiagram G.stringSpace) {2}).map
        (X := (Canon.SegalGamma.mk m, op (MultiSimplex.zero 4)))
        (Y := (Canon.SegalGamma.mk m', op (MultiSimplex.zero 4))) (g, 𝟙 _)
        (objectConstantPoint x) :=
    Subtype.ext (ComposableArrows.ext₀ (congrArg Core.mk (ComposableArrows.ext₀ rfl)))
  rw [objectPoint, e]
  exact app_vertex_natural G.constantPointMap
    (p := (Canon.SegalGamma.mk m, op (MultiSimplex.zero 4)))
    (q := (Canon.SegalGamma.mk m', op (MultiSimplex.zero 4))) (g, 𝟙 _) (objectConstantPoint x)

/-- The unit map of finite pointed sets in the two models of Segal's category. -/
theorem toCanonGamma_map_unitHom :
    HigherCat.Bridge.toCanonGamma.map (HigherCat.SegalGamma.unitHom (1 : ℕ)) = unitMap :=
  Canon.SegalGamma.Hom.ext (funext fun i ↦ i.elim0)

end GridDiagram

open GridDiagram PrTensor

variable {k : Type u} [Field k] {S : SubBrTens k} {G : GridDiagram.{u + 1}} {L : CellLabels4 S G}

/-- In a completion of the space of a Segal diagram of grids the category of vector spaces of
cell data labels a unit object. -/
theorem CellLabels4.Products.isUnitObj_vect (d : L.Products) (hG : G.IsSegalGrid)
    {B : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
    (i : G.upleSpace ⋙ underlyingSegal 4 ⟶ B) (hB : IsSymmetricMonoidalComplete B)
    (a : (globularObj (G.upleSpace.obj (1 : ℕ))).Obj)
    (ha : objMap (globularι _) a =
      objectPoint (L.obj ⟨BrTensCat.vect k, S.obj_vect⟩)) :
    TensorCat.IsUnitObj B
      (objMap ((globularToUnderlying 4).app (G.upleSpace.obj (1 : ℕ)) ≫ i.app (1 : ℕ)) a) := by
  obtain ⟨x₀, -⟩ := (hG.isSegalDiagram_atSecond ⦋0⦌).exists_tuple (m := 0) (a := 0)
    (fun i : Fin 0 ↦ i.elim0)
  obtain ⟨f, hf, h₁, h₀⟩ := d.exists_unit x₀
  refine isUnitObj_of_π₀_eq i hB (objectPoint (m := 0) x₀) _ ?_ a ha
  refine Eq.trans ?_ ((congrArg SSet.π₀.mk (objectPoint_restrG unitMap x₀)).symm.trans
    (π₀_mk_objectPoint_eq_of_isInvertibleString hG.isStringDiagram_atSecond hf (eqToIso h₁)
      (eqToIso h₀)))
  exact congrArg (fun g ↦ SSet.π₀.mk ((G.replacedGrids.map
    (X := (Canon.SegalGamma.mk 0, op (Canon.MultiSimplex.zero 4)))
    (Y := (Canon.SegalGamma.mk 1, op (Canon.MultiSimplex.zero 4))) (g, 𝟙 _)).app (op ⦋0⦌)
      (objectPoint x₀))) toCanonGamma_map_unitHom

end BraidedDualizability.BrTensModel
