import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.PointComponents

/-!
# Components of the objects of the replaced grids

Every object of a level of the replaced grids lies in the component of the point of a grid over
a point, and grids over a point joined by an invertible string have points in one component.

## Main results

* `GridDiagram.exists_π₀_mk_objectPoint`
* `GridDiagram.π₀_mk_objectPoint_eq_of_isInvertibleString`
-/

universe w

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel.GridDiagram

open Canon Universe MultiSimplicialSpace

theorem gridIndex_zero : gridIndex 0 0 = MultiSimplex.zero 4 :=
  funext fun l ↦ by fin_cases l <;> rfl

/-- A map out of a diagram of vertices commutes with the maps of indices. -/
theorem app_vertex_natural {n : ℕ} {T : Canon.SegalGamma × (MultiSimplex n)ᵒᵖ ⥤ Type w}
    {A : Canon.GammaSpace.{w} n} (f : T ⋙ Functor.const SimplexCategoryᵒᵖ ⟶ A)
    {p q : Canon.SegalGamma × (MultiSimplex n)ᵒᵖ} (u : p ⟶ q) (v : T.obj p) :
    (f.app q).app (op ⦋0⦌) (T.map u v) = (A.map u).app (op ⦋0⦌) ((f.app p).app (op ⦋0⦌) v) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality u) (op ⦋0⦌)) v

/-- The index of objects as that of grids on a point. -/
def fromZero : MultiSimplex.zero 4 ⟶ gridIndex 0 0 :=
  eqToHom gridIndex_zero.symm

variable {G : GridDiagram.{w}}

/-- A grid over a point as an object of the spaces of strings. -/
def objectVertexPoint {m : ℕ} (x : G.cat m 0 0 0) :
    (vertexDiagram G.stringSpace).obj (Canon.SegalGamma.mk m, op (MultiSimplex.zero 4)) :=
  ComposableArrows.mk₀ (⟨ComposableArrows.mk₀ x⟩ : Core (ComposableArrows (G.cat m 0 0 0) 0))

theorem map_fromZero_stringPoint {m : ℕ} (x : G.cat m 0 0 0) :
    (vertexDiagram G.stringSpace).map
        (X := (Canon.SegalGamma.mk m, op (gridIndex 0 0)))
        (Y := (Canon.SegalGamma.mk m, op (MultiSimplex.zero 4))) (𝟙 _, fromZero.op)
        (G.stringPoint x) = objectVertexPoint x := by
  refine ComposableArrows.ext₀ (congrArg Core.mk (ComposableArrows.ext₀ ?_))
  have e : ∀ (f : (Canon.SegalGamma.mk m, op (⦋0⦌ : SimplexCategory), op (⦋0⦌ : SimplexCategory),
      op (⦋0⦌ : SimplexCategory)) ⟶ (Canon.SegalGamma.mk m, op (⦋0⦌ : SimplexCategory),
        op (⦋0⦌ : SimplexCategory), op (⦋0⦌ : SimplexCategory))), f.1 = 𝟙 _ →
      (G.map f).toFunctor.obj x = x := by
    rintro ⟨f, a, b, c⟩ (rfl : f = _)
    rw [show a = 𝟙 _ from Quiver.Hom.unop_inj (Subsingleton.elim _ _),
      show b = 𝟙 _ from Quiver.Hom.unop_inj (Subsingleton.elim _ _),
      show c = 𝟙 _ from Quiver.Hom.unop_inj (Subsingleton.elim _ _)]
    show (G.map (𝟙 (Canon.SegalGamma.mk m, op (⦋0⦌ : SimplexCategory),
      op (⦋0⦌ : SimplexCategory), op (⦋0⦌ : SimplexCategory)))).toFunctor.obj x = x
    rw [G.map_id]
    rfl
  exact e _ rfl

/-- A grid over a point as an object constant along the lengths of strings. -/
def objectConstantPoint {m : ℕ} (x : G.cat m 0 0 0) :
    (Canon.GammaSpace.constantPart (vertexDiagram G.stringSpace) {2}).obj
      (Canon.SegalGamma.mk m, op (MultiSimplex.zero 4)) :=
  ⟨objectVertexPoint x, fun _ _ ↦
    Canon.GammaSpace.isConstantAlong_of_vanishing (k := MultiSimplex.zero 4) _ fun _ _ ↦ rfl⟩

/-- The point of the replaced grids at a grid over a point. -/
noncomputable def objectPoint {m : ℕ} (x : G.cat m 0 0 0) : (G.replacedGrids.level m).Object :=
  (G.constantPointMap.app (Canon.SegalGamma.mk m, op (MultiSimplex.zero 4))).app (op ⦋0⦌)
    (objectConstantPoint x)

variable (h : ∀ q, (G.atSecond q).IsStringDiagram)

/-- The point of a grid over a point is that of the grid, moved to the index of objects. -/
theorem objectPoint_eq {m : ℕ} (x : G.cat m 0 0 0) :
    objectPoint x = ((G.replacedGrids.level m).map fromZero.op).app (op ⦋0⦌)
      (G.gridPoint x) := by
  have e : objectConstantPoint x =
      (Canon.GammaSpace.constantPart (vertexDiagram G.stringSpace) {2}).map
        (X := (Canon.SegalGamma.mk m, op (gridIndex 0 0)))
        (Y := (Canon.SegalGamma.mk m, op (MultiSimplex.zero 4))) (𝟙 _, fromZero.op)
        (G.gridVertex x) := Subtype.ext (map_fromZero_stringPoint x).symm
  rw [objectPoint, e]
  exact app_vertex_natural G.constantPointMap
    (p := (Canon.SegalGamma.mk m, op (gridIndex 0 0)))
    (q := (Canon.SegalGamma.mk m, op (MultiSimplex.zero 4))) (𝟙 _, fromZero.op)
    (G.gridVertex x)

include h in
/-- Every component of the objects of the replaced grids contains the point of a grid over a
point. -/
theorem exists_π₀_mk_objectPoint {m : ℕ} (z : (G.replacedGrids.level m).Object) :
    ∃ x : G.cat m 0 0 0, SSet.π₀.mk (objectPoint x) = SSet.π₀.mk z := by
  let back : gridIndex 0 0 ⟶ MultiSimplex.zero 4 := eqToHom gridIndex_zero
  obtain ⟨x, hx⟩ := exists_π₀_mk_gridPoint h (m := m) (a := 0) (q := 0)
    (((G.replacedGrids.level m).map back.op).app (op ⦋0⦌) z)
  refine ⟨x, ?_⟩
  rw [objectPoint_eq]
  refine (π₀_mk_app_congr ((G.replacedGrids.level m).map fromZero.op) hx).trans
    (congrArg SSet.π₀.mk ?_)
  have e : (G.replacedGrids.level m).map back.op ≫ (G.replacedGrids.level m).map fromZero.op =
      𝟙 _ := by
    rw [← (G.replacedGrids.level m).map_comp, ← op_comp, fromZero, eqToHom_trans, eqToHom_refl,
      op_id, CategoryTheory.Functor.map_id]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) z

include h in
/-- Grids over a point joined by an invertible string have points in one component. -/
theorem π₀_mk_objectPoint_eq_of_isInvertibleString {m : ℕ} {x y : G.cat m 0 0 0}
    {f : G.cat m 0 0 1}
    (hf : IsInvertibleString ((G.atSecond ⦋0⦌).column (Canon.SegalGamma.mk m) (op ⦋0⦌)) f)
    (ex : (restrictFunctor ((G.atSecond ⦋0⦌).column (Canon.SegalGamma.mk m) (op ⦋0⦌))
      (SimplexCategory.δ (1 : Fin 2))).obj f ≅ x)
    (ey : (restrictFunctor ((G.atSecond ⦋0⦌).column (Canon.SegalGamma.mk m) (op ⦋0⦌))
      (SimplexCategory.δ (0 : Fin 2))).obj f ≅ y) :
    SSet.π₀.mk (objectPoint x) = SSet.π₀.mk (objectPoint y) := by
  rw [objectPoint_eq, objectPoint_eq]
  exact π₀_mk_app_congr ((G.replacedGrids.level m).map fromZero.op)
    (π₀_mk_gridPoint_eq_of_isInvertibleString h hf ex ey)

end BraidedDualizability.BrTensModel.GridDiagram
