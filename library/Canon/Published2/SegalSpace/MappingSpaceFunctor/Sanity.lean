import Canon.HigherCat.HoArrow
import Canon.Lemmas.SharedLemmasB.MappingSpaces
import Canon.Lemmas.HigherCat.DiscreteMapSpace
import Canon.Lemmas.HigherCat.PathArrow
import Canon.Published2.SegalSpace.MappingSpaceFunctor
import Canon.Published3.SegalSpace.MappingSpace
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The mapping space as a functor: tests
-/

namespace Published2.SegalSpace.MappingSpaceFunctorSanity

universe u v

open CategoryTheory Simplicial Opposite HigherCat HomotopicalAlgebra MonoidalCategory
  CartesianMonoidalCategory
open scoped SSet.modelCategoryQuillen

/-- In a simplicial set, as a simplicial space with discrete levels, the arrows from `x` to `y` are,
up to homotopy, the edges from `x` to `y`. -/
theorem card_π₀_comp_discrete (Y : SSet.{u}) (x y : Y _⦋0⦌) :
    Nat.card (SSet.π₀ (mappingSpace.obj (objectPairs.elementsMk (Y ⋙ discrete) (x, y)))) =
      Nat.card (Y.Edge x y) :=
  have h := Nat.card_congr (Equiv.ofBijective _ (bijective_π₀_mk_edgePoint x y))
  h.symm

/-- In the nerve of a category, they are the morphisms from `a` to `b`. -/
theorem card_π₀_nerve (C : Type u) [Category.{v} C] (a b : C) :
    Nat.card (SSet.π₀ (mappingSpace.obj
      (objectPairs.elementsMk (nerve C ⋙ discrete) (nerveEquiv.symm a, nerveEquiv.symm b)))) =
        Nat.card (a ⟶ b) :=
  (card_π₀_comp_discrete (nerve C) _ _).trans (Nat.card_congr nerve.homEquiv)

/-- The image of an arrow from `x` to `y` under the map of mapping spaces induced by `φ` is its
image under `φ`. -/
theorem map_fst {p q : objectPairs.{u}.Elements} (φ : p ⟶ q) :
    mappingSpace.map φ ≫ (hoPullback.fst _ _ : mapSpace q.1 _ _ ⟶ _) =
      (hoPullback.fst _ _ : mapSpace p.1 _ _ ⟶ _) ≫ φ.1.app (op ⦋1⦌) := by
  simp [mappingSpace, mapSpace]

/-- An arrow `e` from `x` to `y` goes to the arrow `φ e` between the images. -/
theorem map_point {X Y : SimplicialObject SSet.{u}} (φ : X ⟶ Y) {x y : (X _⦋0⦌) _⦋0⦌}
    (e : (X _⦋1⦌) _⦋0⦌) (hx : edgeSource X e = x) (hy : edgeTarget X e = y) :
    (mappingSpace.map (CategoryOfElements.homMk (objectPairs.elementsMk X (x, y))
      (objectPairs.elementsMk Y (objectPairs.map φ (x, y))) φ rfl)).app (op ⦋0⦌)
        (mapSpace.point X e hx hy) = mapSpace.point Y ((φ.app (op ⦋1⦌)).app (op ⦋0⦌) e)
          ((edgeSource_map φ e).trans (congrArg _ hx)) ((edgeTarget_map φ e).trans (congrArg _ hy)) :=
  mapSpace.map_point φ e hx hy

/-- The map and its version `chainSpace.map` for strict fibres of n-uple simplicial spaces both send
an arrow to its image. -/
theorem map_fst_and_map_ι {p q : objectPairs.{u}.Elements} (φ : p ⟶ q) {n : ℕ}
    {V W : NUpleSimplicialSpace.{u} (n + 1)} (F : V ⟶ W) {a b : V.Obj} {a' b' : W.Obj}
    (h : ∀ i, NUpleSimplicialSpace.objMap F (![a, b] i) = ![a', b'] i) :
    mappingSpace.map φ ≫ (hoPullback.fst _ _ : mapSpace q.1 _ _ ⟶ _) =
        (hoPullback.fst _ _ : mapSpace p.1 _ _ ⟶ _) ≫ φ.1.app (op ⦋1⦌) ∧
      Published3.SegalSpace.chainSpace.map F h ≫ Published3.SegalSpace.chainSpace.ι ![a', b'] =
        Published3.SegalSpace.chainSpace.ι ![a, b] ≫
          (NUpleSimplicialSpace.curryMap F).app (op ⦋1⦌) :=
  ⟨map_fst φ, rfl⟩

/-- For a map of simplicial sets, as simplicial spaces with discrete levels, that takes `x` to `x'`
and `y` to `y'`, the induced map takes an edge to its image. -/
theorem map_edgePoint {Y Z : SSet.{u}} (φ : Y ⟶ Z) {x y : Y _⦋0⦌} {x' y' : Z _⦋0⦌}
    (hx : φ.app (op ⦋0⦌) x = x') (hy : φ.app (op ⦋0⦌) y = y') (e : Y.Edge x y) :
    SSet.π₀.mk ((mappingSpace.map (CategoryOfElements.homMk (F := objectPairs)
      ⟨Y ⋙ discrete, x, y⟩ ⟨Z ⋙ discrete, x', y'⟩ (Functor.whiskerRight φ discrete)
      (Prod.ext hx hy))).app (op ⦋0⦌) (edgePoint e)) =
        SSet.π₀.mk (edgePoint ((e.map φ).ofEq hx hy)) := by
  refine (π₀_mk_eq_mk_edgePoint_iff (Y := Z) (x := x') (y := y') _ _).2 ?_
  have h := map_fst (CategoryOfElements.homMk (F := objectPairs) ⟨Y ⋙ discrete, x, y⟩
    ⟨Z ⋙ discrete, x', y'⟩ (Functor.whiskerRight φ discrete) (Prod.ext hx hy))
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) (edgePoint e)).trans
    (congrArg (φ.app (op ⦋1⦌)) (fst_edgePoint e))

/-- For a simplicial space whose source and target map is a fibration, the mapping space is, up to
weak equivalence, the fibre of this map, and the induced maps agree. -/
theorem exists_isWeakEquivalence_fibre {X Y : SimplicialObject SSet.{u}} (φ : X ⟶ Y)
    (x y : (X _⦋0⦌) _⦋0⦌) [Fibration (lift (X.δ (1 : Fin 2)) (X.δ 0))]
    [Fibration (lift (Y.δ (1 : Fin 2)) (Y.δ 0))] :
    ∃ (f : Export.fibreMappingSpace X x y ⟶
          mappingSpace.obj (objectPairs.elementsMk X (x, y)))
        (g : Export.fibreMappingSpace Y ((φ.app _).app _ x) ((φ.app _).app _ y) ⟶
          mappingSpace.obj (objectPairs.elementsMk Y (objectPairs.map φ (x, y)))),
      IsWeakEquivalence f ∧ IsWeakEquivalence g ∧
        f ≫ mappingSpace.map (CategoryOfElements.homMk (objectPairs.elementsMk X (x, y))
          (objectPairs.elementsMk Y (objectPairs.map φ (x, y))) φ rfl) =
            Export.fibreMappingSpace.map φ x y ≫ g := by
  refine ⟨SharedLemmasB.toMapSpace X x y, SharedLemmasB.toMapSpace Y _ _,
    SharedLemmasB.isWeakEquivalence_toMapSpace X x y, SharedLemmasB.isWeakEquivalence_toMapSpace Y _ _,
    ?_⟩
  refine (hoPullback.lift_map _ (φ.app (op ⦋1⦌)) (𝟙 _) (φ.app (op ⦋0⦌) ⊗ₘ φ.app (op ⦋0⦌))
    (by ext : 1 <;> simp) (by ext : 1 <;> simp [SSet.const_comp] <;> rfl)).trans
      (Eq.trans ?_ (hoPullback.comp_lift _ _).symm)
  congr 1
  · exact (Export.fst_fibreMappingSpace_map φ x y).symm
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The map of mapping spaces between the images of `x` and of `y`. -/
theorem map_eq {X Y : SimplicialObject SSet.{u}} (φ : X ⟶ Y) (x y : (X _⦋0⦌) _⦋0⦌) :
    mappingSpace.map (CategoryOfElements.homMk (objectPairs.elementsMk X (x, y))
      (objectPairs.elementsMk Y (objectPairs.map φ (x, y))) φ rfl) = mapSpace.map φ x y :=
  rfl

end Published2.SegalSpace.MappingSpaceFunctorSanity
