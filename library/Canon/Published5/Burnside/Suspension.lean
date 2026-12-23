/-
The suspension of a spatial refinement of a diagram in the Burnside category.
-/
import Canon.Lemmas.Burnside.RefinementOfBoxes

/-!
# Suspension of spatial refinements

A `k`-dimensional spatial refinement of a diagram `F` in the Burnside category gives one of
dimension `k + 1`: every little box `B` is replaced by the product `[0, 1] × B`, and the maps of
wedges are the disjoint box maps of the new boxes, which are the suspensions of the old maps.

## Main definitions

* `Published5.Burnside.SpatialRefinement.suspendBoxes B`: the products `[0, 1] × B` for the little
  boxes of a family.
* `Published5.Burnside.SpatialRefinement.suspend R`: the suspension of a spatial refinement.
-/

universe v u₁ u

open CategoryTheory BoxMap Burnside

namespace Published5

namespace Burnside

variable {k : ℕ}

/-- The collection of the products `[0, 1] × B_a` for the boxes `B_a` of a collection, as a
continuous map of spaces of collections of little boxes. -/
def intervalProd {A X : Type*} (s : A → X) : C(Config k s, Config (k + 1) s) where
  toFun e := Config.ofCoord s (fun a => Fin.cons 0 (e.lower a)) (fun a => Fin.cons 1 (e.upper a))
    (fun a => Fin.forall_fin_succ.2 ⟨le_rfl, e.lower_nonneg a⟩)
    (fun a => Fin.forall_fin_succ.2 ⟨zero_lt_one, e.lower_lt_upper a⟩)
    (fun a => Fin.forall_fin_succ.2 ⟨le_rfl, e.upper_le_one a⟩)
    fun _ _ hab h => (e.exists_lt_of_ne hab h).imp' Fin.succ fun _ => id
  continuous_toFun := Config.continuous_iff.2
    ⟨continuous_pi fun a => Continuous.finCons (A := fun _ => ℝ) continuous_const
      ((continuous_apply a).comp Config.continuous_lower),
    continuous_pi fun a => Continuous.finCons (A := fun _ => ℝ) continuous_const
      ((continuous_apply a).comp Config.continuous_upper)⟩

/-- The product of the interval with the full unit box is the full unit box. -/
theorem intervalProd_unitBox (X : FiniteSet.{u}) :
    intervalProd _ (unitBox k X) = unitBox (k + 1) X :=
  Config.ext' (funext fun _ => funext (Fin.forall_fin_succ.2 ⟨rfl, fun _ => rfl⟩))
    (funext fun _ => funext (Fin.forall_fin_succ.2 ⟨rfl, fun _ => rfl⟩))

/-- The products of the interval with a composite collection of little boxes are the composite of
the products with the interval. -/
theorem intervalProd_boxComp {X Y Z : FiniteSet.{u}} {A : X ⟶ Y} {B : Y ⟶ Z}
    (e₂ : Config k B.source) (e₁ : Config k A.source) :
    intervalProd _ (boxComp e₂ e₁) = boxComp (intervalProd _ e₂) (intervalProd _ e₁) := by
  refine Config.ext' (funext fun x => funext (Fin.forall_fin_succ.2 ?_))
    (funext fun x => funext (Fin.forall_fin_succ.2 ?_)) <;>
  simp [intervalProd, boxComp, Config.comp, Config.ofCoord]

variable {C : Type u₁} [Category.{v} C]
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}}

/-- The little boxes of the suspension: every box `B` of a family of collections of little boxes
for the diagram `F`, for every sequence of composable morphisms and all parameters, is replaced by
the product `[0, 1] × B`.

See more: lawson-lipshitz-sarkar-burnside p.53 -/
def SpatialRefinement.suspendBoxes (B : LittleBoxes F k) : LittleBoxes F (k + 1) :=
  fun _ _ p => (intervalProd _).comp (B p)

/-- The suspension of a `k`-dimensional spatial refinement of the diagram `F` in the Burnside
category: the `(k + 1)`-dimensional spatial refinement of `F` whose little boxes are the products
`[0, 1] × B` for the little boxes `B` of `R`, and whose maps are the disjoint box maps of these, so
that they are the suspensions of the maps of `R`.

See more: lawson-lipshitz-sarkar-burnside p.45
See more: lawson-lipshitz-sarkar-burnside p.53
Convention: a sphere is a cube modulo its boundary, and the new coordinate is the first one: the box map of `[0, 1] × B` is the suspension of the box map of `B`. -/
noncomputable def SpatialRefinement.suspend (R : SpatialRefinement F k) :
    SpatialRefinement F (k + 1) :=
  SpatialRefinement.ofBoxes (suspendBoxes R.boxes)
    (fun x t => by
      rw [← intervalProd_unitBox]
      exact congrArg (intervalProd _) (R.boxes_nil x t))
    (fun p f g q t ht => (congrArg (intervalProd _) (R.boxes_zero p f g q t ht)).trans
      (congrArg (relabel _) (intervalProd_boxComp _ _)))
    (fun p f g q t ht => congrArg (intervalProd _) (R.boxes_one p f g q t ht))
    (fun q t => congrArg (intervalProd _) (R.boxes_id_first q t))
    (fun p q t hp hq => congrArg (intervalProd _) (R.boxes_id_middle p q t hp hq))
    (fun p t => congrArg (intervalProd _) (R.boxes_id_last p t))

end Burnside

end Published5
