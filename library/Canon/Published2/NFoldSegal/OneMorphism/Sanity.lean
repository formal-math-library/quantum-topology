/-
Tests for `Canon.Published2.NFoldSegal.OneMorphism`.
-/
import Canon.Published2.NFoldSegal.OneMorphism
import Canon.HigherCat.SegalSpace
import Canon.Lemmas.HigherCat.Discrete
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Tests for the source and the target of a 1-morphism

* For the nerve of a category the source and the target of an arrow are its two ends.
* For a simplicial space they are the source and the target of a point of the level `1`.
* The identity of an object has this object as its source and as its target.
-/

namespace Published2.OneMorphismSanity

universe u

open CategoryTheory Simplicial Opposite HigherCat NFoldSegal

/-- A simplicial space, as a 1-uple simplicial space. -/
def ofSimplicial (K : SimplicialObject SSet.{u}) : NUpleSimplicialSpace.{u} 1 :=
  (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ K

/-- The source and the target of an arrow `f : x ⟶ y` of a category are `x` and `y`. -/
theorem source_target_nerve {C : Type u} [Category.{u} C] {x y : C} (f : x ⟶ y) :
    (source (ofSimplicial (nerve C ⋙ discrete))).app (op ⦋0⦌) (ComposableArrows.mk₁ f) =
        ComposableArrows.mk₀ x ∧
      (target (ofSimplicial (nerve C ⋙ discrete))).app (op ⦋0⦌) (ComposableArrows.mk₁ f) =
        ComposableArrows.mk₀ y := by
  constructor
  · exact ComposableArrows.ext₀ rfl
  · exact ComposableArrows.ext₀ rfl

/-- For a simplicial space the source and the target of a 1-morphism are those of a point of its
level `1`. -/
theorem source_target_ofSimplicial (K : SimplicialObject SSet.{u}) (e : (K _⦋1⦌) _⦋0⦌) :
    (source (ofSimplicial K)).app (op ⦋0⦌) e = edgeSource K e ∧
      (target (ofSimplicial K)).app (op ⦋0⦌) e = edgeTarget K e :=
  ⟨rfl, rfl⟩

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1))

/-- The degenerate 1-morphism of an object `x`, its identity, has `x` as source and as target. -/
theorem source_target_identity (x : X.Obj) :
    (source X).app (op ⦋0⦌) ((X.map (toZero _).op).app (op ⦋0⦌) x) = x ∧
      (target X).app (op ⦋0⦌) ((X.map (toZero _).op).app (op ⦋0⦌) x) = x := by
  have h (f : zeroIndex (n + 1) ⟶ (consFunctor n).obj (⦋1⦌, zeroIndex n)) :
      X.map (toZero _).op ≫ X.map f.op = 𝟙 _ := by
    have h' : f ≫ toZero _ = 𝟙 _ :=
      funext fun _ => SimplexCategory.isTerminalZero.hom_ext _ _
    rw [← X.map_comp, ← op_comp, h', op_id, X.map_id]
  exact ⟨ConcreteCategory.congr_hom (NatTrans.congr_app (h _) (op ⦋0⦌)) x,
    ConcreteCategory.congr_hom (NatTrans.congr_app (h _) (op ⦋0⦌)) x⟩

end Published2.OneMorphismSanity
