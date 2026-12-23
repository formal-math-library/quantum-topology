import Canon.AlgebraicTopology.SimplicialSet.Bisimplicial
import Canon.Published2.BisimplicialObject
import Canon.Published2.DiagramDiagonal
import Canon.Published2.GammaSpace.Bar

/-!
# Tests of the diagonal of a bisimplicial object

* The objects and the structure maps of the diagonal, also for a family of bisimplicial objects.
* The diagonal of an object that is constant in one direction.
* For bisimplicial sets, and for simplicial diagrams of simplicial sets, it is the diagonal of the
  library; for the bar construction of a Γ-space it is the classifying space.
-/

namespace Published2.BisimplicialObject.Sanity

universe v u w v' u'

open CategoryTheory Opposite Simplicial

variable {C : Type u} [Category.{v} C]

/-- The objects of the diagonal. -/
theorem diagonal_obj (X : SimplicialObject (SimplicialObject C)) (n : SimplexCategoryᵒᵖ) :
    ((diagonal C).obj X).obj n = (X.obj n).obj n :=
  rfl

/-- The structure maps of the diagonal. -/
theorem diagonal_map (X : SimplicialObject (SimplicialObject C)) {m n : SimplexCategoryᵒᵖ}
    (f : m ⟶ n) : ((diagonal C).obj X).map f = (X.map f).app m ≫ (X.obj n).map f :=
  rfl

/-- The diagonals of a family of bisimplicial objects. -/
theorem comp_diagonal {J : Type u'} [Category.{v'} J]
    (F : J ⥤ SimplicialObject (SimplicialObject C)) (j : J) (n : SimplexCategoryᵒᵖ) :
    ((F ⋙ diagonal C).obj j).obj n = ((F.obj j).obj n).obj n :=
  rfl

/-- The diagonal of an object that is constant in the first direction. -/
theorem diagonal_const (Y : SimplicialObject C) :
    Nonempty ((diagonal C).obj ((Functor.const _).obj Y) ≅ Y) :=
  ⟨NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by simp [diagonal]⟩

/-- The diagonal of an object that is constant in the second direction. -/
theorem diagonal_comp_const (Y : SimplicialObject C) :
    Nonempty ((diagonal C).obj (Y ⋙ Functor.const _) ≅ Y) :=
  ⟨NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by simp [diagonal]⟩

/-- The diagonal of a bisimplicial set. -/
theorem diagonal_type (X : SimplicialObject (SimplicialObject (Type u))) :
    (diagonal (Type u)).obj X = BisSet.diagonal.obj (Functor.uncurry.obj X) :=
  rfl

/-- The objectwise diagonal of a simplicial object in diagrams of simplicial sets. -/
theorem diagonal_diagram (D : Type u') [Category.{v'} D] :
    DiagramDiagonal.diagonal.{u', v', u} D =
      flipFunctor _ _ _ ⋙ (Functor.whiskeringRight D _ _).obj (diagonal (Type u)) :=
  rfl

/-- The classifying space of a Γ-space is the diagonal of its bar construction. -/
theorem diagonal_bar (A : HigherCat.SegalGamma ⥤ SSet.{u}) :
    (diagonal (Type u)).obj (GammaSpace.bar A) = GammaSpace.classifyingSpace A :=
  rfl

end Published2.BisimplicialObject.Sanity
