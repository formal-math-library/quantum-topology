/-
The source and the target of a 1-morphism of an n-fold Segal space.
-/
import Canon.CobordismProgram.OneMorphisms

/-!
# The source and the target of a 1-morphism

The 1-morphisms of an n-fold Segal space `X` are the points of its level `(1, 0, …, 0)` and its
objects are the points of its level `(0, …, 0)`.  The two face maps from the former to the latter
send a 1-morphism to its source and to its target.

## Main definitions

* `Published2.NFoldSegal.source X`, `Published2.NFoldSegal.target X`: the two maps of spaces.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace Published2.NFoldSegal

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1))

/-- The *source* map of an (n+1)-uple simplicial space, from its space of 1-morphisms to its space
of objects: it restricts a 1-morphism to the vertex `0` in the first direction.  On points it sends
a 1-morphism to the object at which it starts.

See more: calaque-scheimbauer-infinity-n-cobordisms p.7
Convention: the source has the case of simplicial spaces; 1-morphisms are those of the first direction. -/
def source : CobordismProgram.oneMorphisms X ⟶ X.obj (op (zeroIndex (n + 1))) :=
  X.map (Quiver.Hom.op fun _ => SimplexCategory.const ⦋0⦌ _ 0)

/-- The *target* map of an (n+1)-uple simplicial space, from its space of 1-morphisms to its space
of objects: it restricts a 1-morphism to the vertex `1`, the last one, in the first direction.  On
points it sends a 1-morphism to the object at which it ends.

See more: calaque-scheimbauer-infinity-n-cobordisms p.7
Convention: the source has the case of simplicial spaces; 1-morphisms are those of the first direction. -/
def target : CobordismProgram.oneMorphisms X ⟶ X.obj (op (zeroIndex (n + 1))) :=
  X.map (Quiver.Hom.op fun _ => SimplexCategory.const ⦋0⦌ _ (Fin.last _))

end Published2.NFoldSegal
