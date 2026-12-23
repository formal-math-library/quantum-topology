import Canon.Lemmas.CobordismLurie.InvertibleMorphisms.EssentiallyConstant
import Canon.Lemmas.HigherCat.InvertibleComponent
import Canon.Lemmas.HigherCat.OneFold
import Canon.Published2.NUple.Morphisms

/-!
# Tests for the morphisms of one dimension of a higher category

For a simplicial space, read as a 1-uple one, the simplicial space of 1-morphisms is the space
itself. For an n-uple simplicial space the simplicial space of `j`-morphisms is its slice in the
`j`-th direction, with `1` in front and `0` behind.  A map of n-uple simplicial spaces acts on the
`j`-morphisms as it does on the points of the level `(1, …, 1, 0, …, 0)`, and sends invertible
`j`-morphisms to invertible ones.
-/

namespace Published2.NUple

namespace MorphismsSanity

universe u

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace Opposite Simplicial

/-- The 1-morphisms of a simplicial space are its arrows: the simplicial space of 1-morphisms is the
space itself. -/
theorem ofSimplicial_comp_morphisms :
    ofSimplicial.{u} ⋙ morphisms 1 1 = 𝟭 (SimplicialObject SSet.{u}) :=
  rfl

/-- The simplicial space of `(i + 1)`-morphisms is the slice in the direction `i`, with the entries
`1` in front of it and `0` behind it. -/
theorem obj_eq_slice {n : ℕ} (X : NUpleSimplicialSpace.{u} n) (i : Fin n) :
    (morphisms (i + 1) n).obj X = X.slice i (zeroAfter i fun _ => ⦋1⦌) :=
  CobordismLurie.cellLine_succ_eq_slice X i

/-- A map sends invertible `j`-morphisms to invertible `j`-morphisms. -/
theorem isInvertible_map {j n : ℕ} {X Y : NUpleSimplicialSpace.{u} n} (f : X ⟶ Y)
    {e : (((morphisms j n).obj X) _⦋1⦌) _⦋0⦌} (he : IsInvertible ((morphisms j n).obj X) e) :
    IsInvertible ((morphisms j n).obj Y) ((((morphisms j n).map f).app (op ⦋1⦌)).app (op ⦋0⦌) e) :=
  IsInvertible.map _ he

end MorphismsSanity

end Published2.NUple
