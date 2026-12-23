import Canon.HigherCat.SegalSpace

/-!
# Homotopy equivalences between two objects of a simplicial space

Among the arrows of a simplicial space from one object to another, those that are invertible up to
homotopy form a simplicial subset of the space of arrows.
-/

universe u

open CategoryTheory Simplicial HigherCat

namespace Published2.SegalSpace

/-- The space `hoequiv(x, y)` of homotopy equivalences from an object `x` of a simplicial space `X`
to an object `y`: the part of the space of arrows from `x` to `y` that lies over the invertible
arrows. When `X` is a complete Segal space, it has the homotopy type of the space of paths from `x`
to `y` in `X₀`.

See more: rezk-model-homotopy-theory p.14
Convention: a simplex belongs to `hoequiv(x, y)` when all its vertices are homotopy equivalences; if the levels of `X` are Kan complexes, this is the union of components of the source. -/
noncomputable def hoequiv (X : SimplicialObject SSet.{u}) (x y : (X _⦋0⦌) _⦋0⦌) :
    (mapSpace X x y).Subcomplex :=
  (invSpace X).preimage (hoPullback.fst _ _)

end Published2.SegalSpace
