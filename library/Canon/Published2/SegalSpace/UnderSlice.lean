import Canon.HigherCat.UnderlyingSegal
import Canon.Published2.Decalage.Projection

/-!
# The under-slice of a point of a simplicial space

Let `x` be an object of a Segal space `X`, that is a point of its space `X_0` of objects.  The
arrows of `X` that start at `x`, with the chains of arrows between them, form again a simplicial
space, the under-slice `X_{x/}`.  A chain of `n` arrows in it is a chain of `n + 1` arrows of `X`
whose first vertex is `x`.  In a Segal space this condition is taken up to homotopy: the
under-slice is the homotopy fibre over `x` of the map from the décalage of `X` to `X_0` that keeps
the first vertex.

## Main definitions

* `Published2.SegalSpace.under X x`: the under-slice.
* `Published2.SegalSpace.under.proj X x`: its projection to `X`.
* `Published2.SegalSpace.under.map f x`: the map of under-slices induced by a map of simplicial
  spaces.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace Published2.SegalSpace

/-- The *under-slice* `X_{x/}` of a point `x` of the space `X_0` of a simplicial space `X`: the
simplicial space whose level `n` is the homotopy fibre over `x` of the map `X_{n + 1} ⟶ X_0` along
the first vertex.  A point of level `n` is a point of `X_{n + 1}` with a path in `X_0` from its
first vertex to `x`; so a point of level `0` is an arrow of `X` that starts at `x` up to a path.

See more: standard textbooks
Convention: `X` is any simplicial space, and the homotopy fibre is the path-space model `hoPullback`, with the path running from the first vertex to `x`; it is the homotopy fibre when the levels of `X` are Kan complexes, as they are for a Segal space. -/
noncomputable def under (X : SimplicialObject SSet.{u}) (x : (X _⦋0⦌) _⦋0⦌) :
    SimplicialObject SSet.{u} :=
  hoPullbackFunctor ((Decalage.vertex SSet.{u}).app X)
    ((SimplicialObject.const SSet.{u}).map (SSet.const x : Δ[0] ⟶ X _⦋0⦌))

/-- The projection of the under-slice of `x` to `X`, which forgets the first vertex: an arrow that
starts at `x` goes to its end.

See more: standard textbooks -/
noncomputable def under.proj (X : SimplicialObject SSet.{u}) (x : (X _⦋0⦌) _⦋0⦌) :
    under X x ⟶ X :=
  hoPullbackFunctor.fst _ _ ≫ (Decalage.proj SSet.{u}).app X

/-- The map from the under-slice of `x` to the under-slice of the image of `x` that is induced by a
map `f` of simplicial spaces: it applies `f` to the chains and to the paths.

See more: standard textbooks -/
noncomputable def under.map {X Y : SimplicialObject SSet.{u}} (f : X ⟶ Y) (x : (X _⦋0⦌) _⦋0⦌) :
    under X x ⟶ under Y ((f.app (op ⦋0⦌)).app (op ⦋0⦌) x) :=
  hoPullbackFunctor.map ((Decalage.dec SSet.{u}).map f) (𝟙 _)
    ((SimplicialObject.const SSet.{u}).map (f.app (op ⦋0⦌)))
    ((Decalage.vertex SSet.{u}).naturality f).symm (by
      rw [Category.id_comp, ← Functor.map_comp, SSet.const_comp])

end Published2.SegalSpace
