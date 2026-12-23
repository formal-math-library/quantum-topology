import Canon.AlgebraicTopology.SimplicialSet.Bisimplicial

/-!
# The diagonal of a simplicial diagram of simplicial sets

A simplicial object in the diagrams of simplicial sets of shape `D` has a bisimplicial set at each
object of `D`. Their diagonals form one diagram of simplicial sets.

## Main definitions

* `Published2.DiagramDiagonal.diagonal D`: the objectwise diagonal, as a functor.
-/

universe w v u

open CategoryTheory

namespace Published2.DiagramDiagonal

/-- The *diagonal* of a simplicial object `X` in the diagrams of simplicial sets of shape `D`, as a
functor of `X`. It is formed objectwise: at an object `d` of `D` it is the diagonal of the
bisimplicial set with `(p, q)`-simplices the `q`-simplices of `X_p(d)`. So the `q`-simplices of
the diagonal at `d` are the `q`-simplices of `X_q(d)`.

See more: grady-pavlov-extended-field-theories-local p.36
Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.95.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), §2.1.8;
Stevenson, Covariant model structures and simplicial localization, arXiv:1512.04815 -/
def diagonal (D : Type w) [Category.{v} D] :
    SimplicialObject (D ⥤ SSet.{u}) ⥤ D ⥤ SSet.{u} :=
  flipFunctor _ _ _ ⋙ (Functor.whiskeringRight D _ _).obj (Functor.uncurry ⋙ BisSet.diagonal)

end Published2.DiagramDiagonal
