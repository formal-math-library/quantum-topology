import Canon.Lemmas.StatementNotions.WebsterWilliamson.SystemHom.RightDerived

/-!
# The complex `RHom(K, L)` of two complexes of Weil sheaves on a quotient stack

The complex `Hom(K, L)` of the sheaves of maps between two complexes of Weil sheaves has a right
derived functor `RHom(K, L)` in both variables.

## Main definitions

* `WebsterWilliamson.Weil.derivedHomSystem S F R`: the functor `RHom` of two complexes of Weil
  sheaves.
-/

open CategoryTheory DerivedCategory

noncomputable section

namespace WebsterWilliamson.Weil

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (R : Type) [CommRing R]

/-- The functor `RHom` of two complexes `K` and `L` of Weil sheaves on a quotient stack: the right
derived functor, in both variables, of the complex `Hom(K, L)` of the sheaves of maps. Both
complexes are bounded below.

See more: decataldo-migliorini-decomposition p.86 -/
def derivedHomSystem : (Plus (WeilSystem S F R))ᵒᵖ × Plus (WeilSystem S F R) ⥤
    DerivedCategory (WeilSystem S F R) :=
  derivedBifunctor (homSystem S F R)

end WebsterWilliamson.Weil
