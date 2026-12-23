import Canon.Lemmas.Links2.CoherentDiagram.Identification
import Canon.Published2.CoherentDiagram.SimplicialFunctor

/-!
# Tests for the simplicial functor of a homotopy coherent diagram

* For a finite linear order the homotopy coherent diagrams are the simplicial functors from
  Mathlib's simplicial thickening to the singular simplicial category.
* A path, as a vertex, goes to the value of the diagram at its indicator function.
-/

namespace Published2.CoherentSimplicialFunctorTests

open CategoryTheory TopologicalThickening CoherentDiagram Opposite Simplicial

universe v u

variable {J : Type v} [LinearOrder J] {C : Type u} [EnrichedCategory TopCat.{v} C]

attribute [local instance] topologicalThickening

/-- The identification of the homotopy coherent diagrams with the simplicial functors. -/
theorem bijective_toSimplicialFunctor [Finite J] :
    Function.Bijective (toSimplicialFunctor (J := J) (C := C)) :=
  (simplicialFunctorEquiv J C).bijective

open scoped Classical in
/-- The value at a path. -/
theorem toSimplicialFunctor_vertex (F : CoherentDiagram J C) {i j : SimplicialThickening J} (I : i ⟶ j)
    (p : Cube i.as j.as) (hp : ∀ k, p.1 k = if k ∈ I.I then 1 else 0) :
    TopCat.toSSetObj₀Equiv (X := F.obj i.as ⟶[TopCat.{v}] F.obj j.as)
      ((F.toSimplicialFunctor.map i j).app (op ⦋0⦌) (ComposableArrows.mk₀ I)) =
        F.map i.as j.as p :=
  congrArg (F.map i.as j.as)
    (Subtype.ext (funext fun k => (Cube.ofChain_zero _ _ k).trans (hp k).symm))

end Published2.CoherentSimplicialFunctorTests
