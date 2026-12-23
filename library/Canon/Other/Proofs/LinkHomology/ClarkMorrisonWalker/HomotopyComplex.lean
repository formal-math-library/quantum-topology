import Canon.Other.Proofs.Knot.Cobordism.Category
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Complex
import Mathlib.Algebra.Homology.HomotopyCategory

/-!
# Disoriented complexes up to homotopy

The category of complexes of formal sums of disoriented diagrams up to homotopy, and the object
of it that a drawn diagram gives.
-/

noncomputable section

open CategoryTheory

namespace Canon.ClarkMorrisonWalker

/-- The category of complexes of formal sums of disoriented diagrams: a morphism is the class, up
to chain homotopy, of a chain map, which keeps the homological height. Its quantum degree is not
restricted, so the cup, cap and saddle, of degrees `1`, `1` and `-1`, are morphisms between
one-term complexes, and the map of a cobordism has that of its Euler characteristic. Entries are
graded by `UndottedDisorientedCob.ofDegree`; between complexes with differentials of degree zero,
the classes of degree zero are the degree-zero chain maps up to degree-zero homotopy.




-/
def DisorientedKom (R : Type) [CommRing R] (ω : Rˣ) : Type _ :=
  HomotopyCategory (Mat_ (UndottedDisorientedCob R ω)) (ComplexShape.up ℤ)
deriving Category, Preadditive

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- The disoriented complex of a drawn diagram, up to homotopy. The argument `hX` is a proposition
that always holds, by `isSquareZero`, which is its default.



-/
def _root_.Canon.DrawnDiagram.disorientedKh (X : DrawnDiagram)
    (hX : IsSquareZero R ω X.diagram := isSquareZero R ω X.diagram) : DisorientedKom R ω :=
  (HomotopyCategory.quotient _ _).obj (disorientedComplex X.diagram hX)

end Canon.ClarkMorrisonWalker
