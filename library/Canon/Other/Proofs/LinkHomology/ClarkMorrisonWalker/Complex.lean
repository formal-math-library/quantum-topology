import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.SquareZero
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Bracket

/-!
# The disoriented Khovanov complex

The cube of disoriented smoothings squares to zero for every diagram code, so its layers form a
complex.
-/

namespace Canon.ClarkMorrisonWalker

open CategoryTheory

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- The disoriented Khovanov complex of a diagram with ordered crossings: in height `r` the
disoriented smoothings of the states with `r` plus the number of negative crossings `1`-smoothings,
each shifted in quantum grading by its `stateShift`, and the signed saddles as differential.



-/
noncomputable def disorientedComplex (D : LinkDiagram)
    (h : IsSquareZero R ω D := isSquareZero R ω D) :
    CochainComplex (Mat_ (UndottedDisorientedCob R ω)) ℤ :=
  CochainComplex.of (bracketObj R ω D) (bracketHom R ω D) h

end Canon.ClarkMorrisonWalker
