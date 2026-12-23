import Canon.Other.Proofs.Lemmas.Skein.LaminationNumbering
import Canon.Other.Proofs.Skein.Marked.Localization
import Canon.Other.Proofs.Skein.Marked.QuantumAlgebra

/-!
# Quantum bracelets in the localised skein algebra

When the boundary curves are inverted, an integer lamination may give negative integers to some of
its boundary curves. The bracelet of such a lamination is the quotient of the bracelet of the other
curves by the bangle of these, scaled so that the arcs of the quotient have simultaneous ends.

## Main definitions

* `Canon.MarkedSurface.localizedBracelets`.
-/

noncomputable section

open scoped LaurentPolynomial

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- Some of the curves of a lamination, in the old order, with their integers. -/
def IntegerLamination.restrict (X : IntegerLamination S) (A : Finset (Fin X.numCurves)) :
    IntegerLamination S where
  toCurveDiagram := X.toCurveDiagram.select (A.orderEmbOfFin rfl) (A.orderEmbOfFin rfl).injective
  isIrreducible :=
    ⟨fun i j s hs t ht h => (X.isIrreducible.1 _ _ s hs t ht h).imp
      (fun e => (A.orderEmbOfFin rfl).injective e) id,
      fun i => X.isIrreducible.2 (A.orderEmbOfFin rfl i)⟩
  weight i := X.weight (A.orderEmbOfFin rfl i)
  weight_pos i := X.weight_pos _
  not_isotopic i j h := X.not_isotopic (A.orderEmbOfFin rfl i) (A.orderEmbOfFin rfl j)
    fun e => h ((A.orderEmbOfFin rfl).injective e)

variable (S) in
/-- The quantum bracelets of the localised skein algebra of a surface with all marked points on
the boundary and one at least on each component of the boundary: a lamination `X` gives each curve
of a set `A` of its boundary curves the negative of its integer, and then stands for the quotient
`x` of the bracelet `m` of the curves outside `A` by the bangle `y` of those in `A`, with
`x y = v^s m` and `y x = v^(-s) m` for an integer `s`.


-/
def localizedBracelets (_hS : S.BoundaryMarked)
    (_hC : ∀ x ∈ S.boundary, ∃ p ∈ S.marked, p ∈ connectedComponentIn S.boundary x) :
    Set (LocalizedSkeinAlgebra S ℤ[T;T⁻¹] halfVariable) :=
  {x | ∃ (X : IntegerLamination S) (A : Finset (Fin X.numCurves)) (s : ℤ),
    (∀ i ∈ A, (X.single i).IsBoundaryCurve) ∧
    x * MullerAlgebra.toLocalized _ _ ((X.restrict A).quantumBangle _ halfVariable) =
      ((halfVariable ^ s : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) •
        MullerAlgebra.toLocalized _ _ ((X.restrict Aᶜ).quantumBracelet _ halfVariable) ∧
    MullerAlgebra.toLocalized _ _ ((X.restrict A).quantumBangle _ halfVariable) * x =
      ((halfVariable ^ (-s) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) •
        MullerAlgebra.toLocalized _ _ ((X.restrict Aᶜ).quantumBracelet _ halfVariable)}

end Canon.MarkedSurface

end
