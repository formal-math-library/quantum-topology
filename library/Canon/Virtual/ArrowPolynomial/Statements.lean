/-
The theorems on the arrow polynomial.
-/
import Canon.Virtual.ArrowPolynomial
import Canon.Virtual.SupportingGenus

/-!
# The arrow polynomial: statements

Invariance of the arrow polynomial, its specialisation to the bracket, and the two bounds given
by its `k`-degree.  In the invariance and in the two bounds the diagrams have at least one
component; the specialisation holds for every diagram.
-/

open LaurentPolynomial

namespace Virtual.OrientedDiagram

/-- Invariance of the arrow polynomial: diagrams of one virtual link have equal `W`; the
unnormalised polynomial is kept by isotopy, by the classical moves II and III and by the virtual
and mixed moves; a classical first move changes the writhe by 1 and multiplies it by `-A³` when
the writhe goes up and by `-A⁻³` when it goes down.

Catalogue: qt-thm-w-invariance-of-the-dyekauffman-arrow-polynomial
First proved or stated (we believe): Kauffman (2007), An Extended Bracket Polynomial for Virtual Knots and Links [April 2008 version, simple extended bracket]; Miyazawa (2008), A multi-variable polynomial invariant for virtual knots and links [independently, by a different definition]; Dye, Kauffman (2009), Virtual crossing number and the arrow polynomial [second proof]. -/
theorem arrowPolynomial_invariant (X Y : OrientedDiagram) (hX : 0 < X.code.numComponentsB) :
    (X.Equivalent Y → X.arrowPolynomial = Y.arrowPolynomial) ∧
      (X.IsPlanarIsotopic Y ∨ X.IsClassicalMove2 Y ∨ X.IsClassicalMove3 Y ∨ X.IsVirtualMove Y →
        X.arrowBracket = Y.arrowBracket) ∧
      (X.IsClassicalMove1 Y →
        (Y.writhe = X.writhe + 1 ∧
            Y.arrowBracket = MvPolynomial.C (-T 3) * X.arrowBracket) ∨
          (Y.writhe = X.writhe - 1 ∧
            Y.arrowBracket = MvPolynomial.C (-T (-3)) * X.arrowBracket)) :=
  sorry

/-- At `K_i = 1` for all `i` the arrow polynomial becomes the bracket of the virtual diagram, for
the unnormalised and for the normalised polynomials.

Catalogue: qt-thm-w-specialising-the-arrow-polynomial-at-k-i-1-gives
First proved or stated (we believe): Kauffman (2007), An Extended Bracket Polynomial for Virtual Knots and Links [April 2008 version, simple extended bracket]; Miyazawa (2008), A multi-variable polynomial invariant for virtual knots and links [independently, by a different definition]. -/
theorem eval_one_arrowPolynomial (X : OrientedDiagram) :
    MvPolynomial.eval (fun _ : ℕ+ => (1 : ℤ[T;T⁻¹])) X.arrowBracket = X.bracket ∧
      MvPolynomial.eval (fun _ : ℕ+ => (1 : ℤ[T;T⁻¹])) X.arrowPolynomial = X.normalizedBracket :=
  sorry

/-- The maximal `k`-degree of the arrow polynomial of every diagram of a virtual link is at most
the virtual crossing number of the link.

Catalogue: qt-thm-w-arrow-polynomial-k-degree-is-a-lower-bound-for-v
First proved or stated (we believe): Dye, Kauffman (2009), Virtual crossing number and the arrow polynomial; independently Miyazawa (2008), A multi-variable polynomial invariant for virtual knots and links. -/
theorem kDegree_arrowPolynomial_le_virtualCrossingNumber (X Y : OrientedDiagram)
    (hX : 0 < X.code.numComponentsB) (h : X.Equivalent Y) :
    kDegree Y.arrowPolynomial ≤ X.virtualCrossingNumber :=
  sorry

/-- A virtual link whose arrow polynomial has positive `k`-degree has positive supporting genus:
it has
no diagram without virtual crossings, so it is not classical.

Catalogue: qt-thm-w-nonzero-arrow-polynomial-k-degree-forces-positiv
First proved or stated (we believe): Dye, Kauffman (2009), Virtual crossing number and the arrow polynomial [classical links and supporting genus]; Kauffman (2007), An Extended Bracket Polynomial for Virtual Knots and Links [October 2008 version, classical links]; Miyazawa (2008), A multi-variable polynomial invariant for virtual knots and links [classical links]. -/
theorem one_le_supportingGenus (X : OrientedDiagram) (hX : 0 < X.code.numComponentsB)
    (hk : 1 ≤ kDegree X.arrowPolynomial) :
    1 ≤ X.supportingGenus ∧ X.virtualCrossingNumber ≠ 0 :=
  sorry

end Virtual.OrientedDiagram
