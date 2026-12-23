/-
Proof of the well-definedness of the Hogancamp–Mellit family `p(v, w)`.
-/
import Canon.TorusLinkHomology.HogancampMellit.Statements
import Canon.Lemmas.TorusLinkHomology.HogancampMellit

namespace HogancampMellit

/-- Existence and uniqueness of admissible assignments.

Route: as in the proof of Lemma 3.4 of Hogancamp and Mellit, which cites no other result.
Existence: the rules define the family `poly` by recursion on the last digits, the case of two
zero sequences being solved as relation (3.8), and `isAdmissible_poly` checks the relations and
the coefficient semiring.  Uniqueness: `IsAdmissible.eq_poly` shows by induction along the same
recursion that an admissible assignment equals `poly` on every pair.  Departure: the induction
runs over the lexicographic order of (sum of the two lengths, number of zeros, number of
inversions) of the pair, whereas the paper compares the two sequences separately; under that
comparison relations (3) and (4) do not descend, since moving a one to the front adds inversions. -/
theorem exists_isAdmissible_and_unique_proved :
    (∃ p : (v w : List Bool) → v.count true = w.count true →
        FractionRing (MvPolynomial (Fin 3) ℚ), IsAdmissible p) ∧
      ∀ p p' : (v w : List Bool) → v.count true = w.count true →
        FractionRing (MvPolynomial (Fin 3) ℚ),
        IsAdmissible p → IsAdmissible p' →
          ∀ (v w : List Bool) (h : v.count true = w.count true), p v w h = p' v w h :=
  ⟨⟨_, isAdmissible_poly⟩, fun _ _ hp hp' v w h =>
    (hp.eq_poly v w h).trans (hp'.eq_poly v w h).symm⟩

end HogancampMellit
