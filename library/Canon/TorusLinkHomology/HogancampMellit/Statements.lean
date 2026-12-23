/-
Statement of the well-definedness of the Hogancamp–Mellit family `p(v, w)`.
-/
import Canon.TorusLinkHomology.HogancampMellit

namespace HogancampMellit

/-- **Hogancamp–Mellit, Lemma 3.4.**  Existence: some assignment of rational functions to the
pairs of binary sequences with equally many ones is admissible.  Uniqueness: any two admissible
assignments take the same value on every such pair.

Catalogue: qt-lem-hogancamp-mellit-family-is-well-defined
First proved or stated (we believe): Hogancamp, Mellit (2019), Torus link homology. -/
theorem exists_isAdmissible_and_unique :
    (∃ p : (v w : List Bool) → v.count true = w.count true →
        FractionRing (MvPolynomial (Fin 3) ℚ), IsAdmissible p) ∧
      ∀ p p' : (v w : List Bool) → v.count true = w.count true →
        FractionRing (MvPolynomial (Fin 3) ℚ),
        IsAdmissible p → IsAdmissible p' →
          ∀ (v w : List Bool) (h : v.count true = w.count true), p v w h = p' v w h := sorry

end HogancampMellit
