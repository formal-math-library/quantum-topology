/-
The Alexander polynomial and the genus of the surface of Seifert's algorithm: statement.
-/
import Canon.Algebra.LaurentBreadth
import Canon.Diagram.Alternating
import Canon.Diagram.SeifertCircles
import Canon.Knot.LinkGenus
import Canon.Knot.SeifertAlexander
import Canon.Knot.SplitLink
import Canon.StandardForms.AlexanderBreadth

/-!
# The theorem of Crowell and Murasugi for the surface of Seifert's algorithm

For an alternating diagram of a non-split link, Seifert's algorithm gives a connected surface of
least genus, and the breadth of the Alexander polynomial is fixed by that genus.
-/

open scoped Manifold LaurentPolynomial

namespace StandardForms.AlexanderBreadth

open Knot

/-- **The breadth of the Alexander polynomial detects the genus of Seifert's surface.**  Let `L`
be a non-split oriented link with `n ≥ 1` components and `(D, o)` any alternating diagram of `L`,
reduced or not, with `c` crossings and `s` Seifert circles.  Seifert's algorithm builds a surface
from it; every such surface is a connected Seifert surface of `L` of a genus `g` with
`2 g = c - s - n + 2 = 2 g(L)`, has a Seifert matrix, and for each of its Seifert matrices `V`
the polynomial `det (V - t Vᵀ)` is nonzero of breadth `2 g + n - 1`.  For a knot, `g` is the genus
of the knot and half the breadth of its Alexander polynomial, from any of its Seifert matrices.

Catalogue: qt-thm-w-std-alexander-polynomial-breadth-detects-the-genus-o -/
theorem exists_surface_and_genus_and_breadth {n : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hn : 0 < n) (hs : ¬L.IsSplitLink)
    (D : Diagram.PD) (o : D.Orientation) (hD : D.IsDiagramOf o L) (ha : D.IsAlternating) :
    (∃ F, IsSeifertAlgorithmSurface D o L F) ∧
      ∀ F, IsSeifertAlgorithmSurface D o L F →
        ∃ g : ℕ, IsConnectedSeifertSurface L F g ∧
          2 * (g : ℤ) = (D.numCrossings : ℤ) - D.numSeifertCircles o - n + 2 ∧
          2 * (g : ℤ) = 2 * (L.genus : ℤ) ∧
          (∃ (r : ℕ) (V : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrixOfSurface L F V) ∧
          (∀ (r : ℕ) (V : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrixOfSurface L F V →
            V.seifertAlexander ≠ 0 ∧
              LaurentPolynomial.breadth V.seifertAlexander =
                ((2 * g + n - 1 : ℕ) : WithBot ℕ)) ∧
          (n = 1 → g = L.genus ∧
            ∀ (r : ℕ) (V : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrix L V →
              LaurentPolynomial.breadth V.seifertAlexander = ((2 * g : ℕ) : WithBot ℕ)) :=
  sorry

end StandardForms.AlexanderBreadth
