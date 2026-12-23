/-
The theorem of Crowell and Murasugi for the surface of Seifert's algorithm: proof.
-/
import Canon.Lemmas.StandardForms.AlexanderBreadth.AlgorithmType
import Canon.StandardForms.AlexanderBreadth.Proofs.Existence
import Canon.StandardForms.AlexanderBreadth.Proofs.Transport
import Canon.StandardForms.AlexanderBreadth.Statements

/-!
# The surface of Seifert's algorithm of an alternating diagram has least genus

A proof of the statement of `Canon.StandardForms.AlexanderBreadth.Statements`: the surface exists,
its type follows from its discs and bands, and the Alexander polynomial shows that this genus is
the least one.

## Main results

* `StandardForms.AlexanderBreadth.exists_surface_and_genus_and_breadth_proved`: the theorem.
-/

open scoped Manifold LaurentPolynomial

namespace StandardForms.AlexanderBreadth

open Knot

/-- **The breadth of the Alexander polynomial detects the genus of Seifert's surface.**

Route: the code of a non-split link's diagram is connected.  Existence: the surface of Seifert's
algorithm over a frame of the projection, domes above the plane and twisted pieces below, bounds
the link at the heights of the band edges (`exists_isDiscBandPosition`), and the ambient isotopy of
the links carries it over (`exists_isOrientedSurface_of_isotopicB`).  Genus: components of the link
that meet in the diagram are joined by a band, so every surface in that position is connected, and
its Euler characteristic gives `2 g + n + s = c + 2` (`exists_type_of_isSeifertAlgorithmSurface`).
Departure from Kindred: in place of his Propositions 2 and 3 and his lemmas on checkerboard surfaces
and Murasugi sums, which show that the Seifert matrix of the surface is invertible, the library's
reduction of Crowell's cut determinant (`Knot.CrowellMurasugi.exists_coeff_seifertAlexander`)
bounds the coefficients of `det (V - t Vᵀ)` for every Seifert matrix; so this genus is the least
one and fixes the breadth (`genus_and_breadth_of_count`). -/
theorem exists_surface_and_genus_and_breadth_proved {n : ℕ}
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
              LaurentPolynomial.breadth V.seifertAlexander = ((2 * g : ℕ) : WithBot ℕ)) := by
  have hconn := hD.isConnected_of_not_isSplitLink hn hs
  obtain ⟨P, hpres, L₁, hL₁, hP₁⟩ := id hD
  refine ⟨?_, fun F hF => ?_⟩
  · obtain ⟨comp, par, hm⟩ := id hpres
    obtain ⟨L₀, F₀, ν₀, hL₀, hP₀, hF₀, hpos⟩ := exists_isDiscBandPosition hm hP₁ hconn
    obtain ⟨Φ, F, ν, hΦ, hΦL, hΦF, ⟨-, hν⟩, -⟩ :=
      exists_isOrientedSurface_of_isotopicB (hL₁.trans hL₀) hF₀
    exact ⟨F, ⟨ν, hν⟩, Φ, L₀, P, hΦ, hΦL, hP₀, hpres, hΦF.symm ▸ hpos⟩
  · obtain ⟨g, ⟨⟨ν, hν⟩, hg⟩, hcount⟩ := exists_type_of_isSeifertAlgorithmSurface hn hconn hF
    obtain ⟨hgen, ⟨r, V, hV⟩, hbr⟩ := genus_and_breadth_of_count hn hs hD ha hν hg hcount
    refine ⟨g, ⟨⟨ν, hν⟩, hg⟩, by omega, by omega, ⟨r, V, ν, hν, hV⟩, ?_, fun h1 => ⟨hgen, ?_⟩⟩
    · rintro r' V' ⟨ν', hν', hV'⟩
      exact hbr r' V' ⟨F, ν', hν', hV'⟩
    · intro r' V' hV'
      rw [(hbr r' V' hV').2, h1, Nat.add_sub_cancel]

end StandardForms.AlexanderBreadth
