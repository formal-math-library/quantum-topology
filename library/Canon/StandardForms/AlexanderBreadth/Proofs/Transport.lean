/-
The least genus and the breadth from the Euler count.
-/
import Canon.Diagram.SeifertCircles
import Canon.Knot.CrowellMurasugi.Proofs.Breadth
import Canon.Lemmas.StandardForms.AlexanderBreadth.Transport

/-!
# Least genus from the count

A surface of an alternating non-split link whose genus satisfies the count of Seifert's algorithm
has least genus, and the breadth of the Alexander polynomial follows from it.

## Main results

* `StandardForms.AlexanderBreadth.genus_and_breadth_of_count`: least genus, a Seifert matrix of
  the surface and the breadth.
-/

noncomputable section

open scoped Manifold ContDiff

namespace StandardForms.AlexanderBreadth

open Knot

variable {n : ℕ}

/-- **Least genus and breadth from the count of Seifert's algorithm.**  Let `(D, o)` be an
alternating diagram, reduced or not, of a non-split link `L` of `n ≥ 1` components, with `c`
crossings and `s` Seifert circles.  A Seifert surface of `L` of genus `g` with
`2 g + n + s = c + 2` has least genus and carries a Seifert matrix, and for every Seifert matrix
`V` of `L` the polynomial `det (V - t Vᵀ)` is nonzero of breadth `2 g + n - 1`. -/
theorem genus_and_breadth_of_count {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hn : 0 < n)
    (hs : ¬L.IsSplitLink) {D : Diagram.PD} {o : D.Orientation} (hD : D.IsDiagramOf o L)
    (ha : D.IsAlternating) {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {g : ℕ}
    (hF : IsSeifertMatrix.IsOrientedSurface L F ν) (hg : Surface.IsOfType F g n 0)
    (hcount : 2 * g + n + D.numSeifertCircles o = D.numCrossings + 2) :
    g = L.genus ∧ (∃ (r : ℕ) (V : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrix.OnSurface F ν V) ∧
      ∀ (r : ℕ) (V : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrix L V →
        V.seifertAlexander ≠ 0 ∧
          LaurentPolynomial.breadth V.seifertAlexander = ((2 * g + n - 1 : ℕ) : WithBot ℕ) := by
  have hgen : g = L.genus := by
    obtain ⟨-, h, -⟩ := two_mul_genus_add_card_circle_eq hn hs hD ha
    rw [Diagram.PD.card_circle] at h
    simp only [Diagram.PD.numSeifertCircles] at hcount
    omega
  refine ⟨hgen, ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact ⟨_, hF.exists_onSurface_of_isOfType hg⟩
  · obtain ⟨-, h⟩ :=
      breadth_seifertAlexander_of_isAlternating_proved L hn hs ⟨D, o, hD, ha⟩
    rw [hgen]
    exact h

end StandardForms.AlexanderBreadth
