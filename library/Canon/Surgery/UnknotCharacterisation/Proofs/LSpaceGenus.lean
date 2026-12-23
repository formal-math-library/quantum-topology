/-
The Alexander polynomial and the genus of a knot with a positive L-space surgery.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.LSpaceOfTriangles
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleFactsOfRectangles
import Canon.Lemmas.FurtherProofs.GenusLevel.Proofs.AboveGenus
import Canon.Surgery.UnknotCharacterisation.Proofs.Endgame

/-!
# Knots with positive L-space surgeries

A knot with a positive integral L-space surgery has hat grid homology of rank at most one in each
Alexander grading, and its normalised Alexander polynomial has coefficients `0` and `±1` that
alternate in sign and begin with `+1`.  Homology at a grading at least the genus is homology at an
exponent of the polynomial, so the genus is at most the degree of the polynomial.  When Walker's
number `Γ` of the polynomial vanishes, the polynomial is one and the knot is the unknot.

## Main results

* `FurtherProofs.UnknotSurgery.alexander_shape_of_isLSpace`: the shape of the polynomial, with
  the bound on the genus.
* `FurtherProofs.UnknotSurgery.isotopicB_unknot_of_isLSpace_of_gamma_eq_zero`: the knots with
  `Γ = 0`.
-/

noncomputable section

open FloerAnalysis FloerAnalysis.Surgery HeegaardFloer Knot
open scoped Manifold ContDiff DirectSum LaurentPolynomial
open Metric (sphere)

namespace FurtherProofs.UnknotSurgery

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Tube K} {n : ℤ}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {Δ : ℤ[T;T⁻¹]}

/-- **The Alexander polynomial of a knot with a positive L-space surgery** has coefficients `0` and
`±1`, which alternate in sign, and its top coefficient is one, at an exponent that is at least the
genus. -/
theorem alexander_shape_of_isLSpace (hn : 1 ≤ n) (hY : DehnSurgery.IsKnotFilling T n 1 Y)
    (hL : IsLSpace Y) (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) :
    (∀ i : ℤ, Δ.coeff i ∈ ({-1, 0, 1} : Set ℤ)) ∧
      (∀ a b : ℤ, a < b → Δ.coeff a ≠ 0 → Δ.coeff b ≠ 0 →
        (∀ c : ℤ, a < c → c < b → Δ.coeff c = 0) → Δ.coeff a * Δ.coeff b < 0) ∧
      ∃ d : ℤ, IsGreatest {i : ℤ | Δ.coeff i ≠ 0} d ∧ Δ.coeff d = 1 ∧ (genus K : ℤ) ≤ d := by
  obtain ⟨hrank, -, hshape⟩ := lSpace_conclusions_of_triangles
    (fun _ Δ _ => Δ.holdsForGenericPaths_triangleFacts) T hn hY hL
  obtain ⟨hmem, halt, d, hd, hd1⟩ := hshape Δ hΔ
  refine ⟨hmem, halt, d, hd, hd1, ?_⟩
  by_contra hlt
  have hd0 : 0 ≤ d := by
    have h := hd.2 (show -d ∈ {i : ℤ | Δ.coeff i ≠ 0} by
      rw [Set.mem_ofPred_eq, ← LaurentPolynomial.invert_apply, hΔ.2.1]
      exact hd.1)
    omega
  -- homology at a grading at least the genus, beyond all exponents of the polynomial
  obtain ⟨c, hc, hne⟩ :=
    FurtherProofs.GenusLevel.exists_le_nontrivial_gridHomology K (by omega)
  obtain ⟨m, G, hG⟩ := hrank.1
  have hm : 0 < m := by
    obtain ⟨x⟩ := Fintype.card_pos_iff.1 (show 0 < Fintype.card G.Component by
      rw [hG.card_eq]; exact one_pos)
    exact (Quotient.out x).pos
  have := subsingleton_hatGridHomology_of_finrank_le_one hG ⟨0, hm⟩ c
    (hrank.2 m G hG ⟨0, hm⟩ c).2 hΔ (by
      by_contra h
      have := hd.2 h
      omega)
  exact not_subsingleton_iff_nontrivial.2 (hne m G hG ⟨0, hm⟩) this

open Casson.IsWalkerInvariant in
/-- **A knot with a positive L-space surgery and `Γ = 0` is the unknot.** -/
theorem isotopicB_unknot_of_isLSpace_of_gamma_eq_zero (hn : 1 ≤ n)
    (hY : DehnSurgery.IsKnotFilling T n 1 Y) (hL : IsLSpace Y)
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) (hgamma : gamma Δ = 0) :
    K.IsotopicB unknot.toSphere := by
  obtain ⟨hmem, halt, d, hd, hd1, hg⟩ := alexander_shape_of_isLSpace hn hY hL hΔ
  have hone : Δ = 1 := LaurentPolynomial.eq_one_of_alternating_of_gamma_eq_zero hΔ.2.1 hΔ.2.2 hmem
    halt ⟨d, hd, hd1⟩ hgamma
  have hd0 : d = 0 := by
    by_contra h
    apply hd.1
    rw [hone, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]
    exact Finsupp.single_eq_of_ne h
  exact isotopicB_unknot_toSphere_of_genus_eq_zero K (by omega)

end FurtherProofs.UnknotSurgery

end
