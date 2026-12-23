/-
Tests for Kauffman's state sum.
-/
import Canon.Lemmas.BorderedKnot.Assembly.PlatTrefoil
import Canon.Lemmas.Links2.KauffmanStateSum
import Canon.Published2.KauffmanStateSum

/-!
# Tests for Kauffman's state sum

* Kauffman's theorem: the state sum is the Alexander polynomial of the knot.
* A diagram has finitely many Kauffman states, so that the sum is finite.
* For the trefoil it is `t - 1 + t⁻¹`.
-/

namespace Published2.KauffmanStateSumSanity

open BorderedKnot LaurentPolynomial MarkedSlicedDiagram
open scoped Manifold

/-- **Kauffman's theorem.** The state sum of a diagram of the knot `K` is the Alexander polynomial
of `K`, written in the square root of its variable. -/
theorem kauffmanStateSum_eq_alexander
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {D : MarkedSlicedDiagram} (hD : D.IsDiagramOf K) {Δ : LaurentPolynomial ℤ}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ) :
    kauffmanStateSum D = AddMonoidAlgebra.mapDomain (fun z : ℤ => 2 * z) Δ := by
  refine halvingHom_injective ((halvingHom_kauffmanStateSum D).trans
    ((sum_signedMonomial_eq_alexander hD hΔ).trans ?_))
  change _ = AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.mapDomain _ Δ)
  clear hΔ
  induction Δ using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [AddMonoidAlgebra.mapDomain_add, hf, hg]
  | single z r =>
    simp only [AddMonoidAlgebra.mapDomain_single]
    congr 1
    change (z : ℚ) = ((2 * z : ℤ) : ℚ) * (1 / 2)
    push_cast
    ring

/-- A diagram has finitely many Kauffman states. -/
theorem finite_isKauffmanState (D : MarkedSlicedDiagram) : {q | D.IsKauffmanState q}.Finite := by
  rw [← D.bijOn_stateOfGen.image_eq]
  exact Set.finite_univ.image _

/-- **The trefoil.** The state sum of the trefoil, drawn with two maxima, is `t - 1 + t⁻¹`. -/
theorem kauffmanStateSum_trefoil :
    kauffmanStateSum PlatTrefoil.diagram = T 2 - 1 + T (-2) := by
  classical
  obtain ⟨a, b, c, h, ha, hb, hc, -⟩ := PlatTrefoil.complex_values
  have hab : a ≠ b := fun e => by simpa [e, hb.2.1] using ha.2.1
  have hac : a ≠ c := fun e => by simpa [e, hc.2.1] using ha.2.1
  have hbc : b ≠ c := fun e => by simpa [e, hc.2.1] using hb.2.1
  have hu : (Finset.univ : Finset PlatTrefoil.diagram.complex.Gen) = {a, b, c} := by
    ext g
    simpa using h g
  rw [kauffmanStateSum_eq_sum, hu, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc,
    ha.2.1, ha.2.2, hb.2.1, hb.2.2, hc.2.1, hc.2.2]
  norm_num [Int.negOnePow_even 2 even_two]
  ring

end Published2.KauffmanStateSumSanity
