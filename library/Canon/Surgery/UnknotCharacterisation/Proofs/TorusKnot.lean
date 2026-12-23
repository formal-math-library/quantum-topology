/-
Torus knots with vanishing `Γ`.
-/
import Canon.Bridge.Proofs.Knot.TorusKnotTypes
import Canon.Casson.Walker
import Canon.Knot.Complement
import Canon.Lemmas.Alexander.SpacePolynomial

/-!
# A torus knot whose `Γ` vanishes is the unknot

A knot whose image is a torus knot is the unknot or has the complement of some `T(a, b)` with
`|a|, |b| ≥ 2`, hence its Alexander polynomials.  Those have a non-zero `Γ`, so that a torus knot
all whose Alexander polynomials have `Γ = 0` is the unknot.

## Main results

* `Knot.IsTorusKnot.isotopicB_unknot_of_gamma_eq_zero`
-/

noncomputable section

open Metric Set
open scoped Manifold LaurentPolynomial

namespace Knot

/-- Coarsely equivalent knots of the sphere have the same Alexander polynomials. -/
theorem Link.isAlexanderPolynomial_complement_of_coarseEquivalent
    {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : CoarseEquivalent K.carrier K'.carrier) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsAlexanderPolynomial K.complement Δ) :
    Alexander.IsAlexanderPolynomial K'.complement Δ := by
  obtain ⟨f, hf⟩ := h
  have hcompl : f '' (K.carrierᶜ) = K'.carrierᶜ := by rw [image_compl_eq f.bijective, hf]
  exact hΔ.of_homeomorph ((f.image K.carrierᶜ).trans (Homeomorph.setCongr hcompl))

/-- **A torus knot with `Γ = 0` is the unknot**, granted that every `T(a, b)` with `|a|, |b| ≥ 2`
has an Alexander polynomial with `Γ ≠ 0`. -/
theorem IsTorusKnot.isotopicB_unknot_of_gamma_eq_zero
    (hT : ∀ (a b : ℤ) (h : Int.gcd a b = 1), 2 ≤ |a| → 2 ≤ |b| →
      ∃ Δ, Alexander.IsAlexanderPolynomial (torusKnot a b h).complement Δ ∧
        Casson.IsWalkerInvariant.gamma Δ ≠ 0)
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : IsTorusKnot K.carrier)
    (hγ : ∀ Δ, Alexander.IsAlexanderPolynomial K.complement Δ →
      Casson.IsWalkerInvariant.gamma Δ = 0) :
    K.IsotopicB unknot.toSphere := by
  rcases hK.isotopicB_unknot_or_exists_coarseEquivalent with h | ⟨a, b, hg, ha, hb, hce⟩
  · exact h
  · obtain ⟨Δ, hΔ, hne⟩ := hT a b hg ha hb
    refine absurd (hγ Δ (Link.isAlexanderPolynomial_complement_of_coarseEquivalent ?_ hΔ)) hne
    obtain ⟨f, hf⟩ := hce
    exact ⟨f.symm, by rw [← hf, ← image_comp, Homeomorph.symm_comp_self, image_id]⟩

end Knot
