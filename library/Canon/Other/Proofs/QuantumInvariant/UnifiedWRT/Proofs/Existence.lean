import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbySingleValued
import Canon.Other.Proofs.Manifold.Surgery.Presentation.Proofs.LickorishWallace
import Canon.Other.Proofs.Manifold.HomologySphere
import Canon.Other.Proofs.Manifold.Surgery.Presentation
import Canon.Other.Proofs.QuantumInvariant.HabiroRing
import Canon.Other.Proofs.QuantumInvariant.UnifiedWRT
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Habiro's theorem and the cyclotomic expansion: proofs

A homology sphere is surgery on a framed link, by Lickorish and Wallace, and any two such links
are Kirby equivalent, by the hard direction of Kirby's theorem; so its invariants are single and
the element of the Habiro ring of one presentation is its unified invariant.
-/

noncomputable section

namespace Canon.QuantumInvariant

open ClosedOrientedManifold

/-- An integral homology sphere is presented by a framed link. -/
private theorem exists_isPresentedBy (M : ClosedOrientedManifold 3)
    (hM : IsIntegralHomologySphere M.carrier) : ∃ L, M.IsPresentedBy L := by
  have := hM.connectedSpace
  obtain ⟨L, N, hN, hMN⟩ := lickorish_wallace_proved M
  exact ⟨L, N, hN, hMN.symm⟩

/-- Habiro's theorem: an integral homology sphere has an element of the Habiro ring, depending
only on its orientation-preserving homeomorphism class, whose value at every root of unity is
the WRT invariant there.

Route: Theorem 1.2 follows from Theorem 11.1, that the element of the Habiro ring of a surgery
presentation has the values `τ_ζ` (`lickorish_wallace_proved`,
`ClosedOrientedManifold.exists_isWRTInvariant_eval`), and from Theorem 10.2, that it depends only
on the manifold, here by the alternative proof of Section 11.4: `τ_ζ` does not depend on the
presentation, by Kirby's theorem (`ClosedOrientedManifold.IsWRTInvariant.unique`), and an
element of the Habiro ring is determined by its values at the roots of unity. Departure: no
admissible presentation is needed, as handle slides and blow-ups give each link an algebraically
split link framed `±1` with the same values. -/
theorem exists_unifiedWRTInvariant_proved :
    ∃ J : ClosedOrientedManifold 3 → HabiroRing ℤ,
      (∀ M N : ClosedOrientedManifold 3, IsIntegralHomologySphere M.carrier →
        AreOrientedHomeomorphic M.orientation N.orientation → J M = J N) ∧
      ∀ M : ClosedOrientedManifold 3, IsIntegralHomologySphere M.carrier →
        ∀ (r : ℕ) (hr : 0 < r) (ζ₄ : ℂˣ) (h : IsPrimitiveRoot (ζ₄ : ℂ) (4 * r)) (x : ℂ),
          M.IsWRTInvariant r ζ₄ x ↔ x = HabiroRing.eval ((ζ₄ : ℂ) ^ 4)
            (ClosedOrientedManifold.isOfFinOrder_pow_four hr h) (J M) :=
  exists_unifiedWRTInvariant_of_singleValued exists_isPresentedBy
    fun _ _ _ _ _ _ hx hy => hx.unique hy

/-- Habiro's cyclotomic expansion of the Ohtsuki series, and its non-uniqueness. The factors
`(q - 1) ⋯ (q ^ n - 1)` are `(-1) ^ n` times `qPochhammer q n`, and a Laurent coefficient is
expanded at `q = 1` by putting `q = 1 + X`, a unit of the power series ring.

Route: as in the introduction, the unified invariant is a sum of Laurent polynomials times the
factors; its expansion at `q = 1` is the Ohtsuki series and its value at a root of order `r` keeps
the first `r` terms (`ClosedOrientedManifold.IsUnifiedWRTInvariant.exists_cyclotomicExpansion`).
The unified invariant exists by the route of `exists_unifiedWRTInvariant_proved`. -/
theorem exists_cyclotomicExpansion_proved (M : ClosedOrientedManifold 3)
    (hM : IsIntegralHomologySphere M.carrier) :
    ∃ s : PowerSeries ℚ, M.IsOhtsukiSeries hM s ∧
      ∃ c c' : ℕ → LaurentPolynomial ℤ, c ≠ c' ∧ ∀ d ∈ ({c, c'} : Set (ℕ → LaurentPolynomial ℤ)),
        (∀ N k : ℕ, k < N → PowerSeries.coeff k s =
          PowerSeries.coeff k (PowerSeries.map (Int.castRingHom ℚ)
            (∑ n ∈ Finset.range N, LaurentPolynomial.eval₂ (PowerSeries.C (R := ℤ))
              (PowerSeries.isUnit_iff_constantCoeff.2 (by simp) :
                IsUnit (1 + PowerSeries.X : PowerSeries ℤ)).unit (d n) *
              ((-1) ^ n * qPochhammer (1 + PowerSeries.X) n)))) ∧
        ∀ (r : ℕ), 0 < r → ∀ (ζ₄ : ℂˣ), IsPrimitiveRoot (ζ₄ : ℂ) (4 * r) →
          ∀ x : ℂ, M.IsWRTInvariant r ζ₄ x ↔
            x = ∑ n ∈ Finset.range r,
              LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (ζ₄ ^ 4) (d n) *
                ((-1) ^ n * qPochhammer ((ζ₄ : ℂ) ^ 4) n) :=
  exists_cyclotomicExpansion_of_singleValued M hM (exists_isPresentedBy M hM)
    fun _ _ _ _ hx hy => hx.unique hy

end Canon.QuantumInvariant

end
