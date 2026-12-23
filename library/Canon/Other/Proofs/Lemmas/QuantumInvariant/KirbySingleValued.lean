import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorphTrans
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.KirbyTheorem
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.Existence
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.Expansion
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BandSlideInvariance
import Canon.Other.Proofs.Manifold.Surgery.KirbyMove

/-!
# The invariants of a manifold from the calculus of framed links

The hard direction of Kirby's theorem says that two framed links with orientation-preservingly
homeomorphic surgeries are Kirby equivalent. As `τ_ζ` is invariant under Kirby moves, this gives
a manifold one value of `τ_ζ`, and then a homology sphere has a unified invariant and a cyclotomic
expansion of its Ohtsuki series.

## Main results

* `Canon.ClosedOrientedManifold.IsWRTInvariant.unique`: a manifold has at most one `τ_ζ`.
* `Canon.ClosedOrientedManifold.exists_cyclotomicExpansion_of_singleValued`
-/

noncomputable section

namespace Canon.ClosedOrientedManifold

variable {M : ClosedOrientedManifold 3} {r : ℕ} {z : ℂˣ} {x y : ℂ}

/-- A manifold has at most one value of `τ_ζ`, by Kirby's theorem. -/
theorem IsWRTInvariant.unique (hx : M.IsWRTInvariant r z x) (hy : M.IsWRTInvariant r z y) :
    x = y := by
  obtain ⟨⟨hr, hz⟩, L, ⟨P, hP, hPM⟩, hx⟩ := hx
  obtain ⟨-, L', ⟨Q, hQ, hQM⟩, hy⟩ := hy
  split_ifs at hx hy with h1
  · rw [hx, hy]
  have key := ((hP.areOrientedHomeomorphic_iff_isKirbyEquivalent hQ).1
    (hPM.trans hQM.symm)).hasSameWRTValues r hr z hz x
  obtain ⟨D, hD⟩ := L'.exists_representsFramed
  rw [(hD.isWRTValue_iff r z _).1 hy, (hD.isWRTValue_iff r z _).1 (key.1 hx)]

/-- A presented homology sphere with single invariants has the cyclotomic expansions of its
Ohtsuki series. -/
theorem exists_cyclotomicExpansion_of_singleValued (M : ClosedOrientedManifold 3)
    (hM : IsIntegralHomologySphere M.carrier) (hex : ∃ L, M.IsPresentedBy L)
    (huniq : ∀ r z x y, M.IsWRTInvariant r z x → M.IsWRTInvariant r z y → x = y) :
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
  have ⟨_, hJ⟩ := exists_isUnifiedWRTInvariant_of_singleValued M hM hex huniq
  hJ.exists_cyclotomicExpansion hJ.isOhtsukiSeries_taylorOne

end Canon.ClosedOrientedManifold

end
