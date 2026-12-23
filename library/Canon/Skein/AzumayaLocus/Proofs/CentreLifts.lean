/-
The centre of the skein algebra of a closed surface, with derivations that lift at regular points.
-/
import Canon.Other.Proofs.Skein.Unicity.ClosedSurface.Proofs

/-!
# The centre as the character ring, with lifts of derivations

For links given by curves with vector fields in the thickening by the open unit interval, the
Chebyshev–Frobenius map and a trace isomorphism parametrise the centre of the skein algebra of a
closed surface by the coordinate ring of its characters, and derivations of this ring lift to the
skein algebra and span at every regular point.

## Main result

* `Canon.ClosedOrientedManifold.exists_chebyshev_with_lifts`
-/

open scoped Manifold ContDiff

noncomputable section

namespace Canon
open Canon.CharacterVariety

variable (S : ClosedOrientedManifold 2) [ConnectedSpace S.carrier]

/-- For a closed connected oriented surface and a root of unity of odd order greater than `2`, the
skein algebra at `1` is the character ring, threading a Chebyshev polynomial maps it isomorphically
onto the centre, and at each regular point of the character ring there are derivations that lift to
the skein algebra and span. -/
theorem ClosedOrientedManifold.exists_chebyshev_with_lifts (x : S.carrier) {ℓ : ℕ}
    (hℓ : Odd ℓ) (hℓ2 : 2 < ℓ) {ζ : ℂˣ} (hζ : orderOf ζ = ℓ) :
    ∃ (e : SkeinAlgebra S.orientation ℂ (1 : ℂˣ) ≃ₐ[ℂ]
        coordinateRing (FundamentalGroup S.carrier x))
      (Ch : SkeinAlgebra S.orientation ℂ (1 : ℂˣ) →ₐ[ℂ] SkeinAlgebra S.orientation ℂ ζ),
      (∀ L, SkeinModule.IsThreading (Skein.thickeningOrientation S.orientation) ζ
        (Polynomial.Chebyshev.C ℂ ℓ) L (Ch (SkeinAlgebra.mk S.orientation ℂ 1 L))) ∧
      Function.Injective Ch ∧ Ch.range = Subalgebra.center ℂ (SkeinAlgebra S.orientation ℂ ζ) ∧
      ∀ m : MaximalSpectrum (coordinateRing (FundamentalGroup S.carrier x)),
        IsRegularLocalRing (Localization.AtPrime m.asIdeal) →
        ∃ (n : ℕ) (δ : Fin n → Derivation ℤ (coordinateRing (FundamentalGroup S.carrier x))
            (coordinateRing (FundamentalGroup S.carrier x)))
          (D : Fin n → SkeinAlgebra S.orientation ℂ ζ →+ SkeinAlgebra S.orientation ℂ ζ)
          (y : Fin n → coordinateRing (FundamentalGroup S.carrier x)),
          (∀ i b a, D i (Ch (e.symm b) * a) = Ch (e.symm (δ i b)) * a + Ch (e.symm b) * D i a) ∧
          (∀ i a a', D i (a * a') = D i a * a' + a * D i a') ∧
          (∀ i, y i ∈ m.asIdeal) ∧
          ∀ a ∈ m.asIdeal, ∑ i, y i * δ i a - a ∈ m.asIdeal ^ 2 := by
  have hfin : IsOfFinOrder ζ := orderOf_pos_iff.1 (by omega)
  have h4 : ¬4 ∣ orderOf ζ := fun ⟨c, hc⟩ => by obtain ⟨k, hk⟩ := hℓ; omega
  obtain ⟨hN, hε⟩ := orderOf_pow_four_eq_and_pow_sq hℓ hζ
  have hprim : IsPrimitiveRoot ((ζ : ℂ) ^ 4) ℓ := hN ▸ isPrimitiveRoot_pow_four_orderOf
  obtain ⟨e, he⟩ := S.exists_algEquiv_isTraceHom x (.inl rfl : (1 : ℂˣ) = 1 ∨ (1 : ℂˣ) = -1)
  have h := SkeinAlgebra.exists_chebyshevFrobenius_isThreading (o := S.orientation) hℓ.pos hprim
    (SkeinModule.threaded_kauffmanTriple hℓ.pos hprim)
  rw [hε] at h
  obtain ⟨Ch, hCh, hL⟩ := h
  have : SecondCountableTopology S.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S.carrier
  have := SkeinAlgebra.free S.orientation (DualNumber ℂ) (SkeinAlgebra.dualUnit ζ)
    finrank_euclideanSpace_fin
  obtain ⟨hinj, hrange⟩ := S.injective_and_range_eq_center hfin h4 hN hε hCh
  exact ⟨e, Ch, hL, hinj, hrange,
    fun m hm => exists_lifts_of_regular S x hℓ hζ e he Ch hCh hinj hrange m hm⟩

end Canon
