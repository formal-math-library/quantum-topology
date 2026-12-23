/-
The proof of the equality of dimensions for a tame skein module and reduced character scheme.
-/
import Canon.Skein.Finiteness.Proofs
import Canon.Skein.Tame.Proofs
import Canon.Skein.TameReduced.Statements

/-!
# Proof for tame skein modules and reduced character schemes

## Main results

* `Skein.finite_points_and_rank_eq_of_isTame_of_isReduced_proved`
-/

noncomputable section

open scoped Manifold ContDiff LaurentPolynomial

attribute [local instance 10] AddSubgroupClass.toAddSubmonoidClass

namespace Skein

/-- Tame skein module and reduced character scheme (Detcherry–Kalfagianni–Sikora, Theorem 1.1, the
case of equality).

Route: as in the source, the dimension bounds for tame skein modules
(`Skein.dimension_bounds_of_isTame_proved`, by `Canon.Skein.dimension_bounds_of_shadowSupport`) give
the equality of the dimension with the number of points, and the finiteness of skein modules
(`Skein.finiteDimensional_skeinModule_ratFunc_proved`) makes that number finite.

Beneath the lower bound stands Theorem 2.1 of the source, that every character is the shadow of a
functional at some root of unity (`Canon.Skein.exists_root_characterVariety_subset_shadowSupport`):
threading Chebyshev polynomials is `Canon.SkeinModule.threaded_kauffmanTriple` and
`Canon.Skein.canPassThrough_chebyshev`; irreducible characters are covered by
`Canon.Skein.exists_matrix_fibre_hasShadowAlong`, central ones by
`Canon.Skein.mem_shadowSupport_central` and the other abelian ones by
`Canon.Skein.add_inv_mem_shadowSupport`. Beneath the upper bound stands the isomorphism of the skein
module at `-1` with the character ring (`Canon.Skein.exists_characterRingEquiv_atMinusOne`).
Departure: the functionals at non-central abelian characters come from renormalised values of the
unrolled quantum group, not from invariants of closed manifolds. -/
theorem finite_points_and_rank_eq_of_isTame_of_isReduced_proved
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : Module.finrank ℝ E = 3)
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [BoundarylessManifold I M] [ConnectedSpace M]
    (o : Manifold.Orientation I M) (x : M)
    (hS : IsTame (SkeinModule o ℚ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit))
    (hB : IsReduced (CharacterVariety.CharRing ℂ (FundamentalGroup M x))) :
    Finite (CharacterVariety.CharRing ℂ (FundamentalGroup M x) →ₐ[ℂ] ℂ) ∧
      Module.rank (RatFunc ℚ)
          (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) =
        (Nat.card (CharacterVariety.CharRing ℂ (FundamentalGroup M x) →ₐ[ℂ] ℂ) : Cardinal) := by
  have h := ((dimension_bounds_of_isTame_proved hE o x hS).2.2 hB).1
  have := finiteDimensional_skeinModule_ratFunc_proved hE o
  rw [← Module.finrank_eq_rank, Cardinal.toENat_nat, eq_comm] at h
  have hfin : Finite (CharacterVariety.CharRing ℂ (FundamentalGroup M x) →ₐ[ℂ] ℂ) :=
    ENat.card_lt_top.1 (by rw [h]; exact ENat.natCast_lt_top _)
  refine ⟨hfin, ?_⟩
  rw [ENat.card_eq_coe_natCard] at h
  rw [← Module.finrank_eq_rank, Nat.cast_inj]
  exact_mod_cast h.symm

end Skein
