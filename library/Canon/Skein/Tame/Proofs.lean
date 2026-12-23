/-
The proof of the dimension bounds for tame skein modules.
-/
import Canon.Skein.Tame.Statements
import Canon.Bridge.Proofs.Skein.Equiv
import Canon.Skein.Tame.Proofs.OfEquiv

/-!
# Proof of the dimension bounds for tame skein modules

## Main results

* `Skein.dimension_bounds_of_isTame_proved`
-/

noncomputable section

open scoped Manifold ContDiff LaurentPolynomial

namespace Skein

/-- Dimension bounds for tame skein modules (Detcherry–Kalfagianni–Sikora, Theorem 3.1).

Route: links of embedded annuli and links with vector fields have the same skein modules on
manifolds without boundary (`Skein.OtherBridge.skeinModuleEquiv`), so by
`Skein.dimension_bounds_of_equivOther` the bounds follow from
`Canon.tame_skeinModule_dimension_bounds_proved`, which argues as the source does. Theorem 2.1 is
`Canon.Skein.exists_root_characterVariety_subset_shadowSupport`; the dimension at a root of unity is
`Canon.Skein.toENat_rank_primitiveRoot_eq`; equation (1) is
`Canon.CharacterVariety.toENat_rank_characterRing`; the isomorphism of the skein module at `-1` with
the character ring is `Canon.Skein.exists_characterRingEquiv_atMinusOne`, and equation (2), which
rests on it, is `Canon.Skein.toENat_rank_characterRing_eq_add`. Departures: the functionals at
non-central abelian characters come there from renormalised values of the unrolled quantum group,
not from invariants of closed manifolds; and (b) needs the dimension over `ℚ(A)` to be finite, which
is `Canon.skeinModule_finite_proved`. -/
theorem dimension_bounds_of_isTame_proved
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : Module.finrank ℝ E = 3)
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [BoundarylessManifold I M] [ConnectedSpace M]
    (o : Manifold.Orientation I M) (x : M)
    (h : IsTame (SkeinModule o ℚ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit)) :
    (ENat.card (CharacterVariety.CharRing ℂ (FundamentalGroup M x) →ₐ[ℂ] ℂ) ≤
        Cardinal.toENat (Module.rank (RatFunc ℚ)
          (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero))) ∧
      Cardinal.toENat (Module.rank (RatFunc ℚ)
          (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero))) ≤
        Cardinal.toENat (Module.rank ℂ (CharacterVariety.CharRing ℂ (FundamentalGroup M x)))) ∧
    Cardinal.toENat (Module.rank ℚ (RestrictScalars ℚ ℚ[T;T⁻¹]
        (Submodule.torsionBy ℚ[T;T⁻¹]
          (SkeinModule o ℚ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit)
          (LaurentPolynomial.T 1 + 1)))) ≤
      Cardinal.toENat (Module.rank ℂ
        (nilradical (CharacterVariety.CharRing ℂ (FundamentalGroup M x)))) ∧
    (IsReduced (CharacterVariety.CharRing ℂ (FundamentalGroup M x)) →
      Cardinal.toENat (Module.rank (RatFunc ℚ)
          (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero))) =
        ENat.card (CharacterVariety.CharRing ℂ (FundamentalGroup M x) →ₐ[ℂ] ℂ) ∧
      ∀ (y : SkeinModule o ℚ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit) (n : ℕ), 0 < n →
        (LaurentPolynomial.T 1 + 1 : ℚ[T;T⁻¹]) ^ n • y = 0 → y = 0) :=
  dimension_bounds_of_equivOther
    (fun N _ _ _ _ _ o' R _ A =>
      haveI : SecondCountableTopology N :=
        ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
      ⟨(OtherBridge.skeinModuleEquiv o' (by simp) R A).symm⟩) hE o x h

end Skein
