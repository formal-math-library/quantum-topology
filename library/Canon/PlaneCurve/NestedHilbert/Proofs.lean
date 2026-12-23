/-
Proof of the result on the nested punctual Hilbert schemes of a plane curve germ.
-/
import Canon.Lemmas.PlaneCurve.Truncation
import Canon.Lemmas.Grassmannian.ZariskiClosedPairTopology
import Canon.Lemmas.SingularCohomology.CompactRetractFinite
import Canon.PlaneCurve.NestedHilbert.Statements

/-!
# The nested punctual Hilbert schemes of a plane curve germ

The proof of `PlaneCurve.nestedPairs_projective_eulerCharacteristic`.
-/

open Module AlgebraicTopology

namespace PlaneCurve

/-- The nested punctual Hilbert schemes of a plane curve germ are projective varieties whose
classical topology has rational cohomology of finite type; neither reducedness nor `f(0) = 0` is
needed.

Route: the source only defines these spaces; what stands behind the text is standard. By Nakayama's
lemma an ideal of colength `n` contains `𝔪^n` (`PlaneCurve.maximalIdeal_pow_le_of_rank_eq`), so the
pairs are the pairs of subspaces `W₂ ⊆ W₁` of `R/𝔪^N` with `x W₁, y W₁ ⊆ W₂`, a condition cut out by
bilinear equations in the Plücker coordinates (`PlaneCurve.isZariskiClosedPair_nestedHilbertImage`),
and a linear section of `R → R/𝔪^N'` gives the regular change of `N`
(`PlaneCurve.exists_regular_nestedHilbertImage_equiv`). Departure: the triangulation of algebraic
sets is not used. Orthogonal projectors turn a closed set of pairs into a compact real algebraic set
(`Module.Grassmannian.IsZariskiClosedPair.exists_homeomorph_zeroSet`), which is a neighbourhood
retract by cylindrical cell decomposition, so its homology is of finite type
(`RealAlgebraic.exists_isHomologyFinite_zeroSet`), and so is the rational cohomology
(`AlgebraicTopology.IsHomologyFinite.finite_singularCohomologyB_rat`). -/
theorem nestedPairs_projective_eulerCharacteristic_proved (f : convergentSeries)
    (_hf0 : MvPowerSeries.constantCoeff (f : MvPowerSeries (Fin 2) ℂ) = 0)
    (_hf : Squarefree f) (l m : ℕ) :
    (∀ (n : ℕ) (I : Ideal (LocalRing f)),
        Module.rank ℂ (LocalRing f ⧸ I) = n → maximalIdeal f ^ n ≤ I) ∧
    (∀ N : ℕ, Module.Finite ℂ (Truncation f N)) ∧
    (∀ N, l + m ≤ N →
      (∃ e : nestedPairs f l m ≃ nestedHilbertImage f l m N,
        ∀ p : nestedPairs f l m, (e p).1.1.toSubmodule = truncate f N p.1.1 ∧
          (e p).1.2.toSubmodule = truncate f N p.1.2) ∧
      Grassmannian.IsZariskiClosedPair (nestedHilbertImage f l m N)) ∧
    (∀ N N', l + m ≤ N → l + m ≤ N' →
      ∃ e : nestedHilbertImage f l m N ≃ nestedHilbertImage f l m N',
        (∀ (W : nestedHilbertImage f l m N) (p : Ideal (LocalRing f) × Ideal (LocalRing f)),
          p ∈ nestedPairs f l m → truncate f N p.1 = W.1.1.toSubmodule →
          truncate f N p.2 = W.1.2.toSubmodule →
          truncate f N' p.1 = (e W).1.1.toSubmodule ∧ truncate f N' p.2 = (e W).1.2.toSubmodule) ∧
        Grassmannian.IsRegularPairMap _ _ e ∧ Grassmannian.IsRegularPairMap _ _ e.symm) ∧
    ∀ N, l + m ≤ N →
      CompactSpace (nestedHilbertSpaceAt f l m N) ∧
      (∀ i : ℕ, Module.Finite ℚ (singularCohomologyB ℚ (nestedHilbertSpaceAt f l m N) ℚ i)) ∧
      ∃ B : ℕ,
        (∀ i, B ≤ i → Subsingleton (singularCohomologyB ℚ (nestedHilbertSpaceAt f l m N) ℚ i)) ∧
        eulerCharacteristic (nestedHilbertSpaceAt f l m N) = ∑ i ∈ Finset.range B,
          (-1) ^ i *
          (finrank ℚ (singularCohomologyB ℚ (nestedHilbertSpaceAt f l m N) ℚ i) : ℤ) := by
  refine ⟨fun n I h => maximalIdeal_pow_le_of_rank_eq h, finite_truncation f,
    fun N hN => ⟨exists_nestedPairsEquiv hN, isZariskiClosedPair_nestedHilbertImage hN⟩,
    fun N N' hN hN' => exists_regular_nestedHilbertImage_equiv hN hN', fun N hN => ?_⟩
  rw [nestedHilbertSpaceAt_eq hN]
  have := finite_truncation f N
  have hclosed := isZariskiClosedPair_nestedHilbertImage (f := f) (l := l) (m := m) hN
  have hcompact := hclosed.compactSpace
  obtain ⟨B, hB⟩ := hclosed.exists_isHomologyFinite
  exact ⟨hcompact,
    fun i =>
      IsHomologyFinite.finite_singularCohomologyB_rat (Z := nestedHilbertImageSpace f l m N) hB i,
    B, fun i hi => IsHomologyFinite.subsingleton_singularCohomologyB_rat
      (Z := nestedHilbertImageSpace f l m N) hB hi,
    IsHomologyFinite.eulerCharacteristic_eq_sum_finrank_rat
      (Z := nestedHilbertImageSpace f l m N) hB⟩

end PlaneCurve
