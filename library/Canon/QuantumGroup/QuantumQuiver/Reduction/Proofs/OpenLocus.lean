/-
The centre of the quantised open locus of a quiver, and its reduction.
-/
import Canon.Lemmas.Supplements.QuantumQuiver.FrobeniusSemiInvariants
import Canon.Lemmas.Supplements.QuantumQuiver.ReductionSheaf
import Canon.Lemmas.ShortProofs.QuiverReduction.ChartTransport
import Canon.QuantumGroup.QuantumQuiver.Reduction.Proofs.StableReduction

/-!
# From the centre of `D_q(Mat(Q, d))°` to `M_fr(Q, d)°`

Let `δ` be the product of the determinants of the loops, a function on `M_fr(Q, d)°`.  Quantum
Frobenius makes it invertible, and the centre of `D_q(Mat(Q, d))°` is the localisation of
`O(M_fr(Q, d)°)` at `δ`.  Where `δ` does not vanish and the moment map is in the big cell, the
algebra is Azumaya.  The same localisation takes the reduction over the spectrum of the centre to
the reduction over the multiplicative quiver variety.

## Main results

* `Supplements.isUnit_locusFrobenius_loopDeterminant`: `δ` becomes invertible.
* `Supplements.exists_pow_mul_eq_locusFrobenius`: central elements are fractions with powers of
  `δ` as denominators.
* `Supplements.gen_pow_mem_range_locusFrobenius`: the `ℓ`-th powers of the generators of an arrow
  between different vertices are values of quantum Frobenius.
* `Supplements.isAzumaya_atPrime_locusFrobenius`: the algebra is Azumaya over the big cell.
* `Supplements.isReductionSheaf_directImage_momentChart`: the sheaf of reduced algebras is a
  direct image.
-/

noncomputable section

open QuantumGroup SourceTargetQuiver ShortProofs.QuiverReduction FurtherTheory.QuiverAzumaya
open scoped TensorProduct

namespace Supplements

variable {Q : SourceTargetQuiver.{0, 0}} {d : Q.I₀ → ℕ} [DecidableEq Q.I₀] [Fintype Q.I₀]
  [Fintype Q.I₁] [LinearOrder Q.I₁] {q : ℂˣ} {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
  (hq : IsPrimitiveRoot (q : ℂ) ℓ)

/-- Quantum Frobenius makes `δ` invertible. -/
theorem isUnit_locusFrobenius_loopDeterminant :
    IsUnit (locusFrobenius Q d hℓ hℓ1 hq (loopDeterminant Q d)) := by
  rw [locusFrobenius_eq, AlgHom.comp_apply]
  exact isMomentChart_momentChart.isUnit.map _

/-- **A central element is a fraction of values of quantum Frobenius**, with a power of `δ` as its
denominator. -/
theorem exists_pow_mul_eq_locusFrobenius {c : DetLocalizedQuantumQuiverAlgebra q Q d}
    (hc : c ∈ Subalgebra.center ℂ (DetLocalizedQuantumQuiverAlgebra q Q d)) :
    ∃ z n, locusFrobenius Q d hℓ hℓ1 hq (loopDeterminant Q d) ^ n * c =
      locusFrobenius Q d hℓ hℓ1 hq z := by
  rw [← (hasMatrixFibres hℓ hℓ1 hq fun z a => (Subalgebra.mem_center_iff.1
    (frobeniusEmbedding_mem_center Q d hℓ hℓ1 hq z) a).symm).range_eq_center] at hc
  obtain ⟨c, rfl⟩ := hc
  obtain ⟨z, n, e⟩ := isMomentChart_momentChart.surj c
  refine ⟨z, n, ?_⟩
  rw [locusFrobenius_eq, AlgHom.comp_apply, AlgHom.comp_apply, ← e, map_mul, map_pow]
  rfl

omit [Fintype Q.I₀] in
/-- The `ℓ`-th powers of the generators of an arrow between different vertices are values of quantum
Frobenius. -/
theorem gen_pow_mem_range_locusFrobenius {e : Q.I₁} (he : Q.s e ≠ Q.t e) (i : Fin (d (Q.s e)))
    (j : Fin (d (Q.t e))) :
    DetLocalizedQuantumQuiverAlgebra.gen q Q d (.inl e) i j ^ ℓ ∈
        (locusFrobenius Q d hℓ hℓ1 hq).range ∧
      DetLocalizedQuantumQuiverAlgebra.gen q Q d (.inr e) j i ^ ℓ ∈
        (locusFrobenius Q d hℓ hℓ1 hq).range := by
  refine ⟨?_, ⟨_, congrFun (congrFun ((isLocusFrobenius_locusFrobenius hℓ hℓ1 hq e).1 he).2 j) i⟩⟩
  have h := Subalgebra.smul_mem _ ((locusFrobenius Q d hℓ hℓ1 hq).mem_range_self
    (FramedLocusRing.gen ℂ Q d (.inl e) i j)) (((q : ℂ) - ↑q⁻¹) ^ ℓ)⁻¹
  rwa [locusFrobenius_arrow hℓ hℓ1 hq he, inv_smul_smul₀ (pow_ne_zero ℓ
    (QuiverFrobenius.sub_inv_ne_zero_of_odd hℓ hℓ1 hq))] at h

/-- **The algebra is Azumaya over the big cell**, where `δ` does not vanish. -/
theorem isAzumaya_atPrime_locusFrobenius :
    letI := (locusFrobenius Q d hℓ hℓ1 hq).toRingHom.toAlgebra' (locusFrobenius_comm hℓ hℓ1 hq)
    ∀ p : PrimeSpectrum (FramedLocusRing ℂ Q d), loopDeterminant Q d ∉ p.asIdeal →
      (∀ v, (FramedLocusRing.momentMap ℂ Q d v).map
          (algebraMap (FramedLocusRing ℂ Q d) (Localization.AtPrime p.asIdeal)) ∈
        bigCell (Localization.AtPrime p.asIdeal) (d v)) →
      IsAzumaya (Localization.AtPrime p.asIdeal)
        (Localization.AtPrime p.asIdeal ⊗[FramedLocusRing ℂ Q d]
          DetLocalizedQuantumQuiverAlgebra q Q d) := by
  have hc := fun z a => (Subalgebra.mem_center_iff.1
    (frobeniusEmbedding_mem_center Q d hℓ hℓ1 hq z) a).symm
  have hF := locusFrobenius_eq (Q := Q) (d := d) hℓ hℓ1 hq
  generalize locusFrobenius_comm (Q := Q) (d := d) hℓ hℓ1 hq = hFr
  generalize locusFrobenius Q d hℓ hℓ1 hq = Fr at hF hFr ⊢
  subst hF
  exact isMomentChart_momentChart.isAzumaya_atPrime _ hc
    (fun p hp => (hasMatrixFibres hℓ hℓ1 hq hc).isAzumaya _ hp) hFr

/-- **The sheaf of reduced algebras on the multiplicative quiver variety** is the direct image of
the one over the spectrum of the centre. -/
theorem isReductionSheaf_directImage_momentChart {ξ : Q.I₀ → ℂˣ} {θ : Q.I₀ → ℤ}
    {A : TopCat.Sheaf RingCat (frobeniusVariety Q d (fun v => (ξ v : ℂ) ^ ℓ) θ)}
    {ι : (frobeniusVariety Q d (fun v => (ξ v : ℂ) ^ ℓ) θ).ringCatSheaf ⟶ A}
    (hA : IsFrobeniusReductionSheaf hℓ hℓ1 hq ξ θ A ι) :
    let χ := (isMomentChart_momentChart (Q := Q) (d := d)).isInvariantChart
      (fun v => (ξ v : ℂ) ^ ℓ) θ
    IsReductionSheaf (intertwinesMomentMaps_locusFrobenius hℓ hℓ1 hq)
      (locusFrobenius_mem_semiInvariants (ξ := ξ) (θ := θ) hℓ hℓ1 hq)
      (directImage χ.morphism A)
      (directImageMap χ.morphism A ι) := by
  intro χ
  refine isReductionSheaf_iff_isCentralReductionSheaf.2 ⟨rfl, ?_⟩
  have hF := locusFrobenius_eq (Q := Q) (d := d) hℓ hℓ1 hq
  generalize locusFrobenius_comm (Q := Q) (d := d) hℓ hℓ1 hq = hFr
  generalize locusFrobenius Q d hℓ hℓ1 hq = Fr at hF hFr ⊢
  subst hF
  exact χ.isReductionSheaf_directImage hℓ hℓ1 hq ξ _ hA hFr

end Supplements

end
