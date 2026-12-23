/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.PlaneCurve.Truncation
import Canon.Lemmas.SkeinStructure.PlaneCurve.NestedPairs
import Canon.Lemmas.SkeinStructure.PlaneGerm.MilnorFinite
import Canon.PlaneCurve.OblomkovShende.Proofs.SingularityLink

/-!
# The elementary clauses of Maulik's theorem

Of the five clauses of `PlaneCurve.oblomkovShende_maulik` all but the series identity: the Milnor
number is finite, the link of the singularity exists and is unique, the nested Hilbert schemes are
Zariski closed and in bijection with the pairs of ideals, and for each `l` their Euler
characteristic is non-zero for finitely many `m` only.

## Main results

* `SkeinStructure.PlaneCurve.oblomkovShende_maulik_structural_clauses`.
-/

open scoped Manifold
open Module AlgebraicTopology

namespace SkeinStructure.PlaneCurve

open _root_.PlaneCurve

/-- The first four clauses of Maulik's theorem, all but the series identity. -/
theorem oblomkovShende_maulik_structural_clauses (f : convergentSeries)
    (hf0 : MvPowerSeries.constantCoeff (f : MvPowerSeries (Fin 2) ℂ) = 0) (hf : Squarefree f) :
    Module.Finite ℂ (convergentSeries ⧸ Ideal.span {partialDeriv 0 f, partialDeriv 1 f}) ∧
    (∃ (k : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ),
      IsSingularityLink f L ∧
      (∀ (k' : ℕ) (L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k'),
        IsSingularityLink f L' → k' = k.succ) ∧
      ∀ L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ,
        IsSingularityLink f L' → L'.Equivalent L) ∧
    (∀ l m : ℕ,
      (∃ e : nestedPairs f l m ≃ nestedHilbertImage f l m (l + m),
        ∀ p : nestedPairs f l m, (e p).1.1.toSubmodule = truncate f (l + m) p.1.1 ∧
          (e p).1.2.toSubmodule = truncate f (l + m) p.1.2) ∧
      Grassmannian.IsZariskiClosedPair (nestedHilbertImage f l m (l + m)) ∧
      ∀ p ∈ nestedPairs f l m,
        (p.1, p.1) ∈ nestedPairs f l 0 ∧ (p.2, p.2) ∈ nestedPairs f (l + m) 0) ∧
    ∀ l : ℕ, {m : ℕ | eulerCharacteristic (nestedHilbertSpace f l m) ≠ 0}.Finite :=
  ⟨PlaneGerm.finite_milnor f hf0 hf, exists_unique_singularityLink hf0 hf,
    fun l m => ⟨exists_nestedPairsEquiv le_rfl,
      isZariskiClosedPair_nestedHilbertImage le_rfl,
      fun _ hp => ⟨fst_mem_nestedPairs hp, snd_mem_nestedPairs hp⟩⟩,
    finite_eulerCharacteristic_ne_zero f⟩

end SkeinStructure.PlaneCurve
