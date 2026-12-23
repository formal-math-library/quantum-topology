/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Evaluation.Generators
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Germ.GeneratorChi
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Germ.IdealDictionary
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Germ.SeriesSum

/-!
# The series of a Weierstrass germ in coordinates

For a distinguished polynomial `W` the series of its germ is read on the ideals of colength `l` as
subspaces of the window: each counts `(1 - A) ^ k`, with `k` the dimensions left over by `x` and
`y`, the number of its generators.

## Main results

* `SkeinStructure.PlaneCurve.germSeries_toSeries_eq_subspaceSum`
* `SkeinStructure.PlaneCurve.germSeries_toSeries`
-/

open Module Polynomial
open SkeinStructure.PlaneGerm (xSeries toSeries)

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

noncomputable section

namespace SkeinStructure.PlaneCurve

open _root_.PlaneCurve (Truncation)

/-- **The series of a Weierstrass germ** counts `(1 - A) ^ (number of generators)` over the ideals
of colength `l` of `ℂ[[x]][y] / (W)`. -/
theorem germSeries_toSeries_eq_subspaceSum (W : Polynomial xSeries) (hW : W.Monic)
    (h0 : (W.map xExpansion).map PowerSeries.constantCoeff = Polynomial.X ^ W.natDegree) :
    germSeries (toSeries W) = PowerSeries.mk fun l =>
      subspaceSum (idealSubspaces (W.map xExpansion) l) fun V =>
        (1 - Polynomial.X : Polynomial ℤ) ^ (finrank ℂ V -
          finrank ℂ ↥(V.map (mulX (l + 1) (W.map xExpansion).natDegree) ⊔
            V.map (mulY (W.map xExpansion) (l + 1) (W.map xExpansion).natDegree))) := by
  refine PowerSeries.ext fun l => ?_
  obtain ⟨π, hsurj, hker, himg⟩ := exists_windowProjection hW l h0
  have hl : l < ((W.map xExpansion).natDegree + 1) * (l + 1) :=
    lt_of_lt_of_le l.lt_succ_self (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  let D := finrank ℂ (Truncation (toSeries W) (((W.map xExpansion).natDegree + 1) * (l + 1)))
  rw [coeff_germSeries_eq_sum (eulerCharacteristic_nestedHilbertSpace_eq_sum π hsurj hl hker),
    PowerSeries.coeff_mk,
    subspaceSum_eq_sum (fun k : Fin (D + 1) => generatorSubspaces π l k)
      (fun k => (1 - Polynomial.X : Polynomial ℤ) ^ (k : ℕ))
      (fun k => isConstructible_generatorSubspaces π hsurj hl hker k)]
  · exact (Fin.sum_univ_eq_sum_range
      (fun k => subspaceChi (generatorSubspaces π l k) • (1 - Polynomial.X : Polynomial ℤ) ^ k)
      (D + 1)).symm
  · intro k k' hkk'
    simp only [generatorSubspaces, himg]
    exact Set.disjoint_left.2 fun V hV hV' => hkk' (Fin.ext (hV.2.symm.trans hV'.2))
  · refine Set.Subset.antisymm (fun V hV => ?_) (Set.iUnion_subset fun k => ?_)
    · have hV' : V ∈ generatorSubspaces π l (finrank ℂ V -
          finrank ℂ ↥(V.map (mulX (l + 1) (W.map xExpansion).natDegree) ⊔
            V.map (mulY (W.map xExpansion) (l + 1) (W.map xExpansion).natDegree))) := by
        rw [generatorSubspaces, himg]
        exact ⟨hV, rfl⟩
      obtain ⟨I, ⟨hI, hk⟩, -⟩ := hV'
      refine Set.mem_iUnion.2 ⟨⟨_, Nat.lt_succ_of_le (hk.symm ▸ generatorCount_le_finrank hl hI)⟩,
        ?_⟩
      rw [generatorSubspaces, himg]
      exact ⟨hV, rfl⟩
    · rw [generatorSubspaces, himg]
      exact fun V hV => hV.1
  · intro k V hV
    rw [generatorSubspaces, himg] at hV
    exact congrArg _ hV.2

/-- **The series of a Weierstrass germ** is the series of symmetric functions of its polynomial
at the alphabet `(1 - A) / (1 - Q)`. -/
theorem germSeries_toSeries (W : Polynomial xSeries) (hW : W.Monic)
    (h0 : (W.map xExpansion).map PowerSeries.constantCoeff = Polynomial.X ^ W.natDegree) :
    germSeries (toSeries W) = evalSeries (symSeries (W.map xExpansion)) := by
  rw [germSeries_toSeries_eq_subspaceSum W hW h0, evalSeries_symSeries _ (hW.map _)
    (by rw [h0, hW.natDegree_map])]

end SkeinStructure.PlaneCurve

end
