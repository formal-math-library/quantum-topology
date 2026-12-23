/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.Homogeneous
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.Product
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.Translate
import Canon.PlaneCurve.OblomkovShende.Proofs.Induction.LinearProduct
import Canon.PlaneCurve.OblomkovShende.Proofs.Induction.SliceSplit
import Canon.PlaneCurve.OblomkovShende.Proofs.Pattern.Rows

/-!
# Patterns of clustered roots

The roots of a monic polynomial fall into clusters round the roots of its residual polynomial; the
pattern is the product of the patterns of the clusters.

## Main results

* `SkeinStructure.PlaneCurve.hasPattern_of_clusters`.
* `SkeinStructure.PlaneCurve.hasPattern_of_translate`.
-/

open Filter Polynomial Braid
open scoped Topology
open SkeinStructure.PlaneGerm

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {K : Type} [Field K] {v s : Kˣ} {R : SkeinReading K v s} {n : ℕ}

/-- The pattern does not see a translation of the roots by a constant. -/
theorem hasPattern_of_translate (P : Polynomial xSeries) (hP : P.Monic) (S : RootSystem n)
    (hS : S.IsSliceRoots P) (c : ℂ)
    (h : ∀ S' : RootSystem n,
      S'.IsSliceRoots (P.comp (Polynomial.X + Polynomial.C (algebraMap ℂ xSeries c))) →
        R.HasPattern S'
          (symSeries ((P.comp (Polynomial.X + Polynomial.C (algebraMap ℂ xSeries c))).map
            xExpansion))) :
    R.HasPattern S (symSeries (P.map xExpansion)) := by
  have e : P.comp (Polynomial.X - Polynomial.C (algebraMap ℂ xSeries (-c))) =
      P.comp (Polynomial.X + Polynomial.C (algebraMap ℂ xSeries c)) := by
    rw [map_neg, map_neg, sub_neg_eq_add]
  have hG : symSeries ((P.comp (Polynomial.X + Polynomial.C (algebraMap ℂ xSeries c))).map
      xExpansion) = symSeries (P.map xExpansion) := by
    rw [← e, Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      symSeries_comp _ (hP.map _)]
  have hS' := hS.translate (-c)
  rw [e] at hS'
  have h' := hasPattern_translate R (hG ▸ h _ hS') (fun _ => c) analyticAt_const
    (Filter.Eventually.of_forall fun _ => rfl)
  exact h'.of_relabel (Equiv.refl _) (by simp)
    fun i => Filter.Eventually.of_forall fun T => by simp

/-- The patterns of the clusters give the pattern of the product. -/
theorem hasPattern_of_clusters (T : Finset ℂ) (hT : T.Nonempty) (P : ℂ → Polynomial xSeries)
    (hmon : ∀ c ∈ T, (P c).Monic)
    (hres : ∀ c ∈ T, (P c).map ((PowerSeries.constantCoeff (R := ℂ)).comp xExpansion) =
      (Polynomial.X - Polynomial.C c) ^ (P c).natDegree)
    (h : ∀ c ∈ T, ∀ S : RootSystem (P c).natDegree, S.IsSliceRoots (P c) →
      R.HasPattern S (symSeries ((P c).map xExpansion)))
    (S : RootSystem n) (hS : S.IsSliceRoots (∏ c ∈ T, P c)) :
    R.HasPattern S (symSeries ((∏ c ∈ T, P c).map xExpansion)) := by
  classical
  induction hT using Finset.Nonempty.cons_induction generalizing n with
  | singleton c =>
    rw [Finset.prod_singleton] at hS ⊢
    obtain ⟨-, rfl, -⟩ := id hS
    exact h c (Finset.mem_singleton_self c) S hS
  | cons c T hcT hne ih =>
    rw [Finset.prod_cons] at hS ⊢
    have hc : c ∈ Finset.cons c T hcT := Finset.mem_cons_self c T
    have hTc : ∀ d ∈ T, d ∈ Finset.cons c T hcT := fun d hd => Finset.mem_cons.2 (Or.inr hd)
    have hQ : (∏ d ∈ T, P d).Monic := monic_prod_of_monic _ _ fun d hd => hmon d (hTc d hd)
    have hco : IsCoprime ((P c).map ((PowerSeries.constantCoeff (R := ℂ)).comp xExpansion))
        ((∏ d ∈ T, P d).map ((PowerSeries.constantCoeff (R := ℂ)).comp xExpansion)) := by
      rw [Polynomial.map_prod, hres c hc]
      refine IsCoprime.prod_right fun d hd => ?_
      rw [hres d (hTc d hd)]
      exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (sub_ne_zero.2 fun e : c = d => hcT (e ▸ hd)).isUnit).pow
    obtain ⟨hn, S₁, S₂, hN, hne', e, h₁, h₂, hN₁, hr⟩ := hS.exists_append (hmon c hc) hQ hco
    subst hn
    have p₁ := h c hc S₁ h₁
    have p₂ := ih (fun d hd => hmon d (hTc d hd)) (fun d hd => hres d (hTc d hd))
      (fun d hd => h d (hTc d hd)) S₂ h₂
    have hdeg : ∀ (q : Polynomial xSeries), q.Monic → ∀ l (μ : YoungDiagram),
        μ.cells.card ≠ q.natDegree → (SymmetricFunction.schurBasis ℤ).repr
          (PowerSeries.coeff l (symSeries (q.map xExpansion))) μ = 0 := fun q hq l μ hμ =>
      repr_coeff_symSeries_eq_zero _ (hq.map _) l μ (by rwa [hq.natDegree_map])
    have hp := hasPattern_append R hN hne' (hdeg _ (hmon c hc)) (hdeg _ hQ) p₁ p₂
    rw [Polynomial.map_mul, symSeries_mul _ _ ((hmon c hc).map _) (hQ.map _)
      (by rwa [Polynomial.map_map, Polynomial.map_map])]
    exact hp.of_relabel e.symm hN₁ fun i => by simpa using (hr (e.symm i)).symm

end SkeinStructure.PlaneCurve
