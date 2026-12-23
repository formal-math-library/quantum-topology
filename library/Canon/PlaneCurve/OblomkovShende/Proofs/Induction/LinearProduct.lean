/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.PlaneCurve.OblomkovShende.Proofs.Induction.SliceSplit
import Canon.PlaneCurve.OblomkovShende.Proofs.Induction.LinkLaw
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.Append
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.Twist
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.Operations
import Canon.Lemmas.SkeinStructure.SolidTorus.Generation
import Canon.PlaneCurve.OblomkovShende.Proofs.Pattern.Rows
import Canon.Lemmas.SymmetricFunction.SmallDiagrams
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Assembly.Twist
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Germ.XExpansion
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.Homogeneous
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.Translate
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.LinearPower
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.Product

/-!
# Unions of smooth branches

The pattern of a product of distinct factors `y - φ (x)`: the factors with other values at `x = 0`
split off side by side, and when all values agree a translation and a twist lower by one the order
up to which the branches agree.

## Main results

* `SkeinStructure.PlaneCurve.hasPattern_linearProduct`.
-/

open Filter Polynomial Braid
open scoped Topology
open SkeinStructure.PlaneGerm
open SymmetricFunction (schur schurBasis complete)

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

noncomputable section

namespace SkeinStructure.PlaneCurve

open Homfly Homfly.FramedAnnulus

variable {K : Type} [Field K] {v s : Kˣ} {R : SkeinReading K v s} {n : ℕ}

/-- A system whose roots are those of another, relabelled, has its patterns. -/
theorem SkeinReading.HasPattern.of_relabel {S S' : RootSystem n}
    {G : PowerSeries (MvPolynomial ℕ ℤ)} (h : R.HasPattern S' G) (e : Fin n ≃ Fin n)
    (hN : S'.N = S.N) (hr : ∀ i, S'.root (e i) =ᶠ[𝓝 0] S.root i) : R.HasPattern S G :=
  fun w hw => h w (hw.of_relabel e hN hr)

variable (R)

/-- A system without roots has the pattern one. -/
theorem hasPattern_zero (S : RootSystem 0) :
    R.HasPattern S (PowerSeries.C (1 : MvPolynomial ℕ ℤ)) := by
  intro w _
  obtain rfl : w = [] := by
    rcases w with _ | ⟨a, _⟩
    · rfl
    · exact a.1.elim0
  have h1 : ∀ μ : YoungDiagram, μ.cells.card ≠ 0 →
      (schurBasis ℤ).repr (1 : MvPolynomial ℕ ℤ) μ = 0 := fun μ hμ => by
    rw [← SymmetricFunction.SmallDiagrams.schur_bot (R := ℤ), ← SymmetricFunction.schurBasis_apply,
      Module.Basis.repr_self, Finsupp.single_eq_of_ne (by rintro rfl; exact hμ rfl)]
  rw [closure_nil_zero_strands, ← FreeGroup.one_eq_mk, map_one, map_one, toAdd_one, zpow_zero,
    one_smul, R.pattern_C h1, map_one, map_one]

/-- The union of smooth branches, by the order up to which they agree. -/
theorem hasPattern_linearProduct_of_coeff_ne (k : ℕ) :
    ∀ (n : ℕ) (φ : Fin n → xSeries),
      (∀ i j, i ≠ j → ∃ m < k,
        PowerSeries.coeff m (xExpansion (φ i)) ≠ PowerSeries.coeff m (xExpansion (φ j))) →
      ∀ (P : Polynomial xSeries), P = ∏ i : Fin n, (Polynomial.X - Polynomial.C (φ i)) →
      ∀ S : RootSystem n, S.IsSliceRoots P →
        R.HasPattern S (symSeries (P.map xExpansion)) := by
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro φ hφ P hP S hS
  rcases n with _ | _ | n
  · rw [show P.map xExpansion = (X - C (PowerSeries.C (0 : ℂ))) ^ 0 by simp [hP],
      symSeries_linear_pow]
    simpa [complete] using hasPattern_zero R S
  · have hX : P.map xExpansion = (X - C (PowerSeries.C (0 : ℂ))).comp
        (X - C (xExpansion (φ 0))) := by
      simp [hP]
    have h1 : symSeries (X - C (PowerSeries.C (0 : ℂ))) = PowerSeries.C (complete ℤ 1) := by
      simpa using symSeries_linear_pow 1 0
    rw [hX, symSeries_comp _ (monic_X_sub_C _), h1]
    exact hasPattern_single R S
  let c : Fin (n + 1 + 1) → ℂ := fun i => PowerSeries.constantCoeff (xExpansion (φ i))
  have hmonic : ∀ {ι : Type} [Fintype ι] (a : ι → xSeries),
      (∏ i, (X - C (a i))).Monic ∧ (∏ i, (X - C (a i))).natDegree = Fintype.card ι := by
    intro ι _ a
    refine ⟨monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _, ?_⟩
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp
  by_cases hall : ∀ i, c i = c 0
  · -- all branches start at one point
    have hex : ∀ i, ∃ b, φ i - algebraMap ℂ xSeries (c 0) = xVar * b := fun i => by
      refine exists_eq_xVar_mul ?_
      rw [map_sub, map_sub, xExpansion_algebraMap, PowerSeries.constantCoeff_C]
      exact sub_eq_zero.2 (hall i)
    choose ψ hψ using hex
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := by
      obtain ⟨m, hm, -⟩ := hφ 0 1 (by simp)
      exact ⟨k - 1, by omega⟩
    have hψk : ∀ i j, i ≠ j → ∃ m < k,
        PowerSeries.coeff m (xExpansion (ψ i)) ≠
          PowerSeries.coeff m (xExpansion (ψ j)) := by
      intro i j hij
      obtain ⟨m, hm, hne⟩ := hφ i j hij
      rcases m with _ | m
      · simp only [PowerSeries.coeff_zero_eq_constantCoeff] at hne
        exact absurd ((hall i).trans (hall j).symm) hne
      refine ⟨m, by omega, fun he => hne ?_⟩
      have h : ∀ i, PowerSeries.coeff (m + 1) (xExpansion (φ i)) =
          PowerSeries.coeff m (xExpansion (ψ i)) := fun i => by
        rw [← coeff_succ_xExpansion_xVar_mul (ψ i) m, ← hψ i, map_sub, map_sub,
          xExpansion_algebraMap,
          PowerSeries.coeff_C, if_neg (by omega), sub_zero]
      rw [h, h, he]
    set W₀ : Polynomial xSeries := ∏ i : Fin (n + 1 + 1), (X - C (ψ i)) with hW₀
    have hscale : ∀ T : Finset (Fin (n + 1 + 1)), (∏ i ∈ T, (X - C (ψ i))).scaleRoots xVar =
        ∏ i ∈ T, (X - C (xVar * ψ i)) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp [one_scaleRoots]
      | insert a T ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_scaleRoots_of_noZeroDivisors,
          X_sub_C_scaleRoots, ih, mul_comm (ψ a)]
    have hcomp : P.comp (X - C (algebraMap ℂ xSeries (-c 0))) = W₀.scaleRoots xVar := by
      rw [hP, hscale, prod_comp]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [sub_comp, X_comp, C_comp, ← hψ i]
      simp only [map_neg, map_sub]
      ring
    set S' := S.translate (fun _ => -c 0) analyticAt_const (Eventually.of_forall fun _ => rfl)
    have hS' : S'.IsSliceRoots (W₀.scaleRoots xVar) := hcomp ▸ hS.translate (-c 0)
    obtain ⟨S₀, hN₀, hS₀, hroot⟩ := exists_strictSystem S' hS' (hmonic ψ).1
    have hpat := ihk k (by omega) (n + 1 + 1) ψ hψk W₀ rfl S₀ hS₀
    have hser : symSeries (P.map xExpansion) = twistSeries (symSeries (W₀.map xExpansion)) := by
      rw [← twistSeries_symSeries _ ((hmonic ψ).1.map _), twistPoly,
        ← xExpansion_xVar, ← map_scaleRoots _ _ _ (by rw [(hmonic ψ).1.leadingCoeff]; simp),
        ← hcomp, Polynomial.map_comp, Polynomial.map_sub, map_X, map_C,
        symSeries_comp _ (hS.1.map _)]
    rw [hser]
    have h := (hasPattern_twist R hpat).of_relabel (S := S') (Equiv.refl _) hN₀
      fun i => (hroot i).symm
    exact fun w hw => h w
      (hw.translate S (fun _ => -c 0) analyticAt_const (Eventually.of_forall fun _ => rfl))
  -- the branches starting at one point split off
  push Not at hall
  obtain ⟨i₁, hi₁⟩ := hall
  let a := (Fintype.equivFin {i // c i = c 0}).symm
  let b := (Fintype.equivFin {i // ¬c i = c 0}).symm
  set P₁ : Polynomial xSeries := ∏ i, (X - C (φ (a i))) with hP₁
  set P₂ : Polynomial xSeries := ∏ i, (X - C (φ (b i))) with hP₂
  have hmul : P = P₁ * P₂ := by
    rw [hP, hP₁, hP₂, a.prod_comp fun i => (X - C (φ i) : Polynomial xSeries),
      b.prod_comp fun i => (X - C (φ i) : Polynomial xSeries)]
    exact (Fintype.prod_subtype_mul_prod_subtype _ _).symm
  have hmap : ∀ {ι : Type} [Fintype ι] (e : ι → Fin (n + 1 + 1)),
      (∏ i, (X - C (φ (e i)))).map ((PowerSeries.constantCoeff (R := ℂ)).comp xExpansion) =
        ∏ i, (X - C (c (e i))) := by
    intro ι _ e
    simp [Polynomial.map_prod, c]
  have hco : IsCoprime (P₁.map ((PowerSeries.constantCoeff (R := ℂ)).comp xExpansion))
      (P₂.map ((PowerSeries.constantCoeff (R := ℂ)).comp xExpansion)) := by
    rw [hmap, hmap]
    refine IsCoprime.prod_left fun i _ => IsCoprime.prod_right fun j _ =>
      isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.2 (sub_ne_zero.2 ?_))
    rw [(a i).2]
    exact Ne.symm (b j).2
  obtain ⟨hn, S₁, S₂, hN, hne, e, hS₁, hS₂, hN₁, hroot⟩ :=
    (hmul ▸ hS).exists_append (hmonic fun i => φ (a i)).1 (hmonic fun i => φ (b i)).1 hco
  have hpiece : ∀ {ι : Type} [Fintype ι] (f : ι → Fin (n + 1 + 1)), Function.Injective f →
      Fintype.card ι < n + 1 + 1 → ∀ (Q : Polynomial xSeries), Q = ∏ i, (X - C (φ (f i))) →
      ∀ T : RootSystem Q.natDegree, T.IsSliceRoots Q →
        R.HasPattern T (symSeries (Q.map xExpansion)) := by
    intro ι _ f hf hlt Q hQ T hT
    have hdQ : Q.natDegree = Fintype.card ι := hQ ▸ (hmonic fun i => φ (f i)).2
    let g : Fin Q.natDegree ≃ ι := (finCongr hdQ).trans (Fintype.equivFin ι).symm
    refine ihn _ (hdQ.trans_lt hlt) (fun i => φ (f (g i)))
      (fun i j hij => hφ _ _ fun h => hij (g.injective (hf h))) Q ?_ T hT
    exact hQ.trans (g.prod_comp fun i => (X - C (φ (f i)) : Polynomial xSeries)).symm
  have h₁ := hpiece (fun i => (a i : Fin (n + 1 + 1))) (Subtype.val_injective.comp a.injective)
    (by
      rw [Fintype.card_fin]
      exact (Fintype.card_subtype_lt (p := fun i => c i = c 0) hi₁).trans_le
        (Fintype.card_fin _).le) P₁ hP₁ S₁ hS₁
  have h₂ := hpiece (fun i => (b i : Fin (n + 1 + 1))) (Subtype.val_injective.comp b.injective)
    (by
      rw [Fintype.card_fin]
      exact (Fintype.card_subtype_lt (p := fun i => ¬c i = c 0) (not_not_intro rfl)).trans_le
        (Fintype.card_fin _).le) P₂ hP₂ S₂ hS₂
  have hm₁ : (P₁.map xExpansion).Monic := (hmonic fun i => φ (a i)).1.map _
  have hm₂ : (P₂.map xExpansion).Monic := (hmonic fun i => φ (b i)).1.map _
  have h := hasPattern_append R hN hne
    (fun l μ hμ => repr_coeff_symSeries_eq_zero _ hm₁ l μ
      (by rwa [(hmonic fun i => φ (a i)).1.natDegree_map]))
    (fun l μ hμ => repr_coeff_symSeries_eq_zero _ hm₂ l μ
      (by rwa [(hmonic fun i => φ (b i)).1.natDegree_map])) h₁ h₂
  rw [← symSeries_mul _ _ hm₁ hm₂ (by rwa [Polynomial.map_map, Polynomial.map_map]),
    ← Polynomial.map_mul, ← hmul] at h
  have hrel : ∀ {m : ℕ} (hm : m = n + 1 + 1) (T : RootSystem m), T.N = S.N →
      (∀ i, S.root (e i) =ᶠ[𝓝 0] T.root (Fin.cast hm.symm i)) →
      R.HasPattern T (symSeries (P.map xExpansion)) →
      R.HasPattern S (symSeries (P.map xExpansion)) := by
    intro m hm T hNT hr hT
    subst hm
    exact hT.of_relabel e.symm hNT fun i => by simpa using (hr (e.symm i)).symm
  exact hrel hn (S₁.append S₂ hN hne) hN₁ hroot h

/-- **A union of smooth branches has the pattern of its series.** -/
theorem hasPattern_linearProduct (φ : Fin n → xSeries) (hφ : Function.Injective φ)
    (S : RootSystem n)
    (hS : S.IsSliceRoots (∏ i : Fin n, (Polynomial.X - Polynomial.C (φ i) : Polynomial xSeries))) :
    R.HasPattern S
      (symSeries (Polynomial.map xExpansion
        (∏ i : Fin n, (Polynomial.X - Polynomial.C (φ i) : Polynomial xSeries)))) := by
  classical
  have h : ∀ p : Fin n × Fin n, p.1 ≠ p.2 → ∃ m,
      PowerSeries.coeff m (xExpansion (φ p.1)) ≠ PowerSeries.coeff m (xExpansion (φ p.2)) :=
    fun p hp => by
      by_contra hh
      push Not at hh
      exact hp (hφ (xExpansion_injective (PowerSeries.ext hh)))
  choose! m hm using h
  exact hasPattern_linearProduct_of_coeff_ne R (Finset.univ.sup m + 1) n φ
    (fun i j hij => ⟨m (i, j), Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ (i, j))),
      hm (i, j) hij⟩) _ rfl S hS

end SkeinStructure.PlaneCurve

end
