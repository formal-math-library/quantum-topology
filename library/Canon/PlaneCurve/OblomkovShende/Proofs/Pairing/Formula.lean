/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Assembly.Separation
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Pairing.CompleteProducts
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Pairing.ContentSumLower
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Pattern.SchurExpansion
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.Homogeneous
import Canon.PlaneCurve.OblomkovShende.Proofs.Gluing.DeepLinear
import Canon.PlaneCurve.OblomkovShende.Proofs.Pairing.TestGerms

/-!
# The pairing formula

Multiplication by a staircase acts linearly on the Schur series, since one deep branch does.  So
the specialised series of the product is a combination of the Schur series of `W`, and the
coefficients are found on the test germs `∏ (y - c x) ^ k c`, whose series are the twisted
products of complete functions: they are the pairings of the Schur functions with the staircase.

## Main statement

* `SkeinStructure.PlaneCurve.evalSeries_mul_staircase`: the pairing formula.
-/

open Polynomial
open SymmetricFunction (schur schurBasis complete isWeightedHomogeneous_schur)

noncomputable section

namespace SkeinStructure.PlaneCurve

/-- **A staircase acts linearly on the Schur series.** -/
theorem exists_schurSeries_mul_staircase :
    ∀ {n : ℕ} (Ns : List ℕ), IsStaircase n Ns → ∀ ν : YoungDiagram,
      ∃ c : YoungDiagram →₀ PowerSeries ℤ, ∀ W : Polynomial (PowerSeries ℂ), W.Monic →
        W.map PowerSeries.constantCoeff = X ^ n →
        schurSeries ν (symSeries (W * staircase Ns)) =
          c.sum fun μ r => r * schurSeries μ (symSeries W)
  | n, [], _, ν => ⟨Finsupp.single ν 1, fun W _ _ => by simp [staircase]⟩
  | n, N :: t, ⟨hN, hN1, ht⟩, ν => by
    obtain ⟨c, hc⟩ := exists_schurSeries_mul_staircase t ht ν
    choose d hd using exists_symSeries_mul_deepBranch n N hN
    refine ⟨c.sum fun μ r => r • d μ, fun W hW h0 => ?_⟩
    have e : staircase (N :: t) = (X ^ N - C PowerSeries.X) * staircase t := by
      simp [staircase]
    have hW' : (W * (X ^ N - C PowerSeries.X)).Monic :=
      hW.mul (monic_X_pow_sub_C _ (by omega))
    have h0' : (W * (X ^ N - C PowerSeries.X)).map PowerSeries.constantCoeff = X ^ (n + N) := by
      simp [Polynomial.map_mul, h0, pow_add]
    rw [e, ← mul_assoc, hc _ hW' h0', Finsupp.sum_sum_index (fun _ => zero_mul _)
      fun _ a b => add_mul a b _]
    refine Finsupp.sum_congr fun μ _ => ?_
    rw [Finsupp.sum_smul_index' fun _ => zero_mul _, hd μ W hW h0, Finsupp.mul_sum]
    simp only [smul_eq_mul, mul_assoc]

/-- The degree of the product with a staircase. -/
theorem natDegree_mul_staircase {W : Polynomial (PowerSeries ℂ)} (hW : W.Monic) :
    ∀ Ns : List ℕ, (∀ N ∈ Ns, 0 < N) →
      (W * staircase Ns).Monic ∧ (W * staircase Ns).natDegree = W.natDegree + Ns.sum
  | [], _ => by simp [staircase, hW]
  | N :: t, h => by
    have hN : N ≠ 0 := Nat.pos_iff_ne_zero.1 (h N (by simp))
    obtain ⟨hm, hd⟩ := natDegree_mul_staircase hW t fun M hM => h M (by simp [hM])
    have e : W * staircase (N :: t) = (X ^ N - C PowerSeries.X) * (W * staircase t) := by
      simp [staircase, mul_left_comm]
    rw [e, (monic_X_pow_sub_C _ hN).natDegree_mul hm, hd, natDegree_X_pow_sub_C, List.sum_cons]
    exact ⟨(monic_X_pow_sub_C _ hN).mul hm, by omega⟩

/-- The specialised series of the product with a staircase is linear in the Schur series. -/
theorem exists_evalSeries_mul_staircase {n : ℕ} {Ns : List ℕ} (hN : IsStaircase n Ns)
    (h1 : ∀ N ∈ Ns, 1 < N) :
    ∃ a : YoungDiagram → PowerSeries (Polynomial ℤ), ∀ W : Polynomial (PowerSeries ℂ), W.Monic →
      W.map PowerSeries.constantCoeff = X ^ n →
      evalSeries (symSeries (W * staircase Ns)) = ∑ μ ∈ YoungDiagram.ofCard n,
        PowerSeries.map (Int.castRingHom _) (schurSeries μ (symSeries W)) * a μ := by
  choose c hc using exists_schurSeries_mul_staircase Ns hN
  refine ⟨fun μ => ∑ ν ∈ YoungDiagram.ofCard (n + Ns.sum),
    PowerSeries.map (Int.castRingHom _) (c ν μ) * unknotEval (schur ℤ ν), fun W hW h0 => ?_⟩
  have hdeg : W.natDegree = n := by
    rw [← hW.natDegree_map PowerSeries.constantCoeff, h0, natDegree_X_pow]
  obtain ⟨hm, hd⟩ := natDegree_mul_staircase hW Ns fun N hN => (h1 N hN).le
  rw [hdeg] at hd
  have hsum : ∀ ν, schurSeries ν (symSeries (W * staircase Ns)) =
      ∑ μ ∈ YoungDiagram.ofCard n, c ν μ * schurSeries μ (symSeries W) := fun ν => by
    rw [hc ν W hW h0, Finsupp.sum]
    refine Finset.sum_congr_of_eq_on_inter (fun μ _ hμ => ?_) (fun μ _ hμ => ?_) fun μ _ _ => rfl
    · rw [YoungDiagram.mem_ofCard, ← hdeg] at hμ
      rw [show schurSeries μ (symSeries W) = 0 from PowerSeries.ext fun l =>
        by simpa [schurSeries] using repr_coeff_symSeries_eq_zero W hW l μ hμ, mul_zero]
    · rw [Finsupp.notMem_support_iff.1 hμ, zero_mul]
  rw [evalSeries_eq_sum (n := n + Ns.sum) fun l μ hμ =>
    repr_coeff_symSeries_eq_zero _ hm l μ (by rwa [hd])]
  simp only [hsum, map_sum, Finset.sum_mul, Finset.mul_sum, map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  ring

/-- The coefficients of the linear formula are the pairings, by the test germs. -/
theorem X_pow_twistExponent_mul_eq_pairingSeries {n : ℕ} {Ns : List ℕ} (h1 : ∀ N ∈ Ns, 1 < N)
    {a : YoungDiagram → PowerSeries (Polynomial ℤ)}
    (ha : ∀ W : Polynomial (PowerSeries ℂ), W.Monic → W.map PowerSeries.constantCoeff = X ^ n →
      evalSeries (symSeries (W * staircase Ns)) = ∑ μ ∈ YoungDiagram.ofCard n,
        PowerSeries.map (Int.castRingHom _) (schurSeries μ (symSeries W)) * a μ)
    {μ : YoungDiagram} (hμ : μ ∈ YoungDiagram.ofCard n) :
    PowerSeries.X ^ twistExponent μ * a μ = pairingSeries μ Ns := by
  classical
  let L : MvPolynomial ℕ ℤ →+ PowerSeries (Polynomial ℤ) :=
    AddMonoidHom.mk' (fun f => evalSeries (twistSeries
      (PowerSeries.C f * symSeries (crossedStaircase Ns)))) fun f g => by
        rw [map_add, add_mul, twistSeries_add, evalSeries_add]
  let L' : MvPolynomial ℕ ℤ →+ PowerSeries (Polynomial ℤ) :=
    AddMonoidHom.mk' (fun f => ∑ μ ∈ YoungDiagram.ofCard n,
      (schurBasis ℤ).repr f μ • (PowerSeries.X ^ twistExponent μ * a μ)) fun f g => by
        simp only [map_add, Finsupp.add_apply, add_zsmul, Finset.sum_add_distrib]
  have h := apply_eq_of_forall_prod_complete (n := n) L L' (fun T k hT hk => ?_)
    (YoungDiagram.mem_ofCard.1 hμ ▸ isWeightedHomogeneous_schur ℤ μ)
  · simp only [L, L', AddMonoidHom.mk'_apply, ← SymmetricFunction.schurBasis_apply,
      (schurBasis ℤ).repr_self_apply] at h
    simp only [ite_smul, one_zsmul, zero_smul, Finset.sum_ite_eq, if_pos hμ,
      SymmetricFunction.schurBasis_apply] at h
    exact h.symm
  · have hp : (∏ c ∈ T, (X - C (PowerSeries.C c * PowerSeries.X)) ^ k c :
        Polynomial (PowerSeries ℂ)).Monic :=
      monic_prod_of_monic _ _ fun c _ => (monic_X_sub_C _).pow _
    have := ha _ hp (by simp [Polynomial.map_prod, Finset.prod_pow_eq_pow_sum, hk])
    rw [evalSeries_symSeries_lines_mul_staircase T hT k Ns h1,
      symSeries_prod_line_pow T k] at this
    simp only [L, L', AddMonoidHom.mk'_apply, this]
    refine Finset.sum_congr rfl fun ν _ => ?_
    have hC : schurSeries ν (PowerSeries.C (∏ c ∈ T, complete ℤ (k c))) =
        PowerSeries.C ((schurBasis ℤ).repr (∏ c ∈ T, complete ℤ (k c)) ν) := by
      simpa using schurSeries_map_mul_C ν 1 (∏ c ∈ T, complete ℤ (k c))
    rw [schurSeries_twistSeries, hC, map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_C,
      eq_intCast, map_intCast, zsmul_eq_mul]
    ring

/-- **The pairing formula**: the series of the product with a staircase is the sum over the
diagrams of the Schur series times their pairings with the staircase. -/
theorem evalSeries_mul_staircase (n : ℕ) (W : Polynomial (PowerSeries ℂ)) (hW : W.Monic)
    (hd : W.map PowerSeries.constantCoeff = Polynomial.X ^ n) (Ns : List ℕ)
    (hN : IsStaircase n Ns) :
    PowerSeries.X ^ (2 * n.choose 2) * evalSeries (symSeries (W * staircase Ns)) =
      ∑ᶠ μ : YoungDiagram, if μ.cells.card = n then
        PowerSeries.X ^ ((n.choose 2 : ℕ) + μ.contentSum).toNat *
          PowerSeries.map (Int.castRingHom _) (schurSeries μ (symSeries W)) * pairingSeries μ Ns
      else 0 := by
  have h1 : ∀ N ∈ Ns, 1 < N := hN.one_lt
  obtain ⟨a, ha⟩ := exists_evalSeries_mul_staircase hN h1
  rw [ha W hW hd, finsum_eq_sum_of_support_subset _ (s := YoungDiagram.ofCard n) fun μ hμ => by
    by_contra h
    exact hμ (if_neg fun e => h (YoungDiagram.mem_ofCard.2 e)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have hcard : μ.cells.card = n := YoungDiagram.mem_ofCard.1 hμ
  have h2 := contentSum_le μ
  have h3 := neg_contentSum_le μ
  rw [if_pos hcard, ← X_pow_twistExponent_mul_eq_pairingSeries h1 ha hμ, twistExponent, hcard]
  rw [hcard] at h2 h3
  rw [show 2 * n.choose 2 = ((n.choose 2 : ℕ) + μ.contentSum).toNat +
    ((n.choose 2 : ℕ) - μ.contentSum).toNat by omega, pow_add]
  ring

end SkeinStructure.PlaneCurve

end
