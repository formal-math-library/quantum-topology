/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.Braid.GammaGroup.Shift
import Canon.PlaneCurve.OblomkovShende.Proofs.Pattern.Rows

/-!
# The skein of a satellite of the two Hopf circles

A braid on `n + j` strands which is a full twist followed by the braids `Δₙ⁻² β` and `β'` side by
side has as closure in the annulus the twist of the product of the two closures.  If the closure of
`β` is a combination of closed idempotents and that of `β'` is a pattern, its value at the unknot
is the corresponding combination of the pairings.

## Main results

* `SkeinStructure.PlaneCurve.ev_closure_pairing`: the value of the satellite.
-/

open Braid Homfly Homfly.FramedAnnulus
open SymmetricFunction (schur schurBasis)

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {K : Type} [Field K] {v s : Kˣ} (R : SkeinReading K v s)

/-- The product of a Schur function and a series of degree `j` is a series of degree `n + j`. -/
theorem repr_coeff_C_schur_mul_eq_zero {n j : ℕ} {μ : YoungDiagram} (hμ : μ.cells.card = n)
    {G : PowerSeries (MvPolynomial ℕ ℤ)}
    (hG : ∀ l (ν : YoungDiagram), ν.cells.card ≠ j →
      (schurBasis ℤ).repr (PowerSeries.coeff l G) ν = 0)
    (l : ℕ) (ρ : YoungDiagram) (hρ : ρ.cells.card ≠ n + j) :
    (schurBasis ℤ).repr (PowerSeries.coeff l (PowerSeries.C (schur ℤ μ) * G)) ρ = 0 := by
  rw [PowerSeries.coeff_C_mul, eq_sum_repr_of_forall_card (hG l), Finset.mul_sum, map_sum,
    Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun ν hν => ?_
  have hν' : ν.cells.card = j := YoungDiagram.mem_ofCard.1 hν
  rw [mul_smul_comm, map_zsmul, Finsupp.smul_apply,
    repr_schur_mul_schur_eq_zero (by rwa [hμ, hν']), smul_zero]

/-- Shifting a braid to other strands keeps the exponent sum. -/
theorem toAdd_exponentSum_shiftHom {N k : ℕ} (o : ℕ) (h : o + k ≤ N) (β : Braid.BraidGroup k) :
    Multiplicative.toAdd (Braid.BraidGroup.exponentSum N (Braid.BraidGroup.shiftHom o h β)) =
      Multiplicative.toAdd (Braid.BraidGroup.exponentSum k β) := by
  have e : (Braid.BraidGroup.exponentSum N).comp (Braid.BraidGroup.shiftHom o h) =
      Braid.BraidGroup.exponentSum k :=
    Braid.BraidGroup.monoidHom_ext fun i => by
      rw [MonoidHom.comp_apply, Braid.BraidGroup.shiftHom_σ, Braid.BraidGroup.exponentSum_σ,
        Braid.BraidGroup.exponentSum_σ]
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun e β)

/-- **The value of the satellite**: the closure of `β` paired with the pattern of `β'`. -/
theorem ev_closure_pairing {n j : ℕ} (w : List (Fin (n - 1) × Bool))
    (w₁ : List (Fin (j - 1) × Bool)) (u : List (Fin (n + j - 1) × Bool))
    (a : YoungDiagram →₀ K) (ha : closure _ _ _ w = a.sum fun μ r => r • R.emb (schur K μ))
    (hcard : ∀ μ ∈ a.support, μ.cells.card = n) (G : PowerSeries (MvPolynomial ℕ ℤ))
    (hG : ∀ l (μ : YoungDiagram), μ.cells.card ≠ j →
      (schurBasis ℤ).repr (PowerSeries.coeff l G) μ = 0)
    (hw₁ : closure _ _ _ w₁ = ((s : K) ^ Multiplicative.toAdd
      (BraidGroup.exponentSum j (BraidGroup.mk j (FreeGroup.mk w₁)))) • R.pattern j G)
    (hu : BraidGroup.mk (n + j) (FreeGroup.mk u) = garside (n + j) ^ 2 *
      (BraidGroup.shiftHom 0 (show 0 + n ≤ n + j by omega)
          ((garside n ^ 2)⁻¹ * BraidGroup.mk n (FreeGroup.mk w)) *
        BraidGroup.shiftHom n (le_refl (n + j)) (BraidGroup.mk j (FreeGroup.mk w₁)))) :
    R.ev (closure _ _ _ u) * ((v : K) * s) ^ (n + j) *
        (s : K) ^ Multiplicative.toAdd
          (BraidGroup.exponentSum n (BraidGroup.mk n (FreeGroup.mk w))) =
      (s : K) ^ Multiplicative.toAdd
          (BraidGroup.exponentSum (n + j) (BraidGroup.mk (n + j) (FreeGroup.mk u))) *
        a.sum fun μ r => r * (s : K) ^ (2 * ((n.choose 2 : ℕ) : ℤ) - 2 * μ.contentSum) *
          R.read (evalSeries (twistSeries (PowerSeries.C (schur ℤ μ) * G))) := by
  obtain ⟨τ, hτ, -, -⟩ := AnnulusClosure.exists_closureMap (K := K) (v := v) (s := s)
  set e := Multiplicative.toAdd (BraidGroup.exponentSum n (BraidGroup.mk n (FreeGroup.mk w)))
  set e₁ := Multiplicative.toAdd (BraidGroup.exponentSum j (BraidGroup.mk j (FreeGroup.mk w₁)))
  -- the first closure, one full twist fewer
  obtain ⟨w₀, hw₀, htw₀⟩ := Meridian.annulusTwist_closure v⁻¹ ((s : K) - ↑s⁻¹)
    (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) 1 w
  rw [zpow_neg_one, Subgroup.mem_center_iff.1
    (Subgroup.inv_mem _ (garside_sq_mem_center n))] at hw₀
  have hcl₀ : (closure _ _ _ w₀ : AnnulusAlgebra v s) = ∑ μ ∈ a.support,
      (a μ * (s : K) ^ (-(2 * μ.contentSum))) • R.emb (schur K μ) := by
    refine smul_right_injective _ (Units.ne_zero ((v⁻¹ : Kˣ) ^ (-1 * (n : ℤ)))) ?_
    simp only [Finset.smul_sum]
    rw [← htw₀, ha, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [map_smul, Meridian.annulusTwist_eq_smul_of_isIdempotentClosure
      (Meridian.admissible_sq R.s_pow_ne_one) (τ _) (hτ _) (R.isIdempotentClosure_emb μ),
      hcard μ hμ, smul_smul, smul_smul, inv_zpow']
    refine congrArg (fun c : K => c • R.emb (schur K μ)) ?_
    simp only [neg_mul, neg_neg, one_mul, mul_one, Units.val_mul, Units.val_zpow_eq_zpow_val]
    ring
  -- side by side
  set x := w₀.map (shiftLetter 0 (show 0 + n ≤ n + j by omega)) ++
    w₁.map (shiftLetter n (le_refl (n + j))) with hx
  have hclx : (closure _ _ _ x : AnnulusAlgebra v s) = ∑ μ ∈ a.support,
      (a μ * (s : K) ^ (-(2 * μ.contentSum)) * (s : K) ^ e₁) •
        R.pattern (n + j) (PowerSeries.C (schur ℤ μ) * G) := by
    rw [hx, AnnulusClosure.closure_juxtapose, hcl₀, hw₁, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    have hμ' : ∀ ρ : YoungDiagram, ρ.cells.card ≠ n → (schurBasis ℤ).repr (schur ℤ μ) ρ = 0 :=
      fun ρ hρ => repr_eq_zero_of_isWeightedHomogeneous
        (SymmetricFunction.isWeightedHomogeneous_schur ℤ μ)
        (ne_of_ne_of_eq hρ (hcard μ hμ).symm)
    rw [R.pattern_mul (fun l ρ hρ => ?_) hG, R.pattern_C hμ', Deformation.map_schur,
      smul_mul_smul_comm]
    rw [PowerSeries.coeff_C]
    split_ifs
    · exact hμ' ρ hρ
    · rw [map_zero, Finsupp.zero_apply]
  -- the full twist
  have hmx : BraidGroup.mk (n + j) (FreeGroup.mk x) =
      BraidGroup.shiftHom 0 (show 0 + n ≤ n + j by omega)
          ((garside n ^ 2)⁻¹ * BraidGroup.mk n (FreeGroup.mk w)) *
        BraidGroup.shiftHom n (le_refl (n + j)) (BraidGroup.mk j (FreeGroup.mk w₁)) := by
    rw [hx, ← FreeGroup.mul_mk, map_mul, mk_map_shiftLetter, mk_map_shiftLetter, hw₀]
  obtain ⟨u', hu', htw⟩ := Meridian.annulusTwist_closure v⁻¹ ((s : K) - ↑s⁻¹)
    (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) (-1) x
  rw [neg_neg, zpow_one, Subgroup.mem_center_iff.1 (garside_sq_mem_center _), hmx, ← hu] at hu'
  rw [SkeinReading.closure_eq_of_isConj (show IsConj (BraidGroup.mk _ (FreeGroup.mk u'))
    (BraidGroup.mk _ (FreeGroup.mk u)) by rw [hu']), hclx, map_sum] at htw
  have hclu : (closure _ _ _ u : AnnulusAlgebra v s) = ∑ μ ∈ a.support,
      (a μ * (s : K) ^ (-(2 * μ.contentSum)) * (s : K) ^ e₁ *
        (s : K) ^ (2 * (((n + j).choose 2 : ℕ) : ℤ))) •
          R.pattern (n + j) (twistSeries (PowerSeries.C (schur ℤ μ) * G)) := by
    refine smul_right_injective _
      (Units.ne_zero ((v⁻¹ : Kˣ) ^ (- -1 * ((n + j : ℕ) : ℤ)))) ?_
    simp only [Finset.smul_sum]
    rw [← htw]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [map_smul, R.annulusTwist_pattern, smul_smul, smul_smul, inv_zpow']
    refine congrArg (fun c : K => c • R.pattern _ _) ?_
    simp only [neg_neg, one_mul, Units.val_zpow_eq_zpow_val]
    ring
  have he : Multiplicative.toAdd
      (BraidGroup.exponentSum (n + j) (BraidGroup.mk (n + j) (FreeGroup.mk u))) =
      2 * (((n + j).choose 2 : ℕ) : ℤ) + (-(2 * ((n.choose 2 : ℕ) : ℤ)) + e + e₁) := by
    rw [hu, BraidGroup.toAdd_exponentSum_mul, BraidGroup.toAdd_exponentSum_mul,
      toAdd_exponentSum_fullTwist]
    rw [toAdd_exponentSum_shiftHom, toAdd_exponentSum_shiftHom]
    change _ + (Multiplicative.toAdd _ + e₁) = _
    rw [BraidGroup.toAdd_exponentSum_mul, map_inv, toAdd_inv, toAdd_exponentSum_fullTwist]
  rw [hclu, map_sum, Finset.sum_mul, Finset.sum_mul, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have hhom : ∀ l (ρ : YoungDiagram), ρ.cells.card ≠ n + j → (schurBasis ℤ).repr
      (PowerSeries.coeff l (twistSeries (PowerSeries.C (schur ℤ μ) * G))) ρ = 0 := fun l ρ hρ => by
    have h0 : schurSeries ρ (PowerSeries.C (schur ℤ μ) * G) = 0 := PowerSeries.ext fun k => by
      rw [schurSeries, PowerSeries.coeff_mk, map_zero,
        repr_coeff_C_schur_mul_eq_zero (hcard μ hμ) hG k ρ hρ]
    have := congrArg (PowerSeries.coeff l) (schurSeries_twistSeries ρ
      (PowerSeries.C (schur ℤ μ) * G))
    rwa [h0, mul_zero, map_zero, schurSeries, PowerSeries.coeff_mk] at this
  rw [map_smul, smul_eq_mul, mul_assoc _ (R.ev _), ev_pattern R _ _ hhom, he]
  simp only [zpow_add₀ s.ne_zero, zpow_sub₀ s.ne_zero, zpow_neg]
  have := zpow_ne_zero (2 * μ.contentSum) s.ne_zero
  have := zpow_ne_zero (2 * ((n.choose 2 : ℕ) : ℤ)) s.ne_zero
  field_simp

end SkeinStructure.PlaneCurve

end
