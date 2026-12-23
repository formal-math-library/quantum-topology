/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.Braid.GarsideValues
import Canon.Lemmas.SkeinStructure.Meridian.ClosureEigen
import Canon.Lemmas.SkeinStructure.Meridian.TwistIdempotent
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Assembly.ContentSum
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Assembly.SeriesAlgebra
import Canon.Lemmas.SkeinStructure.SlopeRelations.PowerSumTwo
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.Append
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.Operations
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.Twist
import Canon.PlaneCurve.OblomkovShende.Proofs.Pattern.Reading

/-!
# Patterns of twisted, appended, single and translated root systems

The twist of the solid torus carries a closed braid to the closed braid with a full twist and has
the images of the Schur functions as eigenvectors, so the pattern of a twisted system is the
twisted series.  Systems side by side close to the product of their closures, so their pattern is
the product of the series.  One root has the pattern `h_1` and a translation keeps the pattern.

## Main results

* `SkeinStructure.PlaneCurve.hasPattern_twist`: the pattern of a twist.
* `SkeinStructure.PlaneCurve.hasPattern_append`: the pattern of two systems.
* `SkeinStructure.PlaneCurve.hasPattern_single`: the pattern of one root.
* `SkeinStructure.PlaneCurve.hasPattern_translate`: the pattern of a translate.
-/

noncomputable section

namespace SkeinStructure.PlaneCurve

open Homfly Homfly.FramedAnnulus Braid
open SymmetricFunction (schur schurBasis complete)

namespace SkeinReading

variable {K : Type} [Field K] {v s : Kˣ} (R : SkeinReading K v s)

/-- The twist with one negative turn on the pattern. -/
theorem annulusTwist_pattern (n : ℕ) (G : PowerSeries (MvPolynomial ℕ ℤ)) :
    Meridian.annulusTwist _ _ _ (-1) (R.pattern n G) =
      ((v : K) ^ (-(n : ℤ)) * (s : K) ^ (2 * ((n.choose 2 : ℕ) : ℤ))) •
        R.pattern n (twistSeries G) := by
  obtain ⟨τ, hτ, -, -⟩ := AnnulusClosure.exists_closureMap (K := K) (v := v) (s := s)
  rw [R.pattern_eq_sum, R.pattern_eq_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have hn : μ.cells.card = n := YoungDiagram.mem_ofCard.1 hμ
  rw [map_smul, Meridian.annulusTwist_eq_smul_of_isIdempotentClosure
    (Meridian.admissible_sq R.s_pow_ne_one) (τ _) (hτ _) (R.isIdempotentClosure_emb μ),
    smul_smul, smul_smul, schurSeries_twistSeries, map_mul (PowerSeries.map _), map_pow,
    PowerSeries.map_X, map_mul, map_pow, R.read_X, hn]
  refine congrArg (fun a : K => a • R.emb (schur K μ)) ?_
  rw [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val,
    neg_one_mul, ← zpow_natCast, ← zpow_mul, twistExponent, hn,
    Int.toNat_of_nonneg (sub_nonneg.2 (hn ▸ contentSum_le μ)), mul_assoc ((v : K) ^ _),
    ← mul_assoc ((s : K) ^ (2 * _)), ← zpow_add₀ s.ne_zero]
  ring_nf

/-- The pattern of a product is the product of the patterns. -/
theorem pattern_mul {n m : ℕ} {G G' : PowerSeries (MvPolynomial ℕ ℤ)}
    (hG : ∀ l (μ : YoungDiagram), μ.cells.card ≠ n →
      (schurBasis ℤ).repr (PowerSeries.coeff l G) μ = 0)
    (hG' : ∀ l (μ : YoungDiagram), μ.cells.card ≠ m →
      (schurBasis ℤ).repr (PowerSeries.coeff l G') μ = 0) :
    R.pattern (n + m) (G * G') = R.pattern n G * R.pattern m G' := by
  simp only [R.pattern_eq_sum, schurSeries_mul hG hG', map_sum, map_mul, Finset.sum_smul,
    Finset.sum_mul_sum, read_map_C, mul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν hν => ?_
  rw [smul_mul_smul_comm, ← map_mul R.emb, ← Deformation.map_schur (Int.castRingHom K) μ,
    ← Deformation.map_schur (Int.castRingHom K) ν, ← map_mul (MvPolynomial.map _),
    R.emb_map_eq_sum (n := n + m) fun ρ hρ => repr_schur_mul_schur_eq_zero ?_, Finset.smul_sum]
  · exact Finset.sum_congr rfl fun ρ _ => by rw [← mul_smul, ← mul_smul, mul_assoc]
  · rw [show μ.cells.card = n from YoungDiagram.mem_ofCard.1 hμ,
      show ν.cells.card = m from YoungDiagram.mem_ofCard.1 hν]
    exact hρ

end SkeinReading

/-- The exponent sum of a full twist. -/
theorem toAdd_exponentSum_fullTwist (n : ℕ) :
    Multiplicative.toAdd (BraidGroup.exponentSum n (garside n ^ 2)) =
      2 * ((n.choose 2 : ℕ) : ℤ) := by
  rw [pow_two, BraidGroup.toAdd_exponentSum_mul, toAdd_exponentSum_garside,
    Nat.choose_two_right, two_mul]

variable {K : Type} [Field K] {v s : Kˣ} (R : SkeinReading K v s)

/-- **The pattern of a twist** is the twisted series. -/
theorem hasPattern_twist {n : ℕ} {S : RootSystem n} {G : PowerSeries (MvPolynomial ℕ ℤ)}
    (h : R.HasPattern S G) : R.HasPattern S.twist (twistSeries G) := by
  obtain ⟨β, hβ⟩ := S.exists_hasBraid
  obtain ⟨w, rfl⟩ := Homfly.LoopBands.exists_word β
  obtain ⟨w', hw', htw⟩ := Meridian.annulusTwist_closure v⁻¹ ((s : K) - ↑s⁻¹)
    (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) (-1) w
  rw [neg_neg, zpow_one, Subgroup.mem_center_iff.1 (garside_sq_mem_center n)] at hw'
  refine R.hasPattern_of_word w' (hw'.symm ▸ hβ.twist) ?_
  rw [h w hβ, map_smul, R.annulusTwist_pattern, inv_zpow', neg_mul, neg_neg, neg_one_mul,
    Units.val_zpow_eq_zpow_val, smul_smul] at htw
  rw [hw', BraidGroup.toAdd_exponentSum_mul, toAdd_exponentSum_fullTwist, add_comm,
    zpow_add₀ s.ne_zero]
  refine (smul_right_injective _ (zpow_ne_zero (-(n : ℤ)) v.ne_zero)) ?_
  simp only [smul_smul]
  rw [← htw]
  exact congrArg (fun a : K => a • R.pattern n (twistSeries G)) (by ring)

/-- **The pattern of two systems** is the product of the series. -/
theorem hasPattern_append {n m : ℕ} {S : RootSystem n} {S' : RootSystem m}
    {G G' : PowerSeries (MvPolynomial ℕ ℤ)} (hN : S.N = S'.N)
    (hne : ∀ i j, S.root i 0 ≠ S'.root j 0)
    (hG : ∀ l (μ : YoungDiagram), μ.cells.card ≠ n →
      (schurBasis ℤ).repr (PowerSeries.coeff l G) μ = 0)
    (hG' : ∀ l (μ : YoungDiagram), μ.cells.card ≠ m →
      (schurBasis ℤ).repr (PowerSeries.coeff l G') μ = 0)
    (h : R.HasPattern S G) (h' : R.HasPattern S' G') :
    R.HasPattern (S.append S' hN hne) (G * G') := by
  obtain ⟨β, hβ⟩ := S.exists_hasBraid
  obtain ⟨w, rfl⟩ := Homfly.LoopBands.exists_word β
  obtain ⟨β', hβ'⟩ := S'.exists_hasBraid
  obtain ⟨w', rfl⟩ := Homfly.LoopBands.exists_word β'
  refine R.hasPattern_of_word
    (w.map (shiftLetter 0 (show 0 + n ≤ n + m by omega)) ++
      w'.map (shiftLetter n (le_refl (n + m)))) ?_ ?_
  · rw [← FreeGroup.mul_mk, map_mul, mk_map_shiftLetter, mk_map_shiftLetter]
    exact hβ.append hβ'
  · have hc : ∀ (k N a : ℕ) (hk : a + k ≤ N) (b : Bool) (u : List (Fin (k - 1) × Bool)),
        (u.map (shiftLetter a hk)).countP (fun x => x.2 = b) = u.countP fun x => x.2 = b :=
      fun k N a hk b u => by
        rw [List.countP_map]
        rfl
    rw [AnnulusClosure.closure_juxtapose, h w hβ, h' w' hβ', smul_mul_smul_comm,
      R.pattern_mul hG hG', ← zpow_add₀ s.ne_zero]
    simp only [BraidGroup.toAdd_exponentSum_mk, List.countP_append, hc, Nat.cast_add]
    ring_nf

/-- **One root has the pattern `h_1`.** -/
theorem hasPattern_single (S : RootSystem 1) :
    R.HasPattern S (PowerSeries.C (complete ℤ 1)) := by
  obtain ⟨β, hβ⟩ := S.exists_hasBraid
  have hsub := BraidGroup.subsingleton_of_le_one (le_refl 1)
  refine R.hasPattern_of_word [] ?_ ?_
  · rwa [← Subsingleton.elim β (BraidGroup.mk 1 (FreeGroup.mk []))]
  have h1 : ∀ μ : YoungDiagram, μ.cells.card ≠ 1 →
      (schurBasis ℤ).repr (complete ℤ 1) μ = 0 := fun μ hμ => by
    refine repr_eq_zero_of_isWeightedHomogeneous (d := 1) ?_ hμ
    rw [show complete ℤ 1 = MvPolynomial.X 0 by simp [complete]]
    exact MvPolynomial.isWeightedHomogeneous_X ℤ SymmetricFunction.partWeight 0
  have hp : SymmetricFunction.powerSum K 1 = complete K 1 := by
    rw [SymmetricFunction.powerSum]
    simp
  rw [R.pattern_C h1, Deformation.map_complete, ← hp, R.emb_powerSum 1 one_pos,
    SkeinStructure.powerSum_one, ← FreeGroup.one_eq_mk]
  simp

/-- **A translation keeps the pattern.** -/
theorem hasPattern_translate {n : ℕ} {S : RootSystem n} {G : PowerSeries (MvPolynomial ℕ ℤ)}
    (h : R.HasPattern S G) (g : ℂ → ℂ) (hg hs) : R.HasPattern (S.translate g hg hs) G := by
  obtain ⟨β, hβ⟩ := S.exists_hasBraid
  obtain ⟨w, rfl⟩ := Homfly.LoopBands.exists_word β
  exact R.hasPattern_of_word w (hβ.translate S g hg hs) (h w hβ)

end SkeinStructure.PlaneCurve

end
